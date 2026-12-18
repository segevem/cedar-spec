#!/usr/bin/env python3
"""Fine-grained coverage over the first seconds of each run: <out>/<arm>/rep_NN_early.json.

The replay of a rep is cut into ranges of 1k, 2k, 4k, ... inputs (coverage_analyze.py), so its
first real sample is already at 1000 inputs, which for a fast generator is a fraction of a second.
THIS SCRIPT MAY THEREFORE BE UNNECESSARY. It is kept in its minimal form for the case where the
first 1000 inputs are still too coarse (for example, to see the rise inside the first second).

For each arm and rep, it takes the first inputs of the corpus that the first `--window` seconds made
(by the rep's collect timeline), cuts them into small chunks (`--step-fine` inputs for the first
`--fine-n` inputs, `--step-coarse` after), replays each chunk alone through the instrumented binary,
merges the chunks' profraw cumulatively, and reads the coverage after each chunk with llvm-cov, the
same way as coverage_analyze.py (it imports its filters, so the numbers match). Output, as
plot_early30.py reads it:
    [{"elapsed_secs", "corpus_idx", "covered_lines", "covered_lines_excl"}]

The metric is source lines from llvm-cov, not the number of LLVM counters hit: the two are on
different scales.

Corpus: S3 (`--s3-bucket --s3-root`; only the first batches are downloaded) or local
(`<root>/<arm>/collect/rep_NN/corpus`, one file per input, as a STORAGE=local run leaves it).
"""
import argparse
import json
import os
import shutil
import struct
import subprocess
import sys
import tempfile

import numpy as np

import coverage_analyze as ca
import rundata as D


def decode_batch(data):
    out, pos = [], 0
    while pos + 4 <= len(data):
        n = struct.unpack_from("<I", data, pos)[0]
        pos += 4
        if pos + n > len(data):
            break
        out.append(data[pos:pos + n])
        pos += n
    return out


def first_inputs(root, arm, rep, n, bucket, s3_root, tmp):
    """The first `n` corpus entries of the rep, in the order they were made."""
    if bucket:
        entries, b = [], 0
        while len(entries) < n:
            p = os.path.join(tmp, f"batch_{b:06d}.bin")
            r = subprocess.run(["aws", "s3", "cp", f"s3://{bucket}/{s3_root}/{arm}/rep_{rep:02d}/corpus/batch_{b:06d}.bin",
                                p, "--quiet"])
            if r.returncode != 0:
                break
            entries += decode_batch(open(p, "rb").read())
            os.remove(p)
            b += 1
        return entries[:n]
    d = os.path.join(root, arm, "collect", f"rep_{rep:02d}", "corpus")
    names = sorted(f for f in os.listdir(d) if f.endswith(".bin"))[:n]
    return [open(os.path.join(d, f), "rb").read() for f in names]


def boundaries(n, step_fine, fine_n, step_coarse):
    b = list(range(step_fine, min(n, fine_n) + 1, step_fine))
    b += list(range(max(b[-1] if b else 0, fine_n) + step_coarse, n + 1, step_coarse))
    if not b or b[-1] != n:
        b.append(n)
    return b


def one_rep(args, arm, rep, tmp):
    t, v, _ = D.collect_timeline(args.root, arm, rep)
    n = int(np.interp(args.window + 2, t, v))
    entries = first_inputs(args.root, arm, rep, n, args.s3_bucket, args.s3_root, tmp)
    if not entries:
        raise D.DataError(f"{arm} rep {rep}: no corpus entries to replay")
    cum_pd = os.path.join(tmp, "cum.profdata")
    have, series, lo = False, [], 0
    for hi in boundaries(len(entries), args.step_fine, args.fine_n, args.step_coarse):
        chunk = os.path.join(tmp, "chunk")
        shutil.rmtree(chunk, ignore_errors=True)
        os.makedirs(chunk)
        for i, e in enumerate(entries[lo:hi]):
            open(os.path.join(chunk, f"id_{i:06d}.bin"), "wb").write(e)
        prof_dir = os.path.join(tmp, "prof")
        shutil.rmtree(prof_dir, ignore_errors=True)
        os.makedirs(prof_dir)
        env = dict(os.environ, LLVM_PROFILE_FILE=os.path.join(prof_dir, "live.profraw"),
                   REPLAY_PROFRAW_DIR=prof_dir, REPLAY_SNAPSHOTS="0")
        subprocess.run([args.binary, "--replay-proto", chunk, "--target", args.target], env=env, check=True,
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        prof = os.path.join(prof_dir, "final.profraw")
        if have:
            ca.merge([cum_pd, prof], cum_pd + ".tmp"); os.replace(cum_pd + ".tmp", cum_pd)
        else:
            ca.merge([prof], cum_pd); have = True
        raw, exc = ca.covered_counts(cum_pd, args.binary)
        secs = float(np.interp(hi, v, t))
        if secs <= args.window:
            series.append({"elapsed_secs": secs, "corpus_idx": hi, "covered_lines": raw, "covered_lines_excl": exc})
        lo = hi
    return series


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", required=True, help="results dir (timelines, and the local corpus)")
    ap.add_argument("--out", required=True)
    ap.add_argument("--binary", required=True, help="the instrumented cedar-drt-coverage")
    ap.add_argument("--target", default=os.environ.get("TARGET", "symcc-term-never-errors"))
    ap.add_argument("--reps", type=int, default=20)
    ap.add_argument("--window", type=float, default=30.0)
    ap.add_argument("--step-fine", type=int, default=50)
    ap.add_argument("--fine-n", type=int, default=1000)
    ap.add_argument("--step-coarse", type=int, default=1000)
    ap.add_argument("--s3-bucket", default=None)
    ap.add_argument("--s3-root", default=None)
    args = ap.parse_args()
    ca.PROFDATA, ca.LLVMCOV = ca.find_llvm_tools()
    for arm in D.arm_names(args.root):
        for rep in range(args.reps):
            if rep in D.invalid_reps(args.root, arm):
                continue
            tmp = tempfile.mkdtemp(prefix="cov_early_")
            try:
                series = one_rep(args, arm, rep, tmp)
            except D.DataError as e:
                sys.exit(f"ERROR: {e}")
            finally:
                shutil.rmtree(tmp, ignore_errors=True)
            d = os.path.join(args.out, arm)
            os.makedirs(d, exist_ok=True)
            json.dump(series, open(os.path.join(d, f"rep_{rep:02d}_early.json"), "w"), indent=1)
            print(f"{arm} rep{rep:02d}: {len(series)} points in the first {args.window:.0f}s")


if __name__ == "__main__":
    main()
