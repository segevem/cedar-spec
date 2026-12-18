#!/usr/bin/env python3
"""Falsify the feature CANDIDATE masks with the coverage of inputs that do NOT have the feature.

A candidate line (M_annotation, M_template, M_error; scope_masks.py) is a line that, by static analysis,
only its feature can reach. The analysis over-approximates, so a line is FALSIFIED, and removed from the
mask, if some input WITHOUT the feature covers it. What stays is the mask of the levels (L1..L3).

For every feature F the F-free inputs are found with the per-input tag bytes of `feature_hist`
(`<arm>/features/rep_NN.tags.bin`, the bits are named in the features json `tag_bits`):

  annotation   bit annotation_free
  template     bit static
  error        bit strict_valid (and, for a symcc target, bit symcc_all_compiled)
  (an input with analysis_panicked or decode_failed is never F-free)

and the coverage of the F-free inputs of ALL arms and reps is made in two ways:

  * a rep whose inputs are ALL F-free (every derived arm, normally) contributes its kept final profdata
    `<arm>/coverage/rep_NN_final.profdata` as it is: the whole corpus, no sampling. Only if the replay
    binary is the one that wrote the profdata (the sha256 in coverage_replay.json), or, for another
    binary, if exporting the profdata with it gives exactly the covered lines the rep recorded;
  * a rep with some inputs that are not F-free contributes a random SAMPLE of its F-free inputs, replayed
    here (`--replay-proto` of a directory of re-framed `batch_*.bin` files) with the same replay binary,
    target and filters. The samples of a feature total at most --cap inputs (default 20000), split evenly
    over the arms that need one, then over their reps (water-filling when a rep has fewer).

The profraws and profdata of a feature are merged into one profdata, its covered lines are exported
with llvm-cov (same IGNORE_REGEX as the replay, no scope, no elision), and
`falsified = candidates & covered`, `kept = candidates - covered`. A line count over the number of merged
sample shards shows whether the falsified count has saturated.

Writes to --out-dir (res5):
  M_<feature>.tsv                  a copy of the raw candidates (the universe of the levels)
  M_<feature>.falsified.tsv        the kept candidates (file, line, function, reason): THE MASK
  M_<feature>.falsified_out.tsv    the falsified ones
  falsify_report.json / .txt       per feature: candidates -> falsified -> kept, by crate and file, also
                                   restricted to the files that hold in-scope lines; the sources (full
                                   profdata or sample, sizes), the saturation curve

Needs the same environment as the replay (LD_LIBRARY_PATH for the Lean runtime when the binary links it).

Usage: falsify_masks.py --root <OUT> --mask-dir <dir with M_<f>.tsv> --out-dir <dir> [--scope scope.tsv]
         [--binary B] [--cap 20000] [--jobs N] [--seed 1] [--s3-bucket B --s3-root R]
"""
import sys as _sys, os as _os
# The sibling modules (coverage_analyze, rundata, scope_masks) live in experiment_scripts/.
_sys.path.insert(0, _os.environ.get("EXP_SCRIPTS") or _os.path.normpath(_os.path.join(
    _os.path.dirname(_os.path.abspath(__file__)), "..", "..", "..", "experiment_scripts")))
import argparse
import collections
import pickle
import threading
import time
import gzip
import hashlib
import json
import os
import random
import shutil
import struct
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

import numpy as np

import rundata as D
import scope_masks as SM


# ----------------------------------------------------------------------------- corpus access
def decode_batch(data):
    """The entries of a batch object: `[u32-le len || payload]` repeated (as the replay binary reads it)."""
    out, pos = [], 0
    while pos + 4 <= len(data):
        n = struct.unpack_from("<I", data, pos)[0]
        pos += 4
        if pos + n > len(data):
            break
        out.append(data[pos:pos + n])
        pos += n
    return out


def encode_batch(entries):
    return b"".join(struct.pack("<I", len(e)) + e for e in entries)


class Corpus:
    """The inputs of one rep by corpus index: a local directory (`batch_*.bin` of 1000 entries, or one
    file per entry), or S3 (`<root>/<arm>/rep_NN/corpus/batch_NNNNNN.bin`)."""

    def __init__(self, root, arm, rep, s3_bucket=None, s3_root=None, tmp=None):
        self.s3 = (s3_bucket, f"{s3_root}/{arm}/rep_{rep:02d}/corpus") if s3_bucket else None
        self.dir = os.path.join(root, arm, "collect", f"rep_{rep:02d}", "corpus")
        self.tmp = tmp
        self.files = None
        if not self.s3:
            if not os.path.isdir(self.dir):
                raise D.DataError(f"missing corpus directory {self.dir}")
            self.files = sorted(f for f in os.listdir(self.dir) if f.endswith(".bin"))
            self.batched = bool(self.files) and all(f.startswith("batch_") for f in self.files)

    def _batch(self, k):
        if self.s3:
            bucket, prefix = self.s3
            dst = os.path.join(self.tmp, f"{prefix.replace('/', '_')}_{k}.bin")
            subprocess.run(["aws", "s3", "cp", f"s3://{bucket}/{prefix}/batch_{k:06d}.bin", dst, "--quiet"],
                           check=True)
            with open(dst, "rb") as f:
                data = f.read()
            os.remove(dst)
            return decode_batch(data)
        with open(os.path.join(self.dir, self.files[k]), "rb") as f:
            return decode_batch(f.read())

    def entries(self, indices):
        """{index: entry bytes} for the given corpus indices."""
        out = {}
        if self.files is not None and not self.batched:
            for i in indices:
                with open(os.path.join(self.dir, self.files[i]), "rb") as f:
                    out[i] = f.read()
            return out
        by_batch = collections.defaultdict(list)
        for i in indices:
            by_batch[i // 1000].append(i)
        for k, idxs in sorted(by_batch.items()):
            ents = self._batch(k)
            for i in idxs:
                if i % 1000 >= len(ents):
                    raise D.DataError(f"corpus index {i}: batch {k} has only {len(ents)} entries")
                out[i] = ents[i % 1000]
        return out


class S3Prefetch:
    """PATCH (parallel prefetch): fetch every needed S3 batch ONCE, in parallel (boto3, `threads` threads),
    keep only the needed entries, and cache them on disk per rep (`<cache>/<arm>_rep_NN.pkl`, a dict
    corpus_idx -> entry bytes) so the features (and reruns) share them. Read-only on the bucket."""

    def __init__(self, bucket, s3_root, cache_dir, threads=32, profile=None):
        profile = profile or _os.environ.get("AWS_PROFILE")
        import boto3
        from botocore.config import Config
        self.bucket, self.root, self.cache, self.threads = bucket, s3_root, cache_dir, threads
        os.makedirs(cache_dir, exist_ok=True)
        self.s3 = (boto3.Session(profile_name=profile) if profile and profile != "default" else boto3.Session()).client(
            "s3", region_name=_os.environ.get("REGION", "us-east-1"), config=Config(max_pool_connections=threads * 2,
                                                         retries={"max_attempts": 10, "mode": "adaptive"}))
        self.mem = {}

    def _path(self, arm, rep):
        return os.path.join(self.cache, f"{arm}_rep_{rep:02d}.pkl")

    def _load(self, arm, rep):
        if (arm, rep) not in self.mem:
            p = self._path(arm, rep)
            self.mem[(arm, rep)] = pickle.load(open(p, "rb")) if os.path.isfile(p) else {}
        return self.mem[(arm, rep)]

    def fetch(self, need):
        """need: {(arm, rep): set(corpus_idx)}. Fetch the missing ones; returns (batches, bytes, secs)."""
        todo = collections.defaultdict(set)          # (arm, rep, batch) -> idxs
        for (arm, rep), idxs in need.items():
            have = self._load(arm, rep)
            for i in idxs:
                if i not in have:
                    todo[(arm, rep, i // 1000)].add(i)
        t0, nbytes, lock = time.time(), [0], threading.Lock()

        def get(key):
            arm, rep, k = key
            obj = f"{self.root}/{arm}/rep_{rep:02d}/corpus/batch_{k:06d}.bin"
            data = self.s3.get_object(Bucket=self.bucket, Key=obj)["Body"].read()
            ents = decode_batch(data)
            out = {}
            for i in todo[key]:
                if i % 1000 >= len(ents):
                    raise D.DataError(f"{obj}: corpus index {i}: batch has only {len(ents)} entries")
                out[i] = ents[i % 1000]
            with lock:
                nbytes[0] += len(data)
            return key, out

        done = 0
        with ThreadPoolExecutor(max_workers=self.threads) as ex:
            for (arm, rep, k), out in ex.map(get, sorted(todo)):
                self.mem[(arm, rep)].update(out)
                done += 1
                if done % 2000 == 0:
                    print(f"  prefetch {done}/{len(todo)} batches, {nbytes[0] / 1e9:.1f} GB, "
                          f"{time.time() - t0:.0f} s", flush=True)
        for (arm, rep) in {(a_, r_) for a_, r_, _ in todo}:
            with open(self._path(arm, rep) + ".tmp", "wb") as f:
                pickle.dump(self.mem[(arm, rep)], f)
            os.replace(self._path(arm, rep) + ".tmp", self._path(arm, rep))
        return len(todo), nbytes[0], time.time() - t0

    def entries(self, arm, rep, idx):
        have = self._load(arm, rep)
        return {i: have[i] for i in idx}


# ----------------------------------------------------------------------------- tags
def free_mask(tags, bits, feature, symcc):
    """Boolean array: the inputs without `feature`."""
    b = lambda name: ((tags >> bits[name]) & 1).astype(bool)
    ok = ~(b("analysis_panicked") | b("decode_failed"))
    if feature == "annotation":
        return ok & b("annotation_free")
    if feature == "template":
        return ok & b("static")
    if feature == "error":
        m = ok & b("strict_valid")
        return m & b("symcc_all_compiled") if symcc else m
    raise ValueError(feature)


def water_fill(avail, total):
    """Split `total` over keys with capacities `avail` as evenly as possible, never above a capacity."""
    left = total
    keys = sorted(avail, key=lambda k: avail[k])
    out = {}
    for i, k in enumerate(keys):
        share = left // (len(keys) - i)
        out[k] = min(avail[k], share)
        left -= out[k]
    return out


# ----------------------------------------------------------------------------- llvm
def sha256_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 22), b""):
            h.update(chunk)
    return h.hexdigest()


def replay_shard(binary, target, shard_dir, outdir, n_expected):
    """Replay `shard_dir` (one batch file) and return (profraw path, error or None)."""
    os.makedirs(outdir, exist_ok=True)
    env = dict(os.environ, LLVM_PROFILE_FILE=os.path.join(outdir, "live.profraw"),
               REPLAY_PROFRAW_DIR=outdir, REPLAY_SNAPSHOTS="0")
    cmd = [binary, "--replay-proto", shard_dir, "--target", target]
    with open(os.path.join(outdir, "stderr.log"), "w") as ef:
        r = subprocess.run(cmd, env=env, stdout=subprocess.DEVNULL, stderr=ef)
    prof, snap = os.path.join(outdir, "final.profraw"), os.path.join(outdir, "snapshots.json")
    if r.returncode != 0 or not os.path.isfile(prof) or not os.path.isfile(snap):
        return None, f"replay exit {r.returncode}: see {outdir}/stderr.log"
    last = json.load(open(snap))[-1]
    if int(last.get("failed", 0)) or int(last.get("validated", 0)) != n_expected:
        return None, (f"replayed {last.get('validated')} of {n_expected} inputs, {last.get('failed')} failed "
                      f"(see {outdir}/stderr.log)")
    return prof, None


# ----------------------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", required=True, help="the run's OUT (replayed: coverage/, features/, cut/)")
    ap.add_argument("--mask-dir", required=True, help="directory with the raw candidates M_<feature>.tsv")
    ap.add_argument("--out-dir", required=True)
    ap.add_argument("--scope", default=None, help="scope TSV, only to report the files that hold in-scope lines")
    ap.add_argument("--binary", default=None, help="the replay binary (default: the one in coverage_replay.json)")
    ap.add_argument("--reps", type=int, default=None)
    ap.add_argument("--cap", type=int, default=20000, help="sampled inputs per feature (all arms together)")
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) - 1))
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--features", default="annotation,template,error")
    ap.add_argument("--s3-bucket", default=None)
    ap.add_argument("--s3-root", default=None)
    ap.add_argument("--keep-work", action="store_true")
    ap.add_argument("--cache-dir", default=None, help="PATCH: entry cache of the S3 prefetch (default <out>/cache)")
    ap.add_argument("--fetch-threads", type=int, default=32)
    ap.add_argument("--assume-all-free", action="store_true",
                    help="POSITIVE CONTROL: treat every input as feature-free (the falsified lines are then "
                         "the candidates that anything covers)")
    ap.add_argument("--force-sample", action="store_true",
                    help="CONTROL: sample every rep, even one whose inputs are all feature-free")
    a = ap.parse_args()

    replay = D.load_json(os.path.join(a.root, "coverage_replay.json"))
    binary = a.binary or replay["binary"]
    if not os.path.isfile(binary):
        sys.exit(f"ERROR: the replay binary {binary} is missing")
    target = replay["target"]
    symcc = target.startswith("symcc")
    bin_sha = sha256_file(binary)
    same_binary = bin_sha == replay.get("sha256")
    # the export must see the same files as the replay: its IGNORE_REGEX, no scope, no elision
    os.environ["COVERAGE_IGNORE_REGEX"] = replay["ignore_regex"]
    os.environ["COVERAGE_EXCLUDE_LINES"] = ""
    os.environ.pop("COVERAGE_SCOPE_FILE", None)
    import coverage_analyze as CA
    CA.PROFDATA, CA.LLVMCOV = CA.find_llvm_tools()

    man = D.manifest(a.root)
    reps = a.reps if a.reps is not None else man["reps"]
    arms = D.arm_names(a.root)
    os.makedirs(a.out_dir, exist_ok=True)
    work = tempfile.mkdtemp(prefix="falsify_", dir=a.out_dir)
    scope = SM.read_lines(a.scope) if a.scope else None
    scope_files = {f for f, _ in scope} if scope else None
    rng = random.Random(a.seed)

    # ---- the reps: tags, F-free masks, the final profdata
    reps_info, skipped = {}, []
    for arm in arms:
        bad = D.invalid_reps(a.root, arm)
        for rep in range(reps):
            if rep in bad:
                skipped.append((arm, rep, "invalid rep"))
                continue
            try:
                doc = D.feature_doc(a.root, arm, rep)
                tags = D.feature_tags(a.root, arm, rep)
            except D.DataError as e:
                skipped.append((arm, rep, str(e)))
                continue
            try:
                cut = D.cut(a.root, arm, rep)       # a run from before the cut has none: every tag is used
                if len(tags) != cut["n_inputs_used"]:
                    skipped.append((arm, rep, f"{len(tags)} tags but the cut uses {cut['n_inputs_used']} inputs"))
                    continue
            except D.DataError:
                pass
            fin = os.path.join(a.root, arm, "coverage", f"rep_{rep:02d}_final.profdata")
            reps_info[(arm, rep)] = {"tags": tags, "bits": doc["tag_bits"], "final": fin if os.path.isfile(fin) else None}
    if skipped:
        print("skipped reps (no falsification evidence from them):")
        for s in skipped:
            print("  ", *s)
    if not reps_info:
        sys.exit("ERROR: no rep has tags, a cut and a replay")
    report_readback = {}
    if not same_binary:
        # another binary than the one that wrote the profdata: trust a final only if this binary reads
        # back exactly the covered lines the rep recorded (the headline/all count of its last point)
        print(f"NOTE: {binary} is not the binary that wrote the final profdata files "
              f"({bin_sha[:12]} vs {str(replay.get('sha256'))[:12]}): each final is verified by its covered-line count")
        def _readback(item):   # PATCH: in parallel (--jobs)
            (arm, rep), info = item
            try:
                return len(CA.raw_cov_set(info["final"], binary))
            except subprocess.CalledProcessError:
                return -1     # llvm-cov cannot read it (e.g. a profdata of a newer LLVM)
        _items = [it for it in reps_info.items() if it[1]["final"]]
        with ThreadPoolExecutor(max_workers=a.jobs) as ex:
            _got = dict(zip([k for k, _ in _items], ex.map(_readback, _items)))
        for (arm, rep), info in reps_info.items():
            if not info["final"]:
                continue
            last = D.load_json(os.path.join(a.root, arm, "coverage", f"rep_{rep:02d}_over_time.json"))[-1]
            want = last.get("covered_lines_all", last["covered_lines"])
            got = _got[(arm, rep)]
            info["final_ok"] = got == want
            report_readback[f"{arm}/rep{rep:02d}"] = {"got": got, "recorded": want}
            if got != want:
                print(f"  {arm} rep{rep:02d}: final profdata reads back {got} lines, recorded {want}: sampled instead")
    for info in reps_info.values():
        info.setdefault("final_ok", same_binary)

    report = {"target": target, "binary": binary, "binary_sha256": bin_sha, "same_binary_as_replay": same_binary,
              "finals_verified": {f"{k[0]}/rep{k[1]:02d}": bool(v["final_ok"]) for k, v in reps_info.items() if v["final"]},
              "final_readback": report_readback, "cap": a.cap, "seed": a.seed, "skipped_reps": [list(s) for s in skipped], "features": {}}
    summary_lines = []
    tmp_s3 = os.path.join(work, "s3tmp")
    os.makedirs(tmp_s3, exist_ok=True)
    corpora = {}

    # PATCH (parallel prefetch): pass 1 plans every feature's sample, then the union of the needed S3 batches
    # is prefetched once in parallel, then pass 2 replays. (The rng draws all samples first and then the
    # shuffles, so a seed gives other samples than the unpatched script would.)
    plans = {}
    for feature in a.features.split(","):
        # who is covered by the full final profdata, who is sampled
        full, mixed, per_arm = [], collections.defaultdict(dict), {}
        full_lines = []   # PATCH: all-F-free reps whose final profdata failed the check: the lines file
        for (arm, rep), info in sorted(reps_info.items()):
            free = free_mask(info["tags"], info["bits"], feature, symcc)
            if a.assume_all_free:
                free = np.ones_like(free)
            nfree = int(free.sum())
            e = per_arm.setdefault(arm, {"reps": 0, "inputs": 0, "free": 0, "full_final": 0, "sampled_reps": 0, "sampled": 0})
            e["reps"] += 1; e["inputs"] += len(free); e["free"] += nfree
            if nfree == len(free) and info["final"] and info["final_ok"] and not a.force_sample:
                full.append(info["final"]); e["full_final"] += 1
            elif nfree == len(free) and not a.force_sample and os.path.isfile(
                    lp := os.path.join(a.root, arm, "coverage", f"rep_{rep:02d}_lines.json.gz")):
                # PATCH: the rep's lines file (coverage_analyze.py, the EC2 binary) holds the covered lines
                # of the scope and of EVERY candidate line after each range; its last range is the whole
                # used corpus, so (covered & candidates) is exactly what the final profdata would give
                full_lines.append(lp); e["full_lines_file"] = e.get("full_lines_file", 0) + 1
            elif nfree:
                mixed[arm][rep] = (np.flatnonzero(free))
                e["sampled_reps"] += 1
        # quotas: even over arms, then over reps
        samples = {}
        if mixed:
            arm_quota = water_fill({arm: sum(len(v) for v in reps_.values()) for arm, reps_ in mixed.items()}, a.cap)
            for arm, reps_ in mixed.items():
                rq = water_fill({r: len(v) for r, v in reps_.items()}, arm_quota[arm])
                for r, q in rq.items():
                    if q:
                        idx = sorted(rng.sample(list(map(int, reps_[r])), q))
                        samples[(arm, r)] = idx
                        per_arm[arm]["sampled"] += q
        plans[feature] = (full, full_lines, per_arm, samples)

    prefetch = None
    if a.s3_bucket:
        need = collections.defaultdict(set)
        for *_, samples in plans.values():
            for key, idx in samples.items():
                need[key].update(idx)
        prefetch = S3Prefetch(a.s3_bucket, a.s3_root, a.cache_dir or os.path.join(a.out_dir, "cache"),
                              threads=a.fetch_threads)
        nb, nby, secs = prefetch.fetch(need)
        print(f"prefetch: {sum(len(v) for v in need.values())} distinct inputs, {nb} batches fetched, "
              f"{nby / 1e9:.2f} GB in {secs:.0f} s", flush=True)
        report["prefetch"] = {"distinct_inputs": sum(len(v) for v in need.values()), "batches_fetched": nb,
                              "bytes": nby, "secs": secs}

    for feature in a.features.split(","):
        t_feat = time.time()
        cand_path = os.path.join(a.mask_dir, f"M_{feature}.tsv")
        rows = SM.read_rows(cand_path)
        cands = {(f, ln) for f, ln, _, _ in rows}
        fdir = os.path.join(work, feature)
        os.makedirs(fdir, exist_ok=True)
        full, full_lines, per_arm, samples = plans[feature]
        lines_cov = set()
        for lp in full_lines:
            with gzip.open(lp, "rt") as f:
                ld = json.load(f)
            fs = ld["files"]
            lines_cov |= {(SM.norm_path(fs[fi]), ln) for fi, ln in ld["ranges"][-1]["cov"]}
        n_sample = sum(len(v) for v in samples.values())

        # ---- make the shards (one batch file each), replay them in parallel
        shard_profraws, shard_errs = [], []
        if n_sample:
            entries = []
            for (arm, r), idx in sorted(samples.items()):
                if prefetch:
                    got = prefetch.entries(arm, r, idx)
                else:
                    c = corpora.setdefault((arm, r), Corpus(a.root, arm, r, a.s3_bucket, a.s3_root, tmp_s3))
                    got = c.entries(idx)
                entries.extend(got[i] for i in idx)
            rng.shuffle(entries)      # so that a prefix of the shards is a sample of everything
            nshards = max(1, min(a.jobs, -(-n_sample // 200)))
            per = -(-n_sample // nshards)
            jobs = []
            for k in range(nshards):
                chunk = entries[k * per:(k + 1) * per]
                if not chunk:
                    continue
                sd = os.path.join(fdir, f"shard_{k:03d}")
                os.makedirs(sd, exist_ok=True)
                with open(os.path.join(sd, "batch_000000.bin"), "wb") as f:
                    f.write(encode_batch(chunk))
                jobs.append((k, sd, len(chunk)))
            del entries
            with ThreadPoolExecutor(max_workers=a.jobs) as ex:
                futs = [(k, ex.submit(replay_shard, binary, target, sd, os.path.join(fdir, f"out_{k:03d}"), n))
                        for k, sd, n in jobs]
                for k, f in futs:
                    prof, err = f.result()
                    if err:
                        shard_errs.append(err)
                    else:
                        shard_profraws.append(prof)
            for k, sd, n in jobs:
                shutil.rmtree(sd, ignore_errors=True)
        if shard_errs:
            sys.exit("ERROR: " + "; ".join(shard_errs))

        # ---- merge, export, falsify (and a saturation curve over the sample shards)
        def covered_with(profraws, tag):
            srcs = list(full) + list(profraws)
            if not srcs:
                return set(lines_cov)
            out = os.path.join(fdir, f"{tag}.profdata")
            CA.merge(srcs, out)
            cov = {(SM.norm_path(f), ln) for f, ln in CA.raw_cov_set(out, binary)}
            os.remove(out)
            return cov | lines_cov
        sat = []
        if shard_profraws and len(shard_profraws) > 1:
            for frac in (0.25, 0.5, 0.75):
                m = max(1, int(round(len(shard_profraws) * frac)))
                cv = covered_with(shard_profraws[:m], f"sat{m}")
                sat.append({"sample_inputs": min(n_sample, m * per), "falsified": len(cands & cv)})
        covered = covered_with(shard_profraws, "all")
        sat.append({"sample_inputs": n_sample, "falsified": len(cands & covered)})
        falsified = cands & covered
        kept_rows = [r for r in rows if (r[0], r[1]) not in falsified]
        out_rows = [r for r in rows if (r[0], r[1]) in falsified]

        def write(path, rs):
            with open(path, "w") as f:
                for fn, ln, fun, why in rs:
                    f.write(f"{fn}\t{ln}\t{fun}\t{why}\n")
        # the out dir is a complete mask dir for COVERAGE_MASK_DIR: the raw candidates and the kept ones
        shutil.copyfile(cand_path, os.path.join(a.out_dir, f"M_{feature}.tsv"))
        write(os.path.join(a.out_dir, f"M_{feature}.falsified.tsv"), kept_rows)
        write(os.path.join(a.out_dir, f"M_{feature}.falsified_out.tsv"), out_rows)

        def by(rs, keyf):
            return dict(collections.Counter(keyf(r) for r in rs))
        crate = lambda r: r[0].split("/")[0]
        entry = {"candidates": len(cands), "falsified": len(falsified), "kept": len(kept_rows),
                 "by_crate": {c: {"candidates": by(rows, crate).get(c, 0), "falsified": by(out_rows, crate).get(c, 0),
                                  "kept": by(kept_rows, crate).get(c, 0)} for c in sorted(by(rows, crate))},
                 "by_file": {fn: {"candidates": n, "falsified": by(out_rows, lambda r: r[0]).get(fn, 0),
                                  "kept": by(kept_rows, lambda r: r[0]).get(fn, 0)}
                             for fn, n in sorted(by(rows, lambda r: r[0]).items())},
                 "sources": {"full_final_profdata_reps": len(full), "full_lines_file_reps": len(full_lines), "sampled_inputs": n_sample,
                             "sampled_reps": sum(1 for _ in samples), "per_arm": per_arm},
                 "saturation": sat, "secs": time.time() - t_feat}
        if scope_files is not None:
            inf = [r for r in rows if r[0] in scope_files]
            entry["in_scope_files"] = {"candidates": len(inf), "falsified": sum(1 for r in inf if (r[0], r[1]) in falsified),
                                       "kept": sum(1 for r in inf if (r[0], r[1]) not in falsified)}
        report["features"][feature] = entry
        s = (f"{feature}: candidates {entry['candidates']} -> falsified {entry['falsified']} -> kept {entry['kept']}"
             + (f"  [in scope files: {entry['in_scope_files']['candidates']} -> {entry['in_scope_files']['kept']}]"
                if "in_scope_files" in entry else ""))
        fl = [s]
        fl.append(f"    evidence: {len(full)} reps by full profdata, {len(full_lines)} by full lines file, {n_sample} sampled inputs from "
                             f"{len(samples)} reps; saturation {[(x['sample_inputs'], x['falsified']) for x in sat]}")
        for c, d in entry["by_crate"].items():
            fl.append(f"    {c:22s} candidates {d['candidates']:5d}  falsified {d['falsified']:5d}  kept {d['kept']:5d}")
        for arm, e in per_arm.items():
            fl.append(f"    {arm:30s} F-free {e['free']}/{e['inputs']} inputs, {e['full_final']} full-profdata reps, "
                                 f"{e['sampled_reps']} sampled reps ({e['sampled']} inputs)")
        summary_lines.extend(fl)
        print("\n".join(fl), flush=True)

    with open(os.path.join(a.out_dir, "falsify_report.json"), "w") as f:
        json.dump(report, f, indent=1)
    with open(os.path.join(a.out_dir, "falsify_report.txt"), "w") as f:
        f.write("\n".join(summary_lines) + "\n")
    if not a.keep_work:
        shutil.rmtree(work, ignore_errors=True)
    print("wrote", os.path.join(a.out_dir, "falsify_report.json"))


if __name__ == "__main__":
    main()
