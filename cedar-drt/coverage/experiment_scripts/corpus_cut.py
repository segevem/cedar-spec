#!/usr/bin/env python3
"""Cut every rep's corpus at the probe's attempt count N, exactly, and record the cut.

The collect of a rep runs until it has made N attempts, N being the attempts of the PROBE of the
same arm and rep (`throughput/probe_final_rep_NN.json`, published only by a probe that completed).
It may have gone past N (when it passed N before the probe's record arrived); the inputs it made
after attempt N stay in the corpus (and in S3), but no result uses them. Every corpus input carries
the attempt index at which it was made (the sidecar `attempts/batch_NNNNNN.bin`, u64-le per input,
and `collect/rep_NN/attempt_index.jsonl`, one line per durable batch); the corpus is in attempt
order, so the inputs with attempt index <= N are a prefix of it, of `n_inputs_used` inputs.

Writes `<root>/<arm>/cut/rep_NN.json`:
  ok, reason                     whether the rep can be used (else it is INVALID, and why)
  N                              the probe's attempts
  n_inputs_total, n_inputs_used  inputs logged by the collect, inputs with attempt index <= N
  attempts_at_last_used_input    the attempt index of input n_inputs_used (0 if none)
  attempts_at_stop               the collect's attempts when it stopped (>= N)
  batches_total, batches_used, cut_batch
  points                         [[corpus count, attempt index]] at every batch end up to the cut, and
                                 at the cut: maps a corpus index to an attempt index, which the probe's
                                 timeline maps to seconds (rundata.time_map)
  probe, collect                 the probe's record and the collect's completion marker

The checks (any failing one makes the rep INVALID, with the reason): the probe's record and timeline
exist; the collect's completion marker exists (not its invalid marker), names the same N and has
attempts_at_stop >= N; the index is consecutive batches from 0, every batch but the last full, its
inputs and batches match the marker; the sidecar of the cut batch has one index per input, strictly
increasing, matching the index line (local corpus: every sidecar is checked); the corpus and
attempts directories (or S3 prefixes) hold exactly `batches_total` objects.
"""
import argparse
import bisect
import json
import os
import struct
import subprocess
import sys
import tempfile

BATCH = 1000


def s3_get(bucket, key, dst):
    r = subprocess.run(["aws", "s3", "cp", f"s3://{bucket}/{key}", dst, "--quiet"],
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    return r.returncode == 0


def s3_count(bucket, prefix):
    r = subprocess.run(["aws", "s3", "ls", f"s3://{bucket}/{prefix}/"], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if r.returncode != 0:
        return None
    return sum(1 for l in r.stdout.decode().splitlines() if l.split() and l.split()[-1].endswith(".bin"))


def load(p):
    with open(p) as f:
        return json.load(f)


def read_index(p):
    """The durable prefix of attempt_index.jsonl (as `attempts::read_index` in the collect)."""
    out = []
    with open(p) as f:
        for line in f:
            try:
                l = json.loads(line)
            except ValueError:
                break
            if l["batch"] != len(out):
                break
            if out and (out[-1]["n"] != BATCH or l["first_attempt"] < out[-1]["last_attempt"]):
                break
            out.append(l)
    return out


def u64s(path):
    data = open(path, "rb").read()
    if len(data) % 8:
        raise ValueError(f"{path}: {len(data)} bytes is not a whole number of u64")
    return list(struct.unpack(f"<{len(data) // 8}Q", data))


def fetch_result(root, arm, rel, bucket, results_root):
    """A result file of the rep, local, else from the S3 results of the run that made it."""
    p = os.path.join(root, arm, rel)
    if not os.path.isfile(p) and bucket and results_root:
        os.makedirs(os.path.dirname(p), exist_ok=True)
        s3_get(bucket, f"{results_root}/{arm}/{rel}", p)
    return p


def cut_rep(root, arm, rep, bucket, s3_root, results_root):
    rr = f"{rep:02d}"
    doc = {"ok": False, "reason": None, "arm": arm, "rep": rep}

    def bad(why):
        doc["reason"] = why
        return doc

    pf_p = fetch_result(root, arm, f"throughput/probe_final_rep_{rr}.json", bucket, results_root)
    tl_p = fetch_result(root, arm, f"throughput/rep_{rr}.json", bucket, results_root)
    inv_p = fetch_result(root, arm, f"throughput/collect_invalid_rep_{rr}.json", bucket, results_root)
    inv = f"; the collect is INVALID: {load(inv_p).get('reason')}" if os.path.isfile(inv_p) else ""
    if not os.path.isfile(pf_p):
        return bad(f"no probe completion record (the probe did not complete: {pf_p}){inv}")
    if not os.path.isfile(tl_p):
        return bad(f"no probe timeline ({tl_p})")
    pf = load(pf_p)
    doc["probe"] = pf
    N = int(pf["attempts"])
    doc["N"] = N
    done_p = fetch_result(root, arm, f"throughput/collect_done_rep_{rr}.json", bucket, results_root)
    if inv:
        return bad(inv[2:])
    if not os.path.isfile(done_p):
        return bad("the collect did not complete (no collect_done marker)")
    done = load(done_p)
    doc["collect"] = done
    if done.get("n_target") != N:
        return bad(f"the collect stopped for N = {done.get('n_target')}, the probe's record says {N}")
    if int(done["attempts_at_stop"]) < N:
        return bad(f"the collect stopped at {done['attempts_at_stop']} attempts < N = {N}")
    doc["attempts_at_stop"] = int(done["attempts_at_stop"])
    idx_p = fetch_result(root, arm, f"collect/rep_{rr}/attempt_index.jsonl", bucket, results_root)
    if not os.path.isfile(idx_p):
        return bad(f"no attempt index ({idx_p})")
    lines = read_index(idx_p)
    with open(idx_p) as f:
        n_raw = sum(1 for _ in f)
    if n_raw != len(lines):
        return bad(f"the attempt index has {n_raw} lines but only {len(lines)} form a consistent prefix")
    total = lines[-1]["inputs_total"] if lines else 0
    if total != int(done["inputs_logged"]) or len(lines) != int(done["batches"]):
        return bad(f"the attempt index ({total} inputs, {len(lines)} batches) does not match the collect "
                   f"marker ({done['inputs_logged']} inputs, {done['batches']} batches)")
    if lines and lines[-1]["last_attempt"] != int(done["last_logged_attempt"]):
        return bad("the attempt index's last attempt does not match the collect marker")
    doc["n_inputs_total"] = total
    doc["batches_total"] = len(lines)

    # The corpus objects: exactly batches_total of them, and as many sidecars.
    if bucket:
        pre = f"{s3_root}/{arm}/rep_{rr}"
        nc, na = s3_count(bucket, f"{pre}/corpus"), s3_count(bucket, f"{pre}/attempts")
    else:
        base = os.path.join(root, arm, "collect", f"rep_{rr}")
        cnt = lambda d: len([f for f in os.listdir(d) if f.endswith(".bin")]) if os.path.isdir(d) else 0
        nc, na = cnt(os.path.join(base, "corpus")), cnt(os.path.join(base, "attempts"))
    if nc != len(lines) or na != len(lines):
        return bad(f"the corpus has {nc} batch objects and {na} attempt sidecars, the index {len(lines)} batches")

    def sidecar(k):
        if bucket:
            tmp = tempfile.NamedTemporaryFile(delete=False, suffix=".bin").name
            try:
                if not s3_get(bucket, f"{s3_root}/{arm}/rep_{rr}/attempts/batch_{k:06d}.bin", tmp):
                    raise ValueError(f"cannot read the attempt sidecar of batch {k}")
                return u64s(tmp)
            finally:
                os.remove(tmp)
        return u64s(os.path.join(root, arm, "collect", f"rep_{rr}", "attempts", f"batch_{k:06d}.bin"))

    def check_sidecar(k, a, prev_last):
        l = lines[k]
        if len(a) != l["n"] or (a and (a[0] != l["first_attempt"] or a[-1] != l["last_attempt"])):
            raise ValueError(f"the attempt sidecar of batch {k} ({len(a)} entries) does not match its index line")
        if any(y <= x for x, y in zip(a, a[1:])) or (a and a[0] <= prev_last):
            raise ValueError(f"the attempt indexes of batch {k} are not strictly increasing")

    # The cut batch: the first whose last attempt is past N.
    cut_b = next((k for k, l in enumerate(lines) if l["last_attempt"] > N), None)
    try:
        if not bucket and os.environ.get("CUT_CHECK_ALL_SIDECARS", "1") == "1":
            prev = 0
            for k in range(len(lines)):
                check_sidecar(k, sidecar(k), prev)
                prev = lines[k]["last_attempt"]
        if cut_b is None:
            n_used = total
            last_used = lines[-1]["last_attempt"] if lines else 0
            batches_used = len(lines)
        else:
            a = sidecar(cut_b)
            check_sidecar(cut_b, a, lines[cut_b - 1]["last_attempt"] if cut_b else 0)
            j = bisect.bisect_right(a, N)
            before = lines[cut_b - 1]["inputs_total"] if cut_b else 0
            n_used = before + j
            last_used = a[j - 1] if j else (lines[cut_b - 1]["last_attempt"] if cut_b else 0)
            batches_used = cut_b + (1 if j else 0)
    except (OSError, ValueError) as e:
        return bad(str(e))
    points = [[0, 0]] + [[l["inputs_total"], l["last_attempt"]] for l in lines if l["inputs_total"] <= n_used]
    if points[-1][0] != n_used:
        points.append([n_used, last_used])
    doc.update(ok=True, n_inputs_used=n_used, n_inputs_dropped=total - n_used,
               attempts_at_last_used_input=last_used, cut_batch=cut_b, batches_used=batches_used,
               points=points)
    return doc


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", required=True)
    ap.add_argument("--reps", type=int, required=True)
    ap.add_argument("--s3-bucket", default=None)
    ap.add_argument("--s3-root", default=None, help="S3 root of the corpus (<root>/<arm>/rep_NN/{corpus,attempts}/)")
    ap.add_argument("--results-root", default=None, help="S3 prefix of the collect's results (for files not local)")
    a = ap.parse_args()
    man = load(os.path.join(a.root, "manifest.json"))
    n_bad = 0
    print(f"CUT: every rep's corpus at the probe's attempt count N")
    for e in man["approaches"]:
        arm = e["name"]
        os.makedirs(os.path.join(a.root, arm, "cut"), exist_ok=True)
        for rep in range(a.reps):
            d = cut_rep(a.root, arm, rep, a.s3_bucket, a.s3_root, a.results_root)
            with open(os.path.join(a.root, arm, "cut", f"rep_{rep:02d}.json"), "w") as f:
                json.dump(d, f, indent=1)
            if d["ok"]:
                print(f"  {arm:<28} rep{rep:02d}: N={d['N']} attempts, collect stopped at {d['attempts_at_stop']}, "
                      f"inputs used {d['n_inputs_used']} of {d['n_inputs_total']} (last used at attempt "
                      f"{d['attempts_at_last_used_input']})")
            else:
                n_bad += 1
                print(f"  {arm:<28} rep{rep:02d}: INVALID: {d['reason']}")
    return 0 if n_bad == 0 else 3


if __name__ == "__main__":
    sys.exit(main())
