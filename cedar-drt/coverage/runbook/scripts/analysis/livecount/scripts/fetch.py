#!/usr/bin/env python3
"""Download the corpus batches that livecount reads and write its manifest (S3 read-only, threaded).

Usage: fetch.py --s3root <collect S3ROOT> --results DIR --out DATA_DIR --manifest MANIFEST.json
                [--windows 100] [--reps 0,1,2,...] [--threads 64]
  env: BUCKET (required), AWS_PROFILE, REGION
  --results  a downloaded results tree (fetch_results.sh ... summary): <arm>/cut/rep_NN.json says how many batches
             and inputs each rep used (batches_used, n_inputs_used) and manifest.json lists the arms.
  --windows  number of 1000-input batches in each of two windows per rep: "early" = the first N batches, "late" = the last N
             (default 100 = 100k inputs; for a rep with fewer batches the two windows overlap).
Each manifest entry: {arm, rep, window, batch, max_inputs, path}; livecount reads them in parallel.
"""
import argparse
import concurrent.futures as cf
import json
import os
import sys

import boto3
from botocore.config import Config


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--s3root", required=True)
    ap.add_argument("--results", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--manifest", required=True)
    ap.add_argument("--windows", type=int, default=100)
    ap.add_argument("--reps", default=None, help="comma list (default: all reps in the manifest.json of --results)")
    ap.add_argument("--threads", type=int, default=64)
    a = ap.parse_args()
    bucket = os.environ.get("BUCKET") or sys.exit("BUCKET is required")
    man = json.load(open(os.path.join(a.results, "manifest.json")))
    arms = [x["name"] for x in man["approaches"]]
    reps = [int(x) for x in a.reps.split(",")] if a.reps else list(range(man["reps"]))
    prof = os.environ.get("AWS_PROFILE")
    sess = boto3.Session(profile_name=prof) if prof and prof != "default" else boto3.Session()
    s3 = sess.client("s3", region_name=os.environ.get("REGION", "us-east-1"), config=Config(max_pool_connections=a.threads * 2))
    jobs, entries = [], []
    for arm in arms:
        for r in reps:
            p = os.path.join(a.results, arm, "cut", f"rep_{r:02d}.json")
            if not os.path.isfile(p):
                print(f"  skip {arm} rep {r}: no cut file (invalid rep?)", file=sys.stderr)
                continue
            c = json.load(open(p))
            nb, nu = c["batches_used"], c["n_inputs_used"]
            for w, bs in (("early", range(0, min(a.windows, nb))), ("late", range(max(a.windows, nb - a.windows), nb))):
                for b in bs:
                    path = os.path.join(a.out, arm, f"rep_{r:02d}", f"batch_{b:06d}.bin")
                    entries.append(dict(arm=arm, rep=r, window=w, batch=b, max_inputs=min(1000, nu - 1000 * b), path=path))
                    jobs.append((f"{a.s3root}/{arm}/rep_{r:02d}/corpus/batch_{b:06d}.bin", path))

    def get(j):
        key, path = j
        if os.path.exists(path):
            return 0
        os.makedirs(os.path.dirname(path), exist_ok=True)
        body = s3.get_object(Bucket=bucket, Key=key)["Body"].read()
        with open(path + ".tmp", "wb") as f:
            f.write(body)
        os.rename(path + ".tmp", path)
        return len(body)

    with cf.ThreadPoolExecutor(a.threads) as ex:
        total = sum(ex.map(get, jobs))
    with open(a.manifest, "w") as f:
        json.dump(entries, f)
    print(f"downloaded {total / 1e9:.2f} GB, {len(jobs)} batch objects; manifest {a.manifest}")


if __name__ == "__main__":
    main()
