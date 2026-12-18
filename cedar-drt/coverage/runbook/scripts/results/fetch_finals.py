#!/usr/bin/env python3
"""Download <s3root>/results/<arm>/coverage/rep_NN_final.profdata into <dest>/<arm>/coverage/ (S3 read-only, threaded).
Usage: fetch_finals.py <S3ROOT of the collect> <dest-dir>      env: BUCKET (required), AWS_PROFILE, REGION
NB: these profdata can only be read by the toolchain that built the replay binary (see README, falsification);
falsify_masks_parallel.py falls back to the lines files, so this download is optional."""
import concurrent.futures as cf
import os
import sys

import boto3
from botocore.config import Config

if len(sys.argv) != 3 or not os.environ.get("BUCKET"):
    sys.exit(__doc__)
B = os.environ["BUCKET"]
s3root, dest = sys.argv[1], sys.argv[2]
prof = os.environ.get("AWS_PROFILE")
sess = boto3.Session(profile_name=prof) if prof and prof != "default" else boto3.Session()
s3 = sess.client("s3", region_name=os.environ.get("REGION", "us-east-1"), config=Config(max_pool_connections=64))
keys, tok = [], None
while True:
    kw = dict(Bucket=B, Prefix=f"{s3root}/results/")
    if tok:
        kw["ContinuationToken"] = tok
    r = s3.list_objects_v2(**kw)
    keys += [o["Key"] for o in r.get("Contents", []) if o["Key"].endswith("_final.profdata")]
    if not r.get("IsTruncated"):
        break
    tok = r["NextContinuationToken"]


def get(k):
    rel = k[len(f"{s3root}/results/"):]
    p = os.path.join(dest, rel)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    s3.download_file(B, k, p)
    return rel


with cf.ThreadPoolExecutor(32) as ex:
    for _ in ex.map(get, keys):
        pass
print(len(keys), "finals")
