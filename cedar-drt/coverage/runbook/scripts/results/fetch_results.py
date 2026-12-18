#!/usr/bin/env python3
"""Download (parts of) a finished run's results from S3, read-only.

Usage:
  fetch_results.py --bucket B --prefix <S3ROOT>/results --dest DIR [--preset P ...] [--filter 'include:GLOB' ...]
                   [--threads 16] [--backend auto|boto3|cli] [--dry-run]

Presets (combine freely; each is an ordered list of aws-cli style include/exclude filters, last match wins,
GLOBs match across '/'):
  summary    the top-level json/png/log, the CI table, the per-arm probe records (probe_final/collect_done),
             the per-rep coverage timelines and gates, the cuts, the k-path analysis. Enough for
             summarize.py and the level plots. About 75 MB for a 6-arm x 15-rep run (the k-path rep files).
  timelines  the probe/collect timelines and fuzz stats (the time axis of every over-time plot); tens of MB.
  lines      coverage/rep_NN_lines.json.gz (covered lines after each replay range): only_hw_lines.py,
             apply_levels.py, falsification with the lines-file shortcut. About 100 KB per rep.
  features   <arm>/features/rep_NN.json (feature incidence windows): gettag_over_run.py, plot_features.py.
             About 15 MB per rep (500 MB for 6 arms x 15 reps): for one rep use --filter 'include:*/features/rep_00.json'
             after --preset lines (or `features0` below). Not the per-input tag files.
  features0  only rep 00 of the feature windows (about 6 x 15 MB).
  profdata   coverage/rep_NN_final.profdata (the kept final coverage of each rep; big): falsification.
  plots      only the *.png.
  all        everything under the prefix except *.profraw.
Backends: boto3 (threaded; used when importable) or the aws CLI (`aws s3 sync` with the same filters).
Existing files with the same size are skipped, so re-running is cheap. Never writes to S3.
Environment: AWS_PROFILE (optional; the default credential chain otherwise), REGION (default us-east-1).
"""
import argparse
import fnmatch
import os
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

PRESETS = {
    "summary": [
        ("include", "*.json"), ("include", "*.png"), ("include", "*.log"),
        ("exclude", "*/features/*"), ("exclude", "*/manifest/*"), ("exclude", "*/collect/*"),
        ("exclude", "*/coverage/*"), ("exclude", "*/throughput/*"),
        ("include", "*/throughput/probe_final_rep_*.json"), ("include", "*/throughput/collect_done_rep_*.json"),
        ("include", "*/throughput/collect_invalid_rep_*.json"),
        ("include", "*/coverage/rep_*_over_time.json"), ("include", "*/coverage/rep_*_gate.json"),
    ],
    "timelines": [
        ("include", "*/throughput/rep_*.json"), ("include", "*/throughput/collect_rep_*.json"),
        ("include", "*/throughput/_fuzz_stats_rep_*.json"), ("include", "*/collect/_fuzz_stats_rep_*.json"),
    ],
    "lines": [("include", "*/coverage/rep_*_lines.json.gz")],
    "features": [("include", "*/features/rep_??.json")],
    "features0": [("include", "*/features/rep_00.json")],
    "profdata": [("include", "*/coverage/rep_*_final.profdata")],
    "plots": [("include", "*.png")],
    "all": [("exclude", "*.profraw")],
}


def selected(rel, filters):
    state = True
    for kind, pat in filters:
        if fnmatch.fnmatchcase(rel, pat):
            state = kind == "include"
    return state


ORDER = ["all", "summary", "plots", "timelines", "lines", "features", "features0", "profdata"]


def build_filters(presets, extra):
    for p in presets:
        if p not in PRESETS:
            sys.exit(f"unknown preset {p!r}; have {sorted(PRESETS)}")
    ps = sorted(set(presets), key=ORDER.index)
    f = [] if "all" in ps else [("exclude", "*")]   # every preset but `all` selects by inclusion
    for p in ps:
        f += PRESETS[p]
    for e in extra:
        kind, _, pat = e.partition(":")
        if kind not in ("include", "exclude") or not pat:
            sys.exit("--filter must look like include:GLOB or exclude:GLOB")
        f.append((kind, pat))
    return f


def list_keys(client, bucket, prefix):
    tok = None
    while True:
        kw = dict(Bucket=bucket, Prefix=prefix)
        if tok:
            kw["ContinuationToken"] = tok
        r = client.list_objects_v2(**kw)
        for o in r.get("Contents", []):
            yield o["Key"], o["Size"]
        if not r.get("IsTruncated"):
            return
        tok = r["NextContinuationToken"]


def fetch_boto3(a, filters):
    import boto3
    from botocore.config import Config
    prof = os.environ.get("AWS_PROFILE")
    sess = boto3.Session(profile_name=prof) if prof and prof != "default" else boto3.Session()
    client = sess.client("s3", region_name=os.environ.get("REGION", "us-east-1"),
                         config=Config(max_pool_connections=a.threads * 2, retries={"max_attempts": 10, "mode": "adaptive"}))
    prefix = a.prefix.rstrip("/") + "/"
    todo, total = [], 0
    for key, size in list_keys(client, a.bucket, prefix):
        rel = key[len(prefix):]
        if not rel or not selected(rel, filters):
            continue
        dst = os.path.join(a.dest, rel)
        if os.path.isfile(dst) and os.path.getsize(dst) == size:
            continue
        todo.append((key, dst, size)); total += size
    print(f"{len(todo)} files to download, {total / 1e6:.1f} MB (boto3, {a.threads} threads){' [dry run]' if a.dry_run else ''}")
    if a.dry_run:
        for key, dst, size in todo[:20]:
            print("  ", key[len(prefix):], size)
        if len(todo) > 20:
            print(f"   ... and {len(todo) - 20} more")
        return

    def get(item):
        key, dst, _ = item
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        client.download_file(a.bucket, key, dst + ".part")
        os.replace(dst + ".part", dst)
        return 1
    done = 0
    with ThreadPoolExecutor(max_workers=a.threads) as ex:
        for n in ex.map(get, todo):
            done += n
            if done % 500 == 0:
                print(f"  {done}/{len(todo)}", flush=True)
    print(f"downloaded {done} files to {a.dest}")


def fetch_cli(a, filters):
    if not shutil.which("aws"):
        sys.exit("neither boto3 nor the aws CLI is available")
    cmd = ["aws", "s3", "sync", f"s3://{a.bucket}/{a.prefix.rstrip('/')}", a.dest, "--only-show-errors"]
    if os.environ.get("AWS_PROFILE") and os.environ["AWS_PROFILE"] != "default":
        cmd += ["--profile", os.environ["AWS_PROFILE"]]
    cmd += ["--region", os.environ.get("REGION", "us-east-1")]
    for kind, pat in filters:
        cmd += [f"--{kind}", pat]
    if a.dry_run:
        cmd.append("--dryrun")
    print("running:", " ".join(cmd))
    sys.exit(subprocess.call(cmd))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--bucket", default=os.environ.get("BUCKET"))
    ap.add_argument("--prefix", required=True, help="key prefix of the results, e.g. <S3ROOT>/results")
    ap.add_argument("--dest", required=True)
    ap.add_argument("--preset", action="append", default=[])
    ap.add_argument("--filter", action="append", default=[], help="extra filter, include:GLOB or exclude:GLOB (applied last)")
    ap.add_argument("--threads", type=int, default=16)
    ap.add_argument("--backend", choices=["auto", "boto3", "cli"], default="auto")
    ap.add_argument("--dry-run", action="store_true", help="list what would be downloaded, download nothing")
    a = ap.parse_args()
    if not a.bucket:
        sys.exit("--bucket (or BUCKET) is required")
    filters = build_filters(a.preset or ["summary"], a.filter)
    backend = a.backend
    if backend == "auto":
        try:
            import boto3  # noqa: F401
            backend = "boto3"
        except ImportError:
            backend = "cli"
    os.makedirs(a.dest, exist_ok=True) if not a.dry_run else None
    (fetch_boto3 if backend == "boto3" else fetch_cli)(a, filters)


if __name__ == "__main__":
    main()
