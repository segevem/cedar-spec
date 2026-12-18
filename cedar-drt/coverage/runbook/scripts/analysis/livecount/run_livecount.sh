#!/usr/bin/env bash
# run_livecount.sh - LIVE operator counts of a finished run: for each arm and rep, the first and last N batches
# of its corpus are decoded and every policy is typechecked by the strict validator in every request environment;
# the nodes of the TYPED trees (what the validator actually checks, dead branches dropped) are counted by kind,
# with hasTag-guard tracking for getTag and per-extension-function names. Output feeds agg.py/compact.py and
# ../ext_function_tables.py.
#
# Usage: run_livecount.sh <results-dir> <collect S3ROOT> <outdir> [windows=100] [reps=all]
#   <results-dir>  downloaded results (fetch_results.sh ... summary): manifest.json and <arm>/cut/rep_NN.json
#   <outdir>       gets data/ (downloaded batches, resumable), manifest_<N>.json, all_<N>.jsonl, tables_<N>.md
# Inputs (environment): BUCKET (required), AWS_PROFILE, REGION, CARGO_TARGET_DIR (default <outdir>/target; pass a
#   shared one to skip a rebuild), SKIP_FETCH=1 (data/ and the manifest already there), PYTHON (default python3; needs boto3
#   for the fetch). Builds with `cargo build --release` against the Cedar checkout this tree uses (no Lean needed).
# Output: <outdir>/tables_<N>.md (the tables), all_<N>.jsonl (the raw per-arm/rep/window counts).
# Reads about 7 GB from S3 for 6 arms x 15 reps x 2 windows x 100 batches; runs in a few minutes on 32 cores.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/../../lib/common.sh"
help_if_asked "${1:-}"
[[ $# -ge 3 ]] || { help_if_asked --help; exit 2; }
RESULTS="$(cd "$1" && pwd)"; S3ROOT="$2"; mkdir -p "$3"; OUTDIR="$(cd "$3" && pwd)"; N="${4:-100}"; REPS_ARG="${5:-}"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PY="${PYTHON:-python3}"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$OUTDIR/target}"
MAN="$OUTDIR/manifest_$N.json"
if [[ "${SKIP_FETCH:-0}" != "1" ]]; then
  need BUCKET
  "$PY" "$HERE/scripts/fetch.py" --s3root "$S3ROOT" --results "$RESULTS" --out "$OUTDIR/data" --manifest "$MAN" --windows "$N" ${REPS_ARG:+--reps "$REPS_ARG"}
fi
[[ -f "$MAN" ]] || die "no manifest $MAN (run without SKIP_FETCH)"
(cd "$HERE" && cargo build --release > "$OUTDIR/build.log" 2>&1) || { tail -20 "$OUTDIR/build.log"; die "build failed"; }
"$CARGO_TARGET_DIR/release/livecount" "$MAN" "$OUTDIR/all_$N.jsonl"
"$PY" -I "$HERE/scripts/agg.py" "$OUTDIR/all_$N.jsonl" > "$OUTDIR/tables_$N.md"
echo "wrote $OUTDIR/tables_$N.md (and all_$N.jsonl); compact view: python3 $HERE/scripts/compact.py $OUTDIR/all_$N.jsonl"
