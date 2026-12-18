#!/usr/bin/env bash
# fetch_results.sh - download a finished run's results from S3 (read-only) into a local directory.
#
# Usage: fetch_results.sh <S3ROOT-or-results-prefix> <dest-dir> [preset ...]
#   preset: summary (default) | timelines | lines | features | features0 | profdata | plots | all   (see fetch_results.py -h)
#   A first argument that does not end in /results is taken as the run's S3ROOT and /results is appended.
# Inputs (environment): BUCKET (required), AWS_PROFILE, REGION, THREADS (16), DRY_RUN=1 (list only),
#   BACKEND=auto|boto3|cli (auto = boto3 when importable, else the aws CLI)
# Typical sequence for a finished two-instance run (validation):
#   fetch_results.sh val-$TAG-collect  runs/val  summary timelines     # numbers + over-time plots
#   fetch_results.sh val-$TAG-collect  runs/val  lines features        # only-handwritten lines, getTag plot
# Output: the same layout as the run's $OUT directory (<arm>/coverage/..., <arm>/throughput/..., ...).
# Idempotent: files already there with the same size are skipped.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/../lib/common.sh"
help_if_asked "${1:-}"
[[ $# -ge 2 ]] || { help_if_asked --help; exit 2; }
need BUCKET
root="$1"; dest="$2"; shift 2
case "$root" in */results) ;; *) root="${root%/}/results" ;; esac
args=(--bucket "$BUCKET" --prefix "$root" --dest "$dest" --threads "${THREADS:-16}" --backend "${BACKEND:-auto}")
[[ "${DRY_RUN:-0}" != "1" ]] || args+=(--dry-run)
presets=("$@"); [[ ${#presets[@]} -gt 0 ]] || presets=(summary)
for p in "${presets[@]}"; do args+=(--preset "$p"); done
exec python3 -I "$RB_SCRIPTS_DIR/results/fetch_results.py" "${args[@]}"
