#!/usr/bin/env bash
# falsify.sh - falsify the feature-mask candidates of a finished run (about 2 minutes per target), then
# recompute the stacked levels with the falsified masks. Wraps falsify_masks_parallel.py (the patched
# experiment_scripts/falsify_masks.py: parallel boto3 prefetch of every needed corpus batch, ONE pass,
# cached on disk; the original fetched each batch with a serial `aws s3 cp`, which took HOURS) and levels.sh.
#
# What falsification is: the candidate lines of M_annotation / M_template / M_error are lines that, by static
# call-graph analysis, only that feature can reach. A candidate is FALSIFIED (put back into the denominator of
# L3) when some input WITHOUT the feature covers it. Evidence: reps whose inputs are all feature-free are used in
# full; mixed reps by a random sample of their feature-free inputs (--cap per feature).
#
# Usage: falsify.sh <results-dir> <val|symcc> <S3ROOT of the COLLECT> [reps]
# Needs in <results-dir> (fetch_results.sh <root> <dir> summary timelines lines; plus <arm>/features/rep_NN.tags.bin
#   from the instance/S3 for the per-input tags): manifest.json, coverage_replay.json, <arm>/cut, <arm>/coverage/rep_NN_lines.json.gz,
#   <arm>/features/rep_NN.tags.bin. Reads corpora from S3 (20-22 GB for a 6-arm x 15-rep run, about 260 MB/s):
#   run it on a machine with a fast link to S3 (an EC2 instance in the same region is best).
# Inputs (environment):
#   BUCKET (required), AWS_PROFILE, REGION
#   REPLAY_BIN  required  a replay binary (cedar-drt-coverage) built like the run's: for val the validator build
#                         (no Lean; target_cov_val), for symcc the symcc build (target_cov). The sampled inputs are
#                         replayed with it. (The EC2 final profdata cannot be read by a different rustc/LLVM, see README.)
#   OUT_DIR     optional  default <results-dir>/falsify
#   CAP (20000), JOBS (nproc-1), FETCH_THREADS (32), CACHE_DIR (default OUT_DIR/cache)
#   CONTROL     optional  assume-all-free | assume-all-free-sample: POSITIVE CONTROLS that show the method can falsify
#                         (every input counted as feature-free; the masks they write are NOT for use)
#   PYFLAGS     optional  python flags (default -I, isolated mode; set PYFLAGS= (empty) to let PYTHONPATH supply boto3 from another environment)
#   APPLY       1 (default) also apply the falsified masks with levels.sh; 0 only falsify
#   LD_LIBRARY_PATH must contain the Lean runtime when the replay binary links Lean (source the repo's set_env_vars.sh)
# Output: OUT_DIR/M_<feature>.falsified.tsv (THE masks), falsify_report.{json,txt}; then levels.sh rewrites the levels.
# Findings of the 2026-12-18 run: 0 lines falsified for every feature on both targets (README, "falsification").
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/../lib/common.sh"
help_if_asked "${1:-}"
[[ $# -ge 3 ]] || { help_if_asked --help; exit 2; }
need BUCKET REPLAY_BIN
ROOT="$(cd "$1" && pwd)"; KIND="$(target_short "$(resolve_target "$2")")"; S3ROOT="$3"
REPS="${4:-$(python3 -c "import json,sys;print(json.load(open(sys.argv[1]))['reps'])" "$ROOT/manifest.json")}"
[[ -x "$REPLAY_BIN" ]] || die "REPLAY_BIN=$REPLAY_BIN is not an executable"
case "$KIND" in val) SCOPE="$EXP_SCRIPTS/masks/scope_validator.tsv";; symcc) SCOPE="$EXP_SCRIPTS/masks/scope_symcc.tsv";; *) die "target must be val or symcc";; esac
OUT_DIR="${OUT_DIR:-$ROOT/falsify}"; mkdir -p "$OUT_DIR"
extra=()
case "${CONTROL:-}" in
  "") ;;
  assume-all-free) extra+=(--assume-all-free) ;;
  assume-all-free-sample) extra+=(--assume-all-free --force-sample) ;;
  *) die "CONTROL must be assume-all-free or assume-all-free-sample" ;;
esac
python3 -c "import boto3" 2>/dev/null || die "boto3 is required for the parallel prefetch (pip install boto3)"
python3 ${PYFLAGS--I} "$RB_SCRIPTS_DIR/results/falsify_masks_parallel.py" --root "$ROOT" --mask-dir "$EXP_SCRIPTS/masks" --out-dir "$OUT_DIR" \
  --scope "$SCOPE" --binary "$REPLAY_BIN" --cap "${CAP:-20000}" --jobs "${JOBS:-$(( $(nproc) > 1 ? $(nproc) - 1 : 1 ))}" \
  --s3-bucket "$BUCKET" --s3-root "$S3ROOT" --cache-dir "${CACHE_DIR:-$OUT_DIR/cache}" --fetch-threads "${FETCH_THREADS:-32}" "${extra[@]}"
head -40 "$OUT_DIR/falsify_report.txt"
if [[ -z "${CONTROL:-}" && "${APPLY:-1}" == "1" ]]; then
  MASK_DIR="$OUT_DIR" "$RB_SCRIPTS_DIR/results/levels.sh" "$ROOT" "$KIND" "$REPS"
fi
