#!/usr/bin/env bash
# levels.sh - recompute the stacked coverage levels L0..L3 of a finished run WITHOUT a replay, then re-plot
# them. Use it when mask falsification was skipped or killed (it takes hours: FALSIFY=0), so that the
# levels of the UNFALSIFIED masks (the static call-graph candidate lines) are on record: apply_levels.py
# with M_<feature>.falsified.tsv := M_<feature>.tsv, then plot_levels.py (levels_over_time.png,
# levels_final.png, levels_table.txt). Pass MASK_DIR to use real falsified masks instead
# (falsify_masks.py output, see README "falsification").
#
# Usage: levels.sh <results-dir> <val|symcc> [reps]
# Inputs (environment):
#   MASK_DIR   optional  a directory with M_annotation|template|error.falsified.tsv (default: unfalsified copies)
#   BACKUP     optional  1 (default): the files apply_levels.py rewrites are copied to <results-dir>/.levels-backup-<time>/ first
#   PLOT       optional  1 (default) also runs plot_levels.py; 0 only recomputes
#   RESAMPLES  optional  bootstrap resamples of the plot (plot_levels.py default)
# Needs in <results-dir> (fetch_results.sh summary timelines lines): manifest.json, <arm>/coverage/rep_NN_lines.json.gz,
#   rep_NN_over_time.json, <arm>/cut, <arm>/throughput.
# Output: rewrites <arm>/coverage/rep_NN_over_time.json, <arm>/analyze/rep_NN.json, coverage_compare.json,
#   masks_applied.json in place (see backup), writes levels_*.png and levels_table.txt.
# Idempotent: the result depends only on the lines files and the masks.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/../lib/common.sh"
help_if_asked "${1:-}"
[[ $# -ge 2 ]] || { help_if_asked --help; exit 2; }
ROOT="$(cd "$1" && pwd)"; KIND="$(target_short "$(resolve_target "$2")")"
REPS="${3:-$(python3 -c "import json,sys;print(json.load(open(sys.argv[1]))['reps'])" "$ROOT/manifest.json")}"
case "$KIND" in val) SCOPE="$EXP_SCRIPTS/masks/scope_validator.tsv";; symcc) SCOPE="$EXP_SCRIPTS/masks/scope_symcc.tsv";; *) die "target must be val or symcc";; esac
[[ -f "$SCOPE" ]] || die "scope file $SCOPE not found"
ls "$ROOT"/*/coverage/rep_00_lines.json.gz >/dev/null 2>&1 || die "no coverage/rep_NN_lines.json.gz under $ROOT: fetch_results.sh <root> <dir> lines"

if [[ -z "${MASK_DIR:-}" ]]; then
  MASK_DIR="$(mktemp -d)"; trap 'rm -rf "$MASK_DIR"' EXIT
  for f in annotation error template; do cp "$EXP_SCRIPTS/masks/M_$f.tsv" "$MASK_DIR/M_$f.falsified.tsv"; done
  echo "using the UNFALSIFIED masks (candidate lines as found by the static analysis)"
fi
if [[ "${BACKUP:-1}" == "1" ]]; then
  B="$ROOT/.levels-backup-$(date -u +%Y%m%dT%H%M%SZ)"; mkdir -p "$B"
  (cd "$ROOT" && find . -path './.levels-backup-*' -prune -o \( -path '*/coverage/rep_*_over_time.json' -o -path '*/analyze/rep_*.json' \
       -o -name coverage_compare.json -o -name masks_applied.json \) -type f -print \
     | while read -r f; do mkdir -p "$B/$(dirname "$f")"; cp -p "$f" "$B/$f"; done)
  echo "backup of the files to be rewritten: $B"
fi
python3 "$EXP_SCRIPTS/apply_levels.py" --root "$ROOT" --scope "$SCOPE" --mask-dir "$MASK_DIR" --reps "$REPS"
if [[ "${PLOT:-1}" == "1" ]]; then
  python3 "$EXP_SCRIPTS/plot_levels.py" --root "$ROOT" --reps "$REPS" ${RESAMPLES:+--resamples "$RESAMPLES"}
  echo "wrote $ROOT/levels_over_time.png $ROOT/levels_final.png $ROOT/levels_table.txt"
fi
