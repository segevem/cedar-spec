#!/usr/bin/env bash
# plots.sh - regenerate EVERY graph and table of a finished run from its downloaded results, into a new
# directory, without touching the results (inputs are exposed to the plot scripts through a farm of
# symlinks, so nothing in <results-dir> is overwritten). The scripts it runs are the ones run_experiment.sh
# runs in its plot step, plus the extras made after the run:
#   CI table + health        run_health.py, bootstrap_ci.py (bootstrap_ci.json), plot_ci.py (bootstrap_ci.png)
#   over-time curves         throughput (valid inputs, cumulative), throughput_rate (valid inputs per second),
#                            cumulative_3paths / 2paths, unique_inputs, source_lines_covered; plus SYMLOG-x versions
#                            of source_lines_covered and cumulative_3paths (they spread the first seconds)
#   stacked levels           levels_over_time.png, levels_final.png, levels_table.txt (+ symlog), plot_levels.py
#   early zoom               coverage_early_zoom.png (early_zoom.py)
#   coverage comparison      coverage_compare.png, treemaps (specimen union, handwritten union, diff)
#   features                 features_*.png, features_summary.json, features_table.txt (plot_features.py; needs the
#                            `features` preset and the per-input tag files, which fetch_results.sh does not download:
#                            skipped unless <arm>/features/rep_NN.tags.bin exist) and gettag_over_run.png
# The axis labels are fixed there: throughput is "valid inputs (cumulative)" / "valid inputs per second" (an input counts
# once it is valid; discards are not in it) and the levels are "covered lines in scope".
#
# Usage: plots.sh <results-dir> <val|symcc> [reps]
# Inputs (environment):
#   OUTDIR      where the new files go (default <results-dir>/replot)
#   BOOTSTRAP   bootstrap resamples (default 2000; the run itself used 10000)
#   SKIP        comma list of steps to skip: ci,overtime,symlog,levels,early,compare,treemap,features,gettag
#   STRICT=1    exit non-zero if any step failed (default: report and carry on, like run_experiment.sh)
#   (fetch first: fetch_results.sh <root> <dir> summary timelines lines [features0])
# Output: PNG/JSON/TXT files in OUTDIR and a one-line status per step. Idempotent (re-running overwrites OUTDIR files only).
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/../lib/common.sh"
help_if_asked "${1:-}"
[[ $# -ge 2 ]] || { help_if_asked --help; exit 2; }
ROOT="$(cd "$1" && pwd)"; KIND="$(target_short "$(resolve_target "$2")")"
REPS="${3:-$(python3 -c "import json,sys;print(json.load(open(sys.argv[1]))['reps'])" "$ROOT/manifest.json")}"
OUTDIR="${OUTDIR:-$ROOT/replot}"; mkdir -p "$OUTDIR"; OUTDIR="$(cd "$OUTDIR" && pwd)"
BOOTSTRAP="${BOOTSTRAP:-2000}"; SKIP=",${SKIP:-},"
skip() { [[ "$SKIP" == *",$1,"* ]]; }
RES="$RB_SCRIPTS_DIR/results"
mapfile -t ARMS < <(python3 -c "import json,sys;print('\n'.join(a['name'] for a in json.load(open(sys.argv[1]))['approaches']))" "$ROOT/manifest.json")

# The farm: every input of ROOT as a symlink, except the files the plot scripts (re)write.
FARM="$OUTDIR/.farm"; rm -rf "$FARM"; mkdir -p "$FARM"
for e in "$ROOT"/* "$ROOT"/.[!.]*; do
  b="$(basename "$e")"
  case "$b" in replot|.farm|.levels-backup-*|*.png|bootstrap_ci.json|run_health.json|features_summary.json|features_table.txt|levels_table.txt) continue;; esac
  [[ -e "$e" ]] && ln -s "$e" "$FARM/$b"
done
FAILED=(); NSTEP=0
step() { # step <name> <description> cmd...  (runs in OUTDIR-farm, failure is recorded, not fatal)
  local name="$1" desc="$2"; shift 2; NSTEP=$((NSTEP + 1)); local log="$OUTDIR/.log.$(printf %02d "$NSTEP").$name"
  if skip "$name"; then echo "  skip  $desc"; return 0; fi
  if ( "$@" ) > "$log" 2>&1; then echo "  ok    $desc"; else echo "  FAIL  $desc  (see $log)"; FAILED+=("$desc"); fi
}
# rename a file a script just wrote into the farm (no-op when the names are equal)
mvf() { [[ "$1" == "$2" ]] || mv -f "$FARM/$1" "$FARM/$2"; }
PY() { python3 "$EXP_SCRIPTS/$1" --root "$FARM" "${@:2}"; }

if ! python3 -c "
import glob,json,sys
bad=[f for f in glob.glob('$ROOT/*/analyze/rep_*.json') if 'source_lines_covered' not in json.load(open(f))]
sys.exit(1 if bad else 0)"; then
  echo "  NOTE  some analyze/rep_NN.json lack source_lines_covered: the CI table will fail. Run: python3 -I $RES/restamp_analyze.py --root $ROOT"
fi
step ci "run health"          PY run_health.py --reps "$REPS"
step ci "CI table"            PY bootstrap_ci.py --reps "$REPS" --resamples "$BOOTSTRAP" --groups probe,analyze,coverage --names "${ARMS[@]}"
step ci "CI plot"             PY plot_ci.py
# pot METRIC XSCALE OUTNAME: one over-time plot (the script always writes over_time_<metric>.png: rename it).
pot() {
  PY plot_over_time.py --metric "$1" --reps "$REPS" --xscale "$2" || return 1
  local w="over_time_$1.png"   # (with --xscale symlog the script already adds a _symlog suffix)
  [[ "$2" == symlog && -f "$FARM/over_time_$1_symlog.png" ]] && w="over_time_$1_symlog.png"
  mvf "$w" "$3"
}
# plv XSCALE SUFFIX: the stacked-level plots.
plv() { PY plot_levels.py --reps "$REPS" --xscale "$1" && mvf levels_over_time.png "levels_over_time$2.png" \
          && mvf levels_final.png "levels_final$2.png"; }
# The scripts always write the same file name, so the symlog variants are made FIRST and the linear ones last.
step symlog "over time: source_lines_covered (symlog x)" pot source_lines_covered symlog over_time_source_lines_covered_symlog.png
step symlog "over time: cumulative_3paths (symlog x)"    pot cumulative_3paths symlog over_time_cumulative_3paths_symlog.png
step levels "stacked levels (symlog x)"   plv symlog _symlog
for m in throughput throughput_rate cumulative_3paths cumulative_2paths unique_inputs source_lines_covered; do
  step overtime "over time: $m" pot "$m" linear "over_time_$m.png"
done
step levels "stacked levels"              plv linear ""
step early "early zoom"       python3 -I "$RES/early_zoom.py" --root "$FARM" --reps "$REPS" --out "$FARM/coverage_early_zoom.png"
step compare "coverage comparison" PY plot_coverage_compare.py
for w in specimen_union handwritten_union; do step treemap "treemap $w" PY plot_coverage_treemap.py --which "$w"; done
step treemap "treemap diff" PY plot_coverage_treemap.py --mode diff
if ls "$ROOT/${ARMS[0]}/features/"rep_*.tags.bin >/dev/null 2>&1; then
  step features "feature plots" PY plot_features.py --reps "$REPS"
else echo "  skip  feature plots (no <arm>/features/rep_NN.tags.bin: they are not downloaded by default)"; fi
if ls "$ROOT/${ARMS[0]}/features/"rep_00.json "$ROOT/${ARMS[0]}/features_rep_00.json" >/dev/null 2>&1 || ls "$ROOT"/*/features/rep_00.json >/dev/null 2>&1; then
  step gettag "getTag over the run" python3 -I "$RES/gettag_over_run.py" --root "$FARM" --out "$FARM/gettag_over_run.png"
else echo "  skip  getTag over the run (fetch_results.sh ... features0)"; fi

# Collect what the scripts wrote: regular files at the top level of the farm.
find "$FARM" -maxdepth 1 -type f -exec mv -f {} "$OUTDIR/" \;
rm -rf "$FARM"
echo "wrote $(ls "$OUTDIR" | grep -cE '\.(png|json|txt)$') files to $OUTDIR"
if [[ ${#FAILED[@]} -gt 0 ]]; then echo "failed steps: ${FAILED[*]}"; [[ "${STRICT:-0}" != "1" ]] || exit 1; fi
