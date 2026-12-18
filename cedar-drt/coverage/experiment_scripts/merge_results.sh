#!/bin/bash
#
# Join the results of the two instances of a run (the probe's and the collect's) into one directory,
# so that the plots can use both: the throughput curves come from the probe, the coverage curves and
# the k-path metrics from the collect.
#
#   merge_results.sh <probe-results> <collect-results> <out-dir>
#
# Each of the first two is an S3 URI (s3://bucket/<S3ROOT>/results) or a local directory, as
# launch.sh reports them. The two result trees do not share a file name apart from manifest.json (the
# collect's is kept) and the summary files, which are made again by the plots:
#
#   probe   <arm>/throughput/rep_NN.json, probe_final_rep_NN.json, _fuzz_stats_rep_NN.json, probe_repNN.log
#   collect <arm>/throughput/collect_rep_NN.json, collect_done_rep_NN.json, <arm>/collect/...,
#           <arm>/cut/..., <arm>/analyze/..., <arm>/coverage/..., invalid_reps.json, coverage_compare.json,
#           manifest.json; and copies of the probe's rep_NN.json and probe_final_rep_NN.json, which the
#           collect fetched when the probe's record arrived (identical to the probe's)
#
# The cut (<arm>/cut/rep_NN.json, made on the collect instance by PHASES=collect/coverage) is what every
# result uses. Then it checks that every (arm, rep) has the probe's timeline (the time axis), lists the
# INVALID reps (no probe record, no valid cut), and prints the command that makes the combined plots:
#
#   PHASES=plot OUT=<out-dir> REPS=<n> APPROACHES_FILE=<file> experiment_scripts/run_experiment.sh
set -euo pipefail
PROBE="${1:?usage: merge_results.sh <probe-results> <collect-results> <out-dir>}"
COLLECT="${2:?usage: merge_results.sh <probe-results> <collect-results> <out-dir>}"
OUT="${3:?usage: merge_results.sh <probe-results> <collect-results> <out-dir>}"
# (the kept rep_NN_final.profdata files are large and the plots do not need them: not merged here)
SKIP=(--exclude "*.png" --exclude "bootstrap_ci.json" --exclude "*.profraw" --exclude "*.profdata")

fetch() { # <src> <dst> [extra excludes...]
  local src="$1" dst="$2"; shift 2
  mkdir -p "$dst"
  if [[ "$src" == s3://* ]]; then
    aws s3 sync "$src" "$dst" --only-show-errors "${SKIP[@]}" "$@"
  else
    local ex=(); for p in "$@"; do ex+=("${p}"); done
    rsync -a --exclude '*.png' --exclude bootstrap_ci.json --exclude '*.profraw' --exclude '*.profdata' "${ex[@]}" "$src"/ "$dst"/
  fi
}

mkdir -p "$OUT"
fetch "$COLLECT" "$OUT"
# The probe's tree: only what the collect's tree lacks (never its manifest).
if [[ "$PROBE" == s3://* ]]; then
  fetch "$PROBE" "$OUT" --exclude "manifest.json" --exclude "coverage_compare.json" --exclude "invalid_reps.json"
else
  fetch "$PROBE" "$OUT" --exclude manifest.json --exclude coverage_compare.json --exclude invalid_reps.json
fi

python3 - "$OUT" <<'PY'
import json, os, sys
root = sys.argv[1]
man = json.load(open(os.path.join(root, "manifest.json")))
missing, invalid = [], []
for a in man["approaches"]:
    for rep in range(man["reps"]):
        d = os.path.join(root, a["name"])
        # the probe's timeline is the time axis: required; its completion record and the collect's
        # marker and cut decide whether the rep is valid (an invalid rep is listed, not an error)
        if not os.path.isfile(os.path.join(d, f"throughput/rep_{rep:02d}.json")):
            missing.append(f"{a['name']}/throughput/rep_{rep:02d}.json")
        cut = os.path.join(d, f"cut/rep_{rep:02d}.json")
        if not os.path.isfile(os.path.join(d, f"throughput/probe_final_rep_{rep:02d}.json")):
            invalid.append(f"{a['name']} rep{rep:02d}: no probe completion record")
        elif not os.path.isfile(cut):
            invalid.append(f"{a['name']} rep{rep:02d}: no cut (run PHASES=coverage on the collect's results)")
        elif not json.load(open(cut)).get("ok"):
            invalid.append(f"{a['name']} rep{rep:02d}: {json.load(open(cut)).get('reason')}")
if missing:
    print(f"ERROR: {len(missing)} probe timelines are missing after the merge, e.g. {missing[:4]}")
    sys.exit(1)
for x in invalid:
    print("INVALID " + x)
print(f"merged: {len(man['approaches'])} approaches x {man['reps']} reps, probe timelines present, "
      f"{len(invalid)} invalid rep(s)")
print(f"plots:  PHASES=plot OUT={root} REPS={man['reps']} APPROACHES_FILE=<the approaches file> "
      f"experiment_scripts/run_experiment.sh")
PY
