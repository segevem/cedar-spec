#!/usr/bin/env bash
# launch_run.sh - launch the probe and the collect instance of ONE target (validation or SymCC).
# A real run puts the two phases on two instances at the same time: the probe (no logging) gives the
# attempt count N and the time axis; the collect (logging, corpus to S3, cut at N, k-path analysis,
# coverage replay, features, plots) stops each rep at the probe's N, polling the probe's S3 records.
# Wraps experiment_scripts/aws/launch.sh (which sizes the instance, writes the user-data and calls
# `aws ec2 run-instances`).
#
# Usage: launch_run.sh <val|symcc> [-h]
# Inputs (environment):
#   BUCKET, SRC_PREFIX   required  where package.sh put the sources
#   TAG                  required  names the run: S3 roots are <val|symcc>-$TAG-probe / -collect
#   REPS (15)            reps per approach           RUN_SECS (1800)  probe length in seconds
#   APPROACHES_FILE      optional  default: the 6-arm derived-vs-handwritten file of the target
#                                  (one line per arm: name generator strategy lean_size [fuzz_target])
#   SUBNET_ID            optional  subnet to launch in (set it when the default subnet has no internet; net_up.sh)
#   FALSIFY (0 here)     0 skips mask falsification (hours); run it separately, see README
#   MAX_LEN, HYBRID_K1, MAX_RESTARTS, COLLECT_GUARD_SECS, ON_FINISH(stop), INSTANCE_TYPE, EBS_GB, AMI_ID  passed through to launch.sh
#   AWS_PROFILE, REGION, RUNBOOK_STATE, CONFIRM   see README.md
# Output: $RUNBOOK_STATE/run-$TAG-<target>.ids  ("probe i-..." and "collect i-..." lines); logs of the
#   two launch.sh calls next to it. Without CONFIRM=1 launch.sh only prints the plan (no AWS call).
# NOT idempotent: refuses if the ids file exists (a run with this TAG was launched).
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/../lib/common.sh"
help_if_asked "${1:-}"
[[ $# -ge 1 ]] || { help_if_asked --help; exit 2; }

TARGET="$(resolve_target "${1:-}")"; SHORT="$(target_short "$TARGET")"
need BUCKET SRC_PREFIX TAG
export REPS="${REPS:-15}" RUN_SECS="${RUN_SECS:-1800}" FALSIFY="${FALSIFY:-0}"
APPROACHES_FILE="${APPROACHES_FILE:-$(default_approaches "$TARGET")}"
[[ -f "$APPROACHES_FILE" ]] || die "APPROACHES_FILE not found: '$APPROACHES_FILE'"
export BUCKET SRC_PREFIX TARGET APPROACHES_FILE CONFIRM
[[ -z "${SUBNET_ID:-}" ]] || export SUBNET_ID
IDS="$(state_file "run-$TAG-$SHORT.ids")"
[[ ! -f "$IDS" ]] || die "$IDS exists: a run with TAG=$TAG for $SHORT was already launched (ids: $(tr '\n' ' ' < "$IDS"))"

PROBE_ROOT="$SHORT-$TAG-probe"; COLLECT_ROOT="$SHORT-$TAG-collect"
LOGDIR="$RUNBOOK_STATE/launch-$TAG-$SHORT"; mkdir -p "$LOGDIR"
log "target=$TARGET reps=$REPS run_secs=$RUN_SECS approaches=$APPROACHES_FILE subnet=${SUBNET_ID:-<default>}"

PHASES=probe S3ROOT="$PROBE_ROOT" "$AWS_SCRIPTS/launch.sh" > "$LOGDIR/probe.log" 2>&1 || { cat "$LOGDIR/probe.log"; die "launch.sh (probe) failed"; }
PHASES=collect S3ROOT="$COLLECT_ROOT" PROBE_S3ROOT="$PROBE_ROOT" "$AWS_SCRIPTS/launch.sh" > "$LOGDIR/collect.log" 2>&1 || { cat "$LOGDIR/collect.log"; die "launch.sh (collect) failed"; }

if is_confirmed; then
  : > "$IDS"
  for ph in probe collect; do
    id="$(grep -o 'Launched i-[0-9a-f]*' "$LOGDIR/$ph.log" | head -1 | cut -d' ' -f2)"
    [[ -n "$id" ]] || die "no instance id in $LOGDIR/$ph.log"
    echo "$ph $id" >> "$IDS"
  done
  echo "launched:"; cat "$IDS"
  echo "S3 roots: s3://$BUCKET/$PROBE_ROOT/  s3://$BUCKET/$COLLECT_ROOT/  (results under .../results/)"
  echo "monitor: TAG=$TAG ./status.sh $SHORT"
else
  grep -E "^(  (instance type|jobs|phases|mode)|=== launch plan)" "$LOGDIR/probe.log" | head -8
  echo "(full plans: $LOGDIR/probe.log and $LOGDIR/collect.log)"
  plan_notice
fi
