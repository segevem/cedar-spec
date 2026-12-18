#!/usr/bin/env bash
# stop.sh - stop (or terminate) the instances of a run. Stopped instances still bill for their EBS
# volume (about 0.08-0.12 USD/GB-month, 120 GB each by default): terminate them when you do not
# need the built state or the on-instance files any more. Results are in S3 already.
#
# DESTRUCTIVE: requires CONFIRM=1 (otherwise it prints what it would do). ACTION=terminate also
# deletes the volumes (irreversible) and additionally requires I_KNOW_TERMINATE_IS_FINAL=1.
#
# Usage: stop.sh [val|symcc|all]      (default all)
# Inputs (environment): TAG (reads the ids files of launch_run.sh) or INSTANCES="name:i-xxxx ...";
#   ACTION (stop|terminate, default stop); AWS_PROFILE, REGION, RUNBOOK_STATE, CONFIRM
# Only instances listed in the ids file / INSTANCES are touched, never a tag or filter match.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/../lib/common.sh"
help_if_asked "${1:-}"

ACTION="${ACTION:-stop}"
case "$ACTION" in stop|terminate) ;; *) die "ACTION must be stop or terminate" ;; esac
declare -a IDS=() NAMES=()
if [[ -n "${INSTANCES:-}" ]]; then
  for it in $INSTANCES; do NAMES+=("${it%%:*}"); IDS+=("${it#*:}"); done
else
  need TAG
  which="${1:-all}"; [[ "$which" == all ]] && which="val symcc"
  for s in $which; do
    f="$RUNBOOK_STATE/run-$TAG-$(target_short "$(resolve_target "$s")").ids"
    [[ -f "$f" ]] || { warn "no ids file $f"; continue; }
    while read -r ph id; do NAMES+=("$s-$ph"); IDS+=("$id"); done < "$f"
  done
fi
[[ ${#IDS[@]} -gt 0 ]] || die "no instances selected"

echo "ACTION=$ACTION on:"
for i in "${!IDS[@]}"; do
  st="$(awsx ec2 describe-instances --instance-ids "${IDS[$i]}" --query 'Reservations[0].Instances[0].State.Name' --output text 2>&1 | head -1)"
  echo "  ${NAMES[$i]} ${IDS[$i]} (now: $st)"
done
if ! is_confirmed; then plan_notice; exit 0; fi
if [[ "$ACTION" == terminate ]]; then
  [[ "${I_KNOW_TERMINATE_IS_FINAL:-0}" == "1" ]] || die "ACTION=terminate also needs I_KNOW_TERMINATE_IS_FINAL=1"
  awsx ec2 terminate-instances --instance-ids "${IDS[@]}" --query 'TerminatingInstances[].[InstanceId,CurrentState.Name]' --output text
else
  awsx ec2 stop-instances --instance-ids "${IDS[@]}" --query 'StoppingInstances[].[InstanceId,CurrentState.Name]' --output text
  echo "stopped instances keep billing for EBS; terminate them (ACTION=terminate) when finished."
fi
