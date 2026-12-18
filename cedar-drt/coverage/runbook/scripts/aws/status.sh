#!/usr/bin/env bash
# status.sh - READ-ONLY monitor of a run: instance states, the bootstrap/cloud-init tail from the EC2
# console (works even when the instance has no SSM agent yet, e.g. no internet), the tail of
# /var/log/cedar-exp.log through SSM (when the agent is online), and the progress in S3.
#
# Usage: status.sh [val|symcc]        (default: both targets that have an ids file for TAG)
# Inputs (environment):
#   TAG          the run (reads $RUNBOOK_STATE/run-$TAG-<target>.ids written by launch_run.sh), or
#   INSTANCES    "name:i-xxxx name:i-yyyy" explicitly (then TAG is only used for the S3 listing if BUCKET is set)
#   BUCKET       optional  enables the S3 progress lines (probe_final records, objects under the collect root)
#   LINES (6)    console lines per instance      SSM_TAIL (0)  1 = also tail the instance log through SSM
#   AWS_PROFILE, REGION, RUNBOOK_STATE
# What to look for: the probe is done when it has <reps x arms> probe_final_rep_NN.json records in
#   <target>-$TAG-probe/results/<arm>/throughput/; the collect finishes about when the probe does
#   ("===== done" in the console tail, instance state stopped).
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/../lib/common.sh"
help_if_asked "${1:-}"

LINES="${LINES:-6}"; SSM_TAIL="${SSM_TAIL:-0}"
declare -a ITEMS=()
if [[ -n "${INSTANCES:-}" ]]; then
  read -r -a ITEMS <<< "$INSTANCES"
else
  need TAG
  shorts=("${1:-val}" ); [[ -n "${1:-}" ]] || shorts=(val symcc)
  for s in "${shorts[@]}"; do
    f="$RUNBOOK_STATE/run-$TAG-$(target_short "$(resolve_target "$s")").ids"
    [[ -f "$f" ]] || { warn "no ids file $f"; continue; }
    while read -r ph id; do ITEMS+=("$s-$ph:$id"); done < "$f"
  done
fi
[[ ${#ITEMS[@]} -gt 0 ]] || die "no instances: set TAG (with an ids file) or INSTANCES"

for it in "${ITEMS[@]}"; do
  nm="${it%%:*}"; id="${it#*:}"
  st="$(awsx ec2 describe-instances --instance-ids "$id" --query 'Reservations[0].Instances[0].State.Name' --output text 2>&1 | head -1)"
  ssm="$(awsx ssm describe-instance-information --filters "Key=InstanceIds,Values=$id" --query 'InstanceInformationList[0].PingStatus' --output text 2>/dev/null || true)"
  echo "=== $nm $id state=$st ssm=${ssm:-None}"
  awsx ec2 get-console-output --instance-id "$id" --latest --output text 2>/dev/null \
    | grep -E 'cloud-init\[|=====|cedar-exp' | grep -v '^[[:space:]]*$' | tail -n "$LINES" | cut -c1-230 || true
  if [[ "$SSM_TAIL" == "1" && "$ssm" == "Online" ]]; then
    "$(dirname "${BASH_SOURCE[0]}")/ssm_run.sh" -c 'tail -n 8 /var/log/cedar-exp.log 2>&1 | cut -c1-220; uptime' "$id" || true
  fi
done

if [[ -n "${BUCKET:-}" && -n "${TAG:-}" ]]; then
  for s in ${1:-val symcc}; do
    short="$(target_short "$(resolve_target "$s")")"
    n="$(awsx s3 ls --recursive "s3://$BUCKET/$short-$TAG-probe/results/" 2>/dev/null | grep -c 'probe_final_rep_' || true)"
    c="$(awsx s3 ls --recursive "s3://$BUCKET/$short-$TAG-collect/results/" 2>/dev/null | grep -c 'collect_done_rep_' || true)"
    echo "S3 $short: probe_final records=$n  collect_done markers=$c (the collect copies the probe's records, so both grow)"
  done
fi
