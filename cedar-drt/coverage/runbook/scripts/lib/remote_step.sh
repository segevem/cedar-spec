# shellcheck shell=bash
# remote_step.sh - helper sourced by recover_postprocess.sh and analysis_bg.sh: build a payload
# (exports + aws/remote/env.sh + aws/remote/<step>.sh) and send it to an instance through ssm_run.sh.
# Requires common.sh to be sourced.

REMOTE_DIR="$RB_SCRIPTS_DIR/aws/remote"

# build_payload STEP: print the script to run on the instance.
build_payload() {
  local step="$1" v
  [[ -f "$REMOTE_DIR/$step.sh" ]] || die "no remote step '$step' (have: $(cd "$REMOTE_DIR" && ls | sed 's/\.sh$//' | grep -v '^env$' | tr '\n' ' '))"
  echo '#!/bin/bash'
  echo 'set -uo pipefail'
  for v in SRC_PREFIX FALSIFY COV_JOBS FEATURE_JOBS RESTORE_SCRIPTS KILL_STALE ARMS CORPUS_CUT_S3; do
    if [[ -n "${!v+x}" ]]; then printf 'export %s=%q\n' "$v" "${!v}"; fi
  done
  cat "$REMOTE_DIR/env.sh" "$REMOTE_DIR/$step.sh"
}

# wait_ssm_online ID: wait (up to 5 minutes) until the SSM agent of the instance is Online.
wait_ssm_online() {
  local id="$1" s i
  for i in $(seq 1 30); do
    s="$(awsx ssm describe-instance-information --filters "Key=InstanceIds,Values=$id" --query 'InstanceInformationList[0].PingStatus' --output text 2>/dev/null || true)"
    [[ "$s" == Online ]] && return 0
    sleep 10
  done
  die "instance $id: SSM agent is not Online after 5 minutes (state: ${s:-unknown}). Stopped? No internet (see net_up.sh)? Check status.sh."
}

# start_if_stopped ID: with START=1 and CONFIRM=1, start a stopped instance and wait for SSM.
start_if_stopped() {
  local id="$1" st
  st="$(awsx ec2 describe-instances --instance-ids "$id" --query 'Reservations[0].Instances[0].State.Name' --output text)"
  echo "instance $id is $st"
  if [[ "$st" == stopped ]]; then
    [[ "${START:-0}" == "1" ]] || die "instance is stopped: re-run with START=1 (and CONFIRM=1) to start it"
    is_confirmed && { awsx ec2 start-instances --instance-ids "$id" --query 'StartingInstances[0].CurrentState.Name' --output text; sleep 20; }
  fi
  [[ "$st" == running || "$st" == stopped ]] || die "instance is $st"
}

# run_step STEP ID: the whole thing, honouring CONFIRM.
run_step() {
  local step="$1" id="$2" tmp
  tmp="$(mktemp)"; build_payload "$step" > "$tmp"
  echo "step '$step' on $id (payload $(wc -c < "$tmp") bytes)"
  if ! is_confirmed; then
    echo "--- payload head (first 12 lines) ---"; head -12 "$tmp"; echo "..."
    rm -f "$tmp"; plan_notice; return 0
  fi
  start_if_stopped "$id"
  wait_ssm_online "$id"
  WAIT_SECS="${WAIT_SECS:-60}" "$RB_SCRIPTS_DIR/aws/ssm_run.sh" -f "$tmp" "$id"
  rm -f "$tmp"
}
