#!/usr/bin/env bash
# ssm_run.sh - run a shell script or command on an instance through SSM and print its output.
# The script travels base64-encoded inside the command (limit about 90 KB), so no S3 and no ssh is needed.
#
# Usage: ssm_run.sh -f script.sh   <instance-id>     run a file
#        ssm_run.sh -c 'command'   <instance-id>     run a one-liner
# Inputs (environment):
#   WAIT_SECS (60)   how long to wait for the result (long jobs should start themselves with nohup and return)
#   SSM_TIMEOUT (300) execution timeout of the command on the instance
#   DRY_RUN=1        print the command that would be sent, send nothing
#   AWS_PROFILE, REGION
# Output: stdout/stderr of the remote command, status on the last line (exit status 0 = Success).
# Needs the instance to be running with an SSM agent that is Online (needs internet or SSM endpoints).
# Sending a command changes the instance: callers that start jobs (recover_postprocess.sh, ...) gate it
# with CONFIRM=1; this helper itself only sends what you give it.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/../lib/common.sh"
help_if_asked "${1:-}"

[[ $# -eq 3 ]] || { help_if_asked --help; exit 2; }
mode="$1"; arg="$2"; IID="$3"
case "$mode" in
  -f) [[ -f "$arg" ]] || die "no such file: $arg"; SCRIPT="$(cat "$arg")" ;;
  -c) SCRIPT="$arg" ;;
  *) die "first argument must be -f or -c" ;;
esac
WAIT_SECS="${WAIT_SECS:-60}"; SSM_TIMEOUT="${SSM_TIMEOUT:-300}"
B64="$(printf '%s\n' "$SCRIPT" | base64 -w0)"
(( ${#B64} < 92000 )) || die "script too large for one SSM command (${#B64} base64 bytes); split it or stage it through S3"
if [[ "${DRY_RUN:-0}" == "1" ]]; then
  echo "DRY-RUN: aws ssm send-command --instance-ids $IID --document-name AWS-RunShellScript ($(( ${#B64} )) base64 bytes)"
  printf '%s\n' "$SCRIPT" | head -20 | sed 's/^/  | /'; exit 0
fi
CID="$(awsx ssm send-command --instance-ids "$IID" --document-name AWS-RunShellScript --timeout-seconds "$SSM_TIMEOUT" \
        --parameters "{\"commands\":[\"echo $B64 | base64 -d | bash\"]}" --query Command.CommandId --output text)"
status=InProgress; end=$(( $(date +%s) + WAIT_SECS ))
while [[ "$status" == InProgress || "$status" == Pending ]] && (( $(date +%s) < end )); do
  sleep 3
  status="$(awsx ssm get-command-invocation --command-id "$CID" --instance-id "$IID" --query Status --output text 2>/dev/null || echo Pending)"
done
awsx ssm get-command-invocation --command-id "$CID" --instance-id "$IID" \
  --query '{o:StandardOutputContent,e:StandardErrorContent}' --output json \
  | python3 -c 'import json,sys; d=json.load(sys.stdin); sys.stdout.write(d["o"]); sys.stderr.write(d["e"])'
echo "[ssm status: $status; command id $CID]"
[[ "$status" == Success || "$status" == InProgress ]]
