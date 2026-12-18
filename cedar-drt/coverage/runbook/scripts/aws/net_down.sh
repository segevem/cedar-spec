#!/usr/bin/env bash
# net_down.sh - delete what net_up.sh created: S3 endpoint, route-table association and route table,
# NAT gateway (waits until it is gone), Elastic IP. The reverse order of net_up.sh.
#
# DESTRUCTIVE: requires CONFIRM=1 (otherwise it prints what it would delete). Only the resources whose
# ids are in the state file written by net_up.sh are touched; nothing else is looked up or guessed.
# Instances that still need the NAT lose their internet access: stop/finish them first (stop.sh).
#
# Inputs (environment): NET_TAG (default run), RUNBOOK_STATE, AWS_PROFILE, REGION, CONFIRM
# Idempotent: each delete tolerates "already gone"; the state file is removed at the end.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/../lib/common.sh"
help_if_asked "${1:-}"

NET_TAG="${NET_TAG:-run}"
STATE="$(state_file "net-$NET_TAG.env")"
[[ -f "$STATE" ]] || die "no state file $STATE (nothing recorded for NET_TAG=$NET_TAG)"
# shellcheck disable=SC1090
eval "$(tr ' ' '\n' < "$STATE" | grep -E '^[A-Z_0-9]+=' | sed 's/^/export /')"
echo "will delete: endpoint=${VPCE_ID:-none} association=${ASSOC_ID:-none} route-table=${RT_ID:-none} nat=${NAT_ID:-none} eip=${EIP_ALLOC:-none}"
if ! is_confirmed; then plan_notice; exit 0; fi

tolerant() { "$@" 2>&1 | sed 's/^/  /' || true; }
[[ -z "${VPCE_ID:-}" ]]  || { log "deleting S3 endpoint $VPCE_ID";  tolerant awsx ec2 delete-vpc-endpoints --vpc-endpoint-ids "$VPCE_ID" --output text; }
[[ -z "${ASSOC_ID:-}" ]] || { log "disassociating $ASSOC_ID";       tolerant awsx ec2 disassociate-route-table --association-id "$ASSOC_ID"; }
[[ -z "${RT_ID:-}" ]]    || { log "deleting route table $RT_ID";    tolerant awsx ec2 delete-route-table --route-table-id "$RT_ID"; }
if [[ -n "${NAT_ID:-}" ]]; then
  log "deleting NAT gateway $NAT_ID"; tolerant awsx ec2 delete-nat-gateway --nat-gateway-id "$NAT_ID" --query NatGatewayId --output text
  for _ in $(seq 1 60); do
    s="$(awsx ec2 describe-nat-gateways --nat-gateway-ids "$NAT_ID" --query 'NatGateways[0].State' --output text 2>/dev/null || echo deleted)"
    [[ "$s" == deleted ]] && break; sleep 10
  done
  log "NAT state: $s"
  [[ "$s" == deleted ]] || die "NAT gateway not deleted yet; its Elastic IP cannot be released. Re-run net_down.sh."
fi
[[ -z "${EIP_ALLOC:-}" ]] || { log "releasing Elastic IP $EIP_ALLOC"; tolerant awsx ec2 release-address --allocation-id "$EIP_ALLOC"; }
rm -f "$STATE"
echo "network down (state file removed)."
