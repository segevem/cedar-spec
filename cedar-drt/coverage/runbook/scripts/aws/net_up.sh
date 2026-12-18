#!/usr/bin/env bash
# net_up.sh - give the experiment instances internet access: NAT gateway + route table + S3 endpoint.
#
# WHY: when the account has VPC Block Public Access (block-ingress) switched on, an instance in the
# default subnet gets NO route to the internet, so the user-data bootstrap (package installs, rustup,
# elan, cargo) hangs silently and the instance never shows up in SSM. The fix is a NAT gateway that
# sits in a subnet WITH an internet-gateway route, plus a route table (0.0.0.0/0 -> NAT) that is
# associated with the subnet the instances are launched in (SUBNET_ID). A gateway VPC endpoint for
# S3 is added to the same route table so that S3 traffic (the k-path analysis of big guided corpora
# reads hundreds of GB) bypasses the NAT and its per-GB charge.
#
# Creates (billed while they exist, about 0.045 USD/hour for the NAT plus 0.045 USD per GB through it;
# the S3 endpoint and the route table are free): 1 Elastic IP, 1 NAT gateway, 1 route table,
# 1 route-table association, 1 S3 gateway endpoint. Tear down with net_down.sh when the run is over.
#
# Inputs (environment):
#   SUBNET_ID      required  the subnet the instances will be launched in (launch with the same SUBNET_ID)
#   NAT_SUBNET_ID  required  a subnet of the same VPC whose route table has 0.0.0.0/0 -> internet gateway
#   VPC_ID         optional  derived from SUBNET_ID when unset
#   NET_TAG        optional  names the resources and the state file (default: run)
#   S3_ENDPOINT    optional  1 (default) adds the S3 gateway endpoint, 0 skips it
#   AWS_PROFILE, REGION, RUNBOOK_STATE, CONFIRM   see README.md
# Output: $RUNBOOK_STATE/net-$NET_TAG.env with EIP_ALLOC, NAT_ID, RT_ID, ASSOC_ID, VPCE_ID, SUBNET_ID, VPC_ID
#   (net_down.sh reads it). Without CONFIRM=1 it only prints the commands it would run.
# Idempotent: refuses to run twice for the same NET_TAG while its state file exists.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/../lib/common.sh"
help_if_asked "${1:-}"

need SUBNET_ID NAT_SUBNET_ID
NET_TAG="${NET_TAG:-run}"
S3_ENDPOINT="${S3_ENDPOINT:-1}"
STATE="$(state_file "net-$NET_TAG.env")"
[[ ! -f "$STATE" ]] || die "state file $STATE exists: the network of NET_TAG=$NET_TAG is already up (or a teardown is pending). Run net_down.sh first or pick another NET_TAG."

TAGS_SPEC() { echo "ResourceType=$1,Tags=[{Key=Name,Value=exp-$2-$NET_TAG},{Key=purpose,Value=experiment-network}]"; }

if [[ -z "${VPC_ID:-}" ]]; then
  if is_confirmed; then
    VPC_ID="$(awsx ec2 describe-subnets --subnet-ids "$SUBNET_ID" --query 'Subnets[0].VpcId' --output text)"
  else
    VPC_ID="<vpc-of-$SUBNET_ID>"
  fi
fi
log "VPC=$VPC_ID  instance subnet=$SUBNET_ID  NAT subnet=$NAT_SUBNET_ID  tag=$NET_TAG  s3-endpoint=$S3_ENDPOINT"

if is_confirmed; then
  # The NAT subnet must route 0.0.0.0/0 to an internet gateway, or the NAT is useless.
  igw_routes="$(awsx ec2 describe-route-tables --filters "Name=association.subnet-id,Values=$NAT_SUBNET_ID" \
      --query "RouteTables[].Routes[?DestinationCidrBlock=='0.0.0.0/0' && starts_with(GatewayId||'','igw-')] | [] | length(@)" --output text)"
  if [[ "$igw_routes" == "0" || "$igw_routes" == "None" ]]; then
    # The subnet may use the VPC main route table instead of an explicit association.
    main_igw="$(awsx ec2 describe-route-tables --filters "Name=vpc-id,Values=$VPC_ID" "Name=association.main,Values=true" \
      --query "RouteTables[].Routes[?DestinationCidrBlock=='0.0.0.0/0' && starts_with(GatewayId||'','igw-')] | [] | length(@)" --output text)"
    [[ "$main_igw" != "0" && "$main_igw" != "None" ]] || die "NAT_SUBNET_ID=$NAT_SUBNET_ID has no 0.0.0.0/0 -> internet-gateway route"
  fi
fi

EIP="$(call eipalloc-PLAN ec2 allocate-address --domain vpc \
        --tag-specifications "$(TAGS_SPEC elastic-ip nat)" --query AllocationId --output text)"
NAT="$(call nat-PLAN ec2 create-nat-gateway --subnet-id "$NAT_SUBNET_ID" --allocation-id "$EIP" \
        --tag-specifications "$(TAGS_SPEC natgateway nat)" --query NatGateway.NatGatewayId --output text)"
# Record what exists as early as possible, so a failure half-way can still be torn down.
if is_confirmed; then echo "NET_TAG=$NET_TAG VPC_ID=$VPC_ID SUBNET_ID=$SUBNET_ID EIP_ALLOC=$EIP NAT_ID=$NAT" > "$STATE"; fi
if is_confirmed; then log "waiting for $NAT (about 1-2 minutes)"; awsx ec2 wait nat-gateway-available --nat-gateway-ids "$NAT"
else echo "DRY-RUN: aws ec2 wait nat-gateway-available --nat-gateway-ids $NAT" >&2; fi
RT="$(call rtb-PLAN ec2 create-route-table --vpc-id "$VPC_ID" \
        --tag-specifications "$(TAGS_SPEC route-table nat-rt)" --query RouteTable.RouteTableId --output text)"
if is_confirmed; then echo "RT_ID=$RT" >> "$STATE"; fi
call - ec2 create-route --route-table-id "$RT" --destination-cidr-block 0.0.0.0/0 --nat-gateway-id "$NAT" --query Return --output text >/dev/null
ASSOC="$(call rtbassoc-PLAN ec2 associate-route-table --route-table-id "$RT" --subnet-id "$SUBNET_ID" --query AssociationId --output text)"
if is_confirmed; then echo "ASSOC_ID=$ASSOC" >> "$STATE"; fi
VPCE=""
if [[ "$S3_ENDPOINT" == "1" ]]; then
  VPCE="$(call vpce-PLAN ec2 create-vpc-endpoint --vpc-id "$VPC_ID" --service-name "com.amazonaws.$REGION.s3" \
          --vpc-endpoint-type Gateway --route-table-ids "$RT" \
          --tag-specifications "$(TAGS_SPEC vpc-endpoint s3)" --query VpcEndpoint.VpcEndpointId --output text)"
  if is_confirmed; then echo "VPCE_ID=$VPCE" >> "$STATE"; fi
fi
echo "network up: NAT=$NAT RT=$RT ASSOC=$ASSOC VPCE=${VPCE:-none}  state=$STATE"
echo "Launch with: SUBNET_ID=$SUBNET_ID ./launch_run.sh ...   and when the run is over: CONFIRM=1 NET_TAG=$NET_TAG ./net_down.sh"
plan_notice
