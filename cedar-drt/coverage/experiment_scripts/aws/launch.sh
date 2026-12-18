#!/bin/bash
#
# Configure + launch a single on-demand EC2 instance that builds the local code
# (via the S3 src tarball) and runs the multi-rep bootstrap-CI experiment,
# streaming results to S3 and stopping when done.
#
# Prereq: run ./package_and_upload.sh first (uploads src.tgz, and with LEAN_CACHE=1 the Lean archive).
#
# TWO INSTANCES. The probe (no logging) and the collect (logging, corpus, coverage replay, plots) are
# independent, so they go on two instances, each with its own S3ROOT, so that their timing runs do not
# share a machine and the two finish in about the same time:
#
#   TAG=symcc-derived-vs-hw-$(date -u +%Y%m%d)
#   PHASES=probe   S3ROOT=$TAG-probe                           CONFIRM=1 ./launch.sh   # instance A
#   PHASES=collect S3ROOT=$TAG-collect PROBE_S3ROOT=$TAG-probe CONFIRM=1 ./launch.sh   # instance B
#
# The collect has no preset duration: each rep runs until it has made as many attempts as the probe of
# the same arm and rep, whose completion record B polls for in A's results
# (s3://$BUCKET/$PROBE_S3ROOT/results/<arm>/throughput/probe_final_rep_NN.json). Start both together;
# COLLECT_GUARD_SECS (default 4*RUN_SECS) is only a failure guard.
#
# THE VALIDATION COMPARISON (Rust validator vs Lean validator) is the same, with
#   TARGET=validation-drt APPROACHES_FILE=$PWD/approaches.validation-derived-vs-hw.txt
# in front of each command. Its coverage replay is the Rust validator only (user_data_body.sh builds
# a replay binary without Lean and sets REPLAY_TARGET=rust-only).
#
# Their results are at s3://$BUCKET/$S3ROOT/results/ (the corpus of B at s3://$BUCKET/$S3ROOT/<arm>/rep_NN/).
# `merge_results.sh` joins the two result trees; then `PHASES=plot run_experiment.sh` makes the combined
# plots. PHASES=all runs the two phases one after the other on one instance.
#
# Everything is overridable by env var. With CONFIRM=1 it actually creates the
# IAM role (if missing) and launches; otherwise it prints the plan and exits
# (dry run) so you can review.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export AWS_PROFILE="${AWS_PROFILE:-default}"
REGION="${REGION:-us-east-1}"

# One config file drives run_experiment.sh, package_and_upload.sh, and this.
CONFIG="${CONFIG:-}"
[[ -n "$CONFIG" && -f "$CONFIG" ]] && { echo "sourcing config: $CONFIG"; source "$CONFIG"; }

# ---- experiment settings (passed into the instance) ----
REPS="${REPS:-15}"                      # 6 arms x 15 reps = 90 jobs, one per physical core of a c7i.48xlarge
RUN_SECS="${RUN_SECS:-3600}"            # the length of the probe: 3600 = 1 h (the collect stops at its attempt count)
PROBE_S3ROOT="${PROBE_S3ROOT:-}"        # PHASES=collect: the S3ROOT of the probe instance (where its records are)
PROBE_RESULTS_PREFIX="${PROBE_RESULTS_PREFIX:-${PROBE_S3ROOT:+$PROBE_S3ROOT/results}}"
COLLECT_GUARD_SECS="${COLLECT_GUARD_SECS:-$((4 * RUN_SECS))}"   # failure guard of a collect (INVALID past it)
PHASES="${PHASES:-all}"                 # probe | collect | all (see the header)
MAX_LEN="${MAX_LEN:-65536}"             # libFuzzer -max_len, the same for every guided arm
HYBRID_K1="${HYBRID_K1:-20000}"         # attempts of random generation before libFuzzer, in the hybrid arm
TARGET="${TARGET:-symcc-term-never-errors}"
SEED_BASE="${SEED_BASE:-0}"
SEED_STRIDE="${SEED_STRIDE:-1000000000}"
BOOTSTRAP="${BOOTSTRAP:-10000}"
# Per-generate wall-clock timeout: a pathological seed (e.g. Specimen backtrackFuel
# exploding in CapMerge/TypeOfCheck) is logged as SLOW_SEED and skipped, and
# generation continues — one bad seed never aborts a rep. 50s: legitimate sz20
# batches (1 schema + 100 policies) were observed taking up to ~22s to generate, so
# the timeout must clear that tail (a lower value would false-skip real inputs).
GENERATE_TIMEOUT_SECS="${GENERATE_TIMEOUT_SECS:-50}"
BUCKET="${BUCKET:-__S3_BUCKET__}"
SRC_PREFIX="${SRC_PREFIX:-bootstrap}"
S3ROOT="${S3ROOT:-ci-run-${PHASES//[^a-z]/-}-${REPS}reps-${RUN_SECS}s-$(date -u +%Y%m%dT%H%M%SZ)}"
RESULTS_PREFIX="${RESULTS_PREFIX:-$S3ROOT/results}"
APPROACHES_FILE="${APPROACHES_FILE:-$SCRIPT_DIR/approaches.symcc-derived-vs-hw.txt}"
# What the instance does when the run finishes:
#   stop      -> pause (keep the built EBS volume for warm reuse via run_on.sh) [default]
#   terminate -> destroy the instance
#   keep      -> leave it running
ON_FINISH="${ON_FINISH:-stop}"

# If the config defined an inline APPROACHES array, materialize it to a file so
# both the job-count sizing and the instance use the same list.
if [[ -n "${APPROACHES_SET:-}" && "${#APPROACHES[@]}" -gt 0 ]]; then
  APPROACHES_FILE="$(mktemp)"
  printf '%s\n' "${APPROACHES[@]}" > "$APPROACHES_FILE"
fi

# ---- infra settings ----
ROLE_NAME="${ROLE_NAME:-experiment-runner}"
PROFILE_NAME="${PROFILE_NAME:-experiment-runner}"
EBS_GB="${EBS_GB:-120}"
AMI_ID="${AMI_ID:-}"   # empty: the latest Amazon Linux 2023 AMI, looked up at launch (no AWS call in a dry run)

# ---- size the instance to the job count ----
# One job (one rep of one approach) per PHYSICAL core, so vCPU/2 cores, of which one is left to the
# system; run_experiment.sh does the same pinning. With PHASES=all the two phases run one after the
# other, so the job count is the same. If the jobs do not fit on the biggest instance they run in
# WAVES, each as long as RUN_SECS, which is printed below: reduce REPS (or split the approaches over
# instances) instead if that is not what you want.
NAPPROACH="$(grep -vcE '^[[:space:]]*(#|$)' "$APPROACHES_FILE")"
GUIDED_LAUNCH=0; FUSED_LAUNCH=0
awk 'NF>=5 && $1!~/^#/{f=1} END{exit !f}' "$APPROACHES_FILE" && GUIDED_LAUNCH=1
awk 'NF>=1 && NF<5 && $1!~/^#/{f=1} END{exit !f}' "$APPROACHES_FILE" && FUSED_LAUNCH=1
if (( GUIDED_LAUNCH == 1 && FUSED_LAUNCH == 1 )); then MODE_LABEL=MIXED
elif (( GUIDED_LAUNCH == 1 )); then MODE_LABEL=GUIDED
else MODE_LABEL=unguided; fi
JOBS=$(( NAPPROACH * REPS ))
autosize() { # smallest c7i with vCPU/2 - 1 >= JOBS
  for t in "8:c7i.2xlarge" "16:c7i.4xlarge" "32:c7i.8xlarge" "48:c7i.12xlarge" \
           "64:c7i.16xlarge" "96:c7i.24xlarge" "192:c7i.48xlarge"; do
    v="${t%%:*}"; name="${t#*:}"; [[ "$JOBS" -le $(( v / 2 - 1 )) ]] && { echo "$name"; return; }
  done
  echo "c7i.48xlarge"
}
INSTANCE_TYPE="${INSTANCE_TYPE:-$(autosize)}"
VCPU_OF() { case "$1" in *48xlarge)echo 192;; *24xlarge)echo 96;; *16xlarge)echo 64;; \
  *12xlarge)echo 48;; *8xlarge)echo 32;; *4xlarge)echo 16;; *2xlarge)echo 8;; *)echo 0;; esac; }
SLOTS=$(( $(VCPU_OF "$INSTANCE_TYPE") / 2 - 1 ))
WAVES=$(( SLOTS > 0 ? (JOBS + SLOTS - 1) / SLOTS : 0 ))
case "$PHASES" in all) PHASE_COUNT=2;; *) PHASE_COUNT=1;; esac
if [[ "$PHASES" == collect* || "$PHASES" == coverage* ]] && [[ -z "$PROBE_S3ROOT" && -z "${REUSE_CORPUS_S3ROOT:-}" ]]; then
  echo "ERROR: PHASES=$PHASES needs PROBE_S3ROOT (the S3ROOT of the probe instance): the collect stops at the probe's attempt count" >&2
  exit 1
fi
WALL_H="$(awk "BEGIN{printf \"%.1f\", $WAVES * $PHASE_COUNT * $RUN_SECS / 3600}")"

echo "=== launch plan ==="
cat <<EOF
  region          $REGION
  AMI             ${AMI_ID:-<latest Amazon Linux 2023, looked up at launch>}
  instance type   $INSTANCE_TYPE  (~$(VCPU_OF "$INSTANCE_TYPE") vCPU, on-demand)
  mode            ${MODE_LABEL}
  phases          $PHASES   (probe = no logging; collect = logging + corpus + coverage + plots)
  jobs            = $JOBS ($NAPPROACH approaches x $REPS reps), one per physical core: $SLOTS free cores
                  -> $WAVES wave(s) of ${RUN_SECS}s per phase, about ${WALL_H} h of timed runs (plus build and coverage replay)
  EBS             ${EBS_GB} GiB gp3
  reps            $REPS
  run length      RUN_SECS=$RUN_SECS  (the probe; the collect runs to the probe's attempt count, guard ${COLLECT_GUARD_SECS}s)
  probe records   ${PROBE_RESULTS_PREFIX:+s3://$BUCKET/$PROBE_RESULTS_PREFIX/<arm>/throughput/probe_final_rep_NN.json}${PROBE_RESULTS_PREFIX:-this instance (PHASES=all) / published to s3://$BUCKET/$RESULTS_PREFIX/ (PHASES=probe)}
  libFuzzer       -max_len=$MAX_LEN for every guided arm
  gen timeout     ${GENERATE_TIMEOUT_SECS}s per generate -> SLOW_SEED skip+log+continue (no abort)
  target          $TARGET
  approaches      $APPROACHES_FILE
  src             s3://$BUCKET/$SRC_PREFIX/src.tgz
  corpora ->      s3://$BUCKET/$S3ROOT/<approach>/rep_NN/
  results ->      s3://$BUCKET/$RESULTS_PREFIX/  (bootstrap_ci.json/png, logs)
  IAM role        $ROLE_NAME (S3 + Stop/TerminateInstances + SSM)
  on finish       $ON_FINISH   (stop = pause & keep built volume for reuse)
EOF

if [[ "${CONFIRM:-0}" != "1" ]]; then
  echo; echo "DRY RUN. Re-run with CONFIRM=1 to create the role and launch."; exit 0
fi

# ---- the AMI (the only AWS call before this point would have been this one) ----
AMI_ID="${AMI_ID:-$(aws ssm get-parameter --region "$REGION" \
  --name /aws/service/ami-amazon-linux-latest/al2023-ami-kernel-default-x86_64 \
  --query 'Parameter.Value' --output text)}"

# ---- ensure src tarball exists ----
aws s3 ls "s3://$BUCKET/$SRC_PREFIX/src.tgz" >/dev/null 2>&1 || {
  echo "ERROR: src tarball missing. Run ./package_and_upload.sh first." >&2; exit 1; }

# ---- IAM role + instance profile (idempotent) ----
if ! aws iam get-role --role-name "$ROLE_NAME" >/dev/null 2>&1; then
  echo "Creating IAM role $ROLE_NAME…"
  aws iam create-role --role-name "$ROLE_NAME" --assume-role-policy-document '{
    "Version":"2012-10-17","Statement":[{"Effect":"Allow",
    "Principal":{"Service":"ec2.amazonaws.com"},"Action":"sts:AssumeRole"}]}' >/dev/null
  aws iam attach-role-policy --role-name "$ROLE_NAME" \
    --policy-arn arn:aws:iam::aws:policy/AmazonSSMManagedInstanceCore >/dev/null
fi
# Always (re)write the inline policy so existing roles pick up Stop/Terminate.
aws iam put-role-policy --role-name "$ROLE_NAME" --policy-name cedar-exp-inline \
  --policy-document "{
    \"Version\":\"2012-10-17\",\"Statement\":[
      {\"Effect\":\"Allow\",\"Action\":[\"s3:GetObject\",\"s3:PutObject\",\"s3:ListBucket\"],
       \"Resource\":[\"arn:aws:s3:::$BUCKET\",\"arn:aws:s3:::$BUCKET/*\"]},
      {\"Effect\":\"Allow\",\"Action\":[\"ec2:StopInstances\",\"ec2:TerminateInstances\"],\"Resource\":\"*\"}]}" >/dev/null
if ! aws iam get-instance-profile --instance-profile-name "$PROFILE_NAME" >/dev/null 2>&1; then
  aws iam create-instance-profile --instance-profile-name "$PROFILE_NAME" >/dev/null
  aws iam add-role-to-instance-profile --instance-profile-name "$PROFILE_NAME" --role-name "$ROLE_NAME" >/dev/null
  echo "Waiting for instance profile to propagate…"; sleep 15
fi

# ---- render user-data (exports + approaches.txt + body) ----
UD="$(mktemp)"; trap 'rm -f "$UD"' EXIT
{
  echo '#!/bin/bash'
  echo "export REPS=$REPS RUN_SECS=$RUN_SECS TARGET=$TARGET PHASES=$PHASES MAX_LEN=$MAX_LEN"
  echo "export SEED_BASE=$SEED_BASE SEED_STRIDE=$SEED_STRIDE BOOTSTRAP=$BOOTSTRAP HYBRID_K1=$HYBRID_K1"
  echo "export GENERATE_TIMEOUT_SECS=$GENERATE_TIMEOUT_SECS"
  echo "export BUCKET=$BUCKET SRC_PREFIX=$SRC_PREFIX S3ROOT=$S3ROOT"
  echo "export RESULTS_PREFIX=$RESULTS_PREFIX ON_FINISH=$ON_FINISH COLLECT_GUARD_SECS=$COLLECT_GUARD_SECS"
  [[ -n "$PROBE_S3ROOT" ]] && echo "export PROBE_S3ROOT=$PROBE_S3ROOT PROBE_RESULTS_PREFIX=$PROBE_RESULTS_PREFIX"
  [[ -n "${PROBE_POLL_SECS:-}" ]] && echo "export PROBE_POLL_SECS=$PROBE_POLL_SECS"
  [[ -n "${MAX_RESTARTS:-}" ]] && echo "export MAX_RESTARTS=$MAX_RESTARTS"
  # Only export COLLECT_WELLTYPED_ONLY when set — the binaries check presence, not value,
  # so exporting an empty string would wrongly enable the well-typed reject gate.
  [[ -n "${COLLECT_WELLTYPED_ONLY:-}" ]] && echo "export COLLECT_WELLTYPED_ONLY=1"
  [[ -n "${REUSE_CORPUS_S3ROOT:-}" ]] && echo "export REUSE_CORPUS_S3ROOT=$REUSE_CORPUS_S3ROOT"
  [[ -n "${REUSE_RESULTS_PREFIX:-}" ]] && echo "export REUSE_RESULTS_PREFIX=$REUSE_RESULTS_PREFIX"
  [[ -n "${COV_FEATURES:-}" ]] && echo "export COV_FEATURES=$COV_FEATURES"
  # Pass an explicitly set (possibly empty) COVERAGE_EXCLUDE_LINES through; empty disables elision.
  [[ -n "${COVERAGE_EXCLUDE_LINES+x}" ]] && echo "export COVERAGE_EXCLUDE_LINES=$COVERAGE_EXCLUDE_LINES"
  # The in-scope line filter follows the TARGET by default (experiment_scripts/masks); an explicitly set
  # (possibly empty) COVERAGE_SCOPE_FILE overrides it, empty turns scoping off. FALSIFY=0 skips falsify_masks.py.
  [[ -n "${COVERAGE_SCOPE_FILE+x}" ]] && echo "export COVERAGE_SCOPE_FILE=$COVERAGE_SCOPE_FILE"
  [[ -n "${FALSIFY+x}" ]] && echo "export FALSIFY=$FALSIFY"
  echo 'mkdir -p /opt/exp'
  echo "cat > /opt/exp/approaches.txt <<'APPROACHES_EOF'"
  grep -vE '^[[:space:]]*(#|$)' "$APPROACHES_FILE"
  echo 'APPROACHES_EOF'
  cat "$SCRIPT_DIR/user_data_body.sh"
} > "$UD"

echo "Launching $INSTANCE_TYPE…"
IID="$(aws ec2 run-instances --region "$REGION" \
  --image-id "$AMI_ID" --instance-type "$INSTANCE_TYPE" --count 1 \
  --iam-instance-profile "Name=$PROFILE_NAME" \
  ${SUBNET_ID:+--subnet-id "$SUBNET_ID"} \
  --instance-initiated-shutdown-behavior stop \
  --block-device-mappings "[{\"DeviceName\":\"/dev/xvda\",\"Ebs\":{\"VolumeSize\":$EBS_GB,\"VolumeType\":\"gp3\",\"DeleteOnTermination\":true}}]" \
  --user-data "file://$UD" \
  --tag-specifications "ResourceType=instance,Tags=[{Key=Name,Value=cedar-exp-$S3ROOT},{Key=purpose,Value=cedar-specimen-experiment}]" \
  --query 'Instances[0].InstanceId' --output text)"

echo "Launched $IID ($INSTANCE_TYPE) in $REGION."
cat <<EOF

Watch:
  aws ec2 describe-instances --region $REGION --instance-ids $IID \\
    --query 'Reservations[0].Instances[0].State.Name' --output text
  aws ssm start-session --region $REGION --target $IID      # then: tail -f /var/log/cedar-exp.log
Results will appear at:
  s3://$BUCKET/$RESULTS_PREFIX/
On finish the instance will: $ON_FINISH  (stop = paused & reusable via run_on.sh).
Reuse later:    aws ec2 start-instances --region $REGION --instance-ids $IID ; then run_on.sh
Terminate:      aws ec2 terminate-instances --region $REGION --instance-ids $IID
EOF
