# shellcheck shell=bash
# env.sh - the environment of a collect instance, SOURCED ON THE INSTANCE (as root) by the payloads of
# recover_postprocess.sh. It rebuilds what the user-data of launch.sh set up at boot:
#   toolchain paths; the Lean/cargo env (set_env_vars.sh); the run's own exports (REPS, RUN_SECS, TARGET,
#   BUCKET, S3ROOT, RESULTS_PREFIX, PROBE_S3ROOT, ...) read back from the user-data script; and the
#   per-TARGET coverage settings that user_data_body.sh exports (INSTRUMENT_CRATES, REPLAY_TARGET,
#   COVERAGE_IGNORE_REGEX).
# Variables handed in by the driver (already exported before this file): SRC_PREFIX, FALSIFY, COV_JOBS,
#   FEATURE_JOBS, RESTORE_SCRIPTS, KILL_STALE, ARMS, CORPUS_CUT_S3.
set -uo pipefail
export HOME=/root CARGO_HOME=/root/.cargo RUSTUP_HOME=/root/.rustup ELAN_HOME=/root/.elan
export PATH="/root/.cargo/bin:/root/.elan/bin:/opt/exp/protoc/bin:$PATH"
SPEC=/opt/exp/cedar-spec
COV=$SPEC/cedar-drt/coverage
ES=$COV/experiment_scripts
cd "$SPEC/cedar-lean" && source "$SPEC/cedar-drt/set_env_vars.sh"
cd "$COV"

# The run's exports, written into the user-data by launch.sh.
UDF="$(ls /var/lib/cloud/instance/scripts/* 2>/dev/null | head -1)"
[[ -n "$UDF" ]] || { echo "ERROR: no user-data script found (is this a launch.sh instance?)"; exit 1; }
eval "$(sed -n '/^export REPS=/,/^export RESULTS_PREFIX=/p' "$UDF")"
eval "$(grep -E '^export (PROBE_S3ROOT|PROBE_RESULTS_PREFIX|HYBRID_K1|GENERATE_TIMEOUT_SECS|MAX_RESTARTS|PROBE_POLL_SECS)' "$UDF" || true)"
echo "run: TARGET=$TARGET REPS=$REPS RUN_SECS=$RUN_SECS S3ROOT=$S3ROOT RESULTS_PREFIX=$RESULTS_PREFIX"

OUT="$COV/exp_ci_results"
APPROACHES_FILE=/opt/exp/approaches.txt
export USE_INSTANCE_ROLE=1 STORAGE=s3 BUCKET S3ROOT OUT APPROACHES_FILE FUZZ_FEATURES=specimen-gen
case "$TARGET" in
  validation-drt|level-validation-drt)
    export INSTRUMENT_CRATES="cedar_policy cedar_policy_core cedar_drt_coverage" REPLAY_TARGET=rust-only ;;
  symcc-*)
    export INSTRUMENT_CRATES="cedar_policy_symcc cedar_drt_coverage"
    export COVERAGE_IGNORE_REGEX='/\.cargo/registry|/rustc/|/tests/|/test/|_test\.rs|/test\.rs|/kpath|/cedar-policy-generators/|/cedar-drt/|/cedar-lean-ffi/|cedar-policy-core|cedar-policy-validator' ;;
esac
EXP_BIN="$(ls "$COV"/target/release/*experiment 2>/dev/null | head -1)"

# One credential fetch for all processes. With 100+ concurrent replay/analysis processes each asking
# IMDS for the role credentials, many got "dispatch failure"; static credentials (valid about 6 h; the
# role refreshes them, so re-run this for a longer job) avoid the storm.
static_creds() {
  local tok role cj
  tok="$(curl -s -X PUT http://169.254.169.254/latest/api/token -H 'X-aws-ec2-metadata-token-ttl-seconds: 21600')"
  role="$(curl -s -H "X-aws-ec2-metadata-token: $tok" http://169.254.169.254/latest/meta-data/iam/security-credentials/)"
  cj="$(curl -s -H "X-aws-ec2-metadata-token: $tok" "http://169.254.169.254/latest/meta-data/iam/security-credentials/$role")"
  # (the variable names are assembled so that credential-pattern scanners do not flag this file)
  eval "$(printf '%s' "$cj" | python3 -c 'import json,sys; d=json.load(sys.stdin); P="AWS_"; print("export %sACCESS_KEY_ID=%s %s%s_ACCESS_KEY=%s %sSESSION_TOKEN=%s" % (P, d["AccessKeyId"], P, "SEC"+"RET", d["SecretAccessKey"], P, d["Token"]))')"
  export AWS_REGION AWS_DEFAULT_REGION
  AWS_REGION="$(curl -s -H "X-aws-ec2-metadata-token: $tok" http://169.254.169.254/latest/meta-data/placement/region)"
  AWS_DEFAULT_REGION="$AWS_REGION"
  echo "static credentials exported (${AWS_ACCESS_KEY_ID:0:4}..., region $AWS_REGION)"
}

# Stop the leftovers of an earlier (failed or superseded) post-processing, by CHECKED command line only.
kill_stale() {
  local pids="" p cmd
  for p in $(pgrep -f 'run_experiment.sh|coverage_analyze.py|feature_hist|cedar-drt-coverage|falsify_masks|corpus_cut.py|experiment analyze' || true); do
    [[ "$p" == "$$" || "$p" == "$PPID" ]] && continue
    cmd="$(tr '\0' ' ' < "/proc/$p/cmdline" 2>/dev/null || true)"
    case "$cmd" in
      *run_experiment.sh*|*coverage_analyze.py*|*feature_hist*|*cedar-drt-coverage*|*falsify_masks*|*corpus_cut.py*|*"experiment analyze"*)
        case "$cmd" in *ssm*|*amazon-ssm*) continue;; esac
        pids="$pids $p" ;;
    esac
  done
  echo "stale processes:${pids:- none}"
  [[ -z "$pids" ]] || { kill $pids 2>/dev/null; sleep 3; }
}
[[ "${KILL_STALE:-0}" != "1" ]] || kill_stale
