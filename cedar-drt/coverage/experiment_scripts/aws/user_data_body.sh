#!/bin/bash
#
# EC2 user-data BODY (Amazon Linux 2023). launch.sh prepends an exports block
# (REPS, RUN_SECS, TARGET, PHASES, BUCKET, S3ROOT, SRC_PREFIX, RESULTS_PREFIX, SEED_BASE, SEED_STRIDE,
# BOOTSTRAP, MAX_LEN, HYBRID_K1, ON_FINISH, COLLECT_GUARD_SECS, and for PHASES=collect PROBE_S3ROOT and
# PROBE_RESULTS_PREFIX; writes APPROACHES to $WORK/approaches.txt) before this body. They are exported,
# so run_experiment.sh sees them: a probe publishes its completion records to $RESULTS_PREFIX as it
# finishes, a collect polls $PROBE_RESULTS_PREFIX for them.
# Runs as root at first boot.
#
# Flow: install toolchains -> fetch src tarball from S3 -> unpack the prebuilt Lean archive (or build
# it) -> build the experiment binaries and the cargo-fuzz targets (`--features specimen-gen`) -> run
# the PHASES asked for (streams corpora to S3) -> upload results and logs to S3 -> stop or terminate.
#
# PHASES says what this instance does: `probe` (the no-logging runs), `collect` (the logging runs, the
# corpus, the replay for coverage, the plots), or `all`. The probe and the collect of a run can be on
# two instances, each with its own S3ROOT (launch.sh), running at the same time: the collect stops at
# the probe's attempt counts, which it reads from the probe instance's results; merge_results.sh joins
# their results.
set -uo pipefail
exec > >(tee -a /var/log/cedar-exp.log) 2>&1
echo "===== cedar-exp bootstrap $(date -u +%FT%TZ) ====="

WORK=/opt/exp
mkdir -p "$WORK"; cd "$WORK"
export HOME=/root
export CARGO_HOME=/root/.cargo RUSTUP_HOME=/root/.rustup ELAN_HOME=/root/.elan
export PATH="$CARGO_HOME/bin:$ELAN_HOME/bin:$WORK/protoc/bin:$PATH"

REGION="$(curl -s -H "X-aws-ec2-metadata-token: $(curl -s -X PUT http://169.254.169.254/latest/api/token -H 'X-aws-ec2-metadata-token-ttl-seconds: 300')" http://169.254.169.254/latest/meta-data/placement/region)"
IID="$(curl -s -H "X-aws-ec2-metadata-token: $(curl -s -X PUT http://169.254.169.254/latest/api/token -H 'X-aws-ec2-metadata-token-ttl-seconds: 300')" http://169.254.169.254/latest/meta-data/instance-id)"

# GUIDED run iff any approach has a 5th column (a cargo-fuzz target name). Guided runs
# need nightly + cargo-fuzz (to build/run the sancov targets) and the instrumented
# cedar-drt-coverage REPLAY binary (coverage comes from replaying the streamed corpus,
# not fused into collect). approaches.txt was written by launch.sh's prepended block.
GUIDED_RUN=0; FUSED_RUN=0
if [[ -f "$WORK/approaches.txt" ]]; then
  awk 'NF>=5 && $1!~/^#/{f=1} END{exit !f}' "$WORK/approaches.txt" && GUIDED_RUN=1
  awk 'NF>=1 && NF<5 && $1!~/^#/{f=1} END{exit !f}' "$WORK/approaches.txt" && FUSED_RUN=1
fi
echo "GUIDED_RUN=$GUIDED_RUN FUSED_RUN=$FUSED_RUN"

on_finish() {
  echo "===== done $(date -u +%FT%TZ); uploading logs ====="
  aws s3 cp /var/log/cedar-exp.log "s3://$BUCKET/$RESULTS_PREFIX/bootstrap.log" || true
  case "${ON_FINISH:-stop}" in
    terminate) aws ec2 terminate-instances --region "$REGION" --instance-ids "$IID" || shutdown -h now ;;
    keep)      echo "ON_FINISH=keep: leaving instance running" ;;
    stop|*)    echo "ON_FINISH=stop: pausing instance (built state preserved for reuse)"
               aws ec2 stop-instances --region "$REGION" --instance-ids "$IID" || shutdown -h now ;;
  esac
}
trap on_finish EXIT

# All toolchain installs below are IDEMPOTENT — each is skipped if already present, so the
# SAME user-data works on a bare Amazon Linux 2023 AMI (installs everything) AND on a GOLDEN
# AMI that baked the toolchains (skips it all, saving ~10-13 min). Build a golden AMI with
# aws/make_base_ami.sh; point launch.sh at it via AMI_ID.
echo "--- system packages ---"
if command -v git >/dev/null && command -v clang >/dev/null && command -v unzip >/dev/null && command -v python3 >/dev/null; then
  echo "  present; skipping dnf"
else
  dnf -y install git clang gcc gcc-c++ make wget tar xz unzip python3 python3-pip
fi

echo "--- python deps for CI + plots ---"
if python3 -c "import numpy, scipy, matplotlib, squarify" 2>/dev/null; then
  echo "  present; skipping pip"
else
  python3 -m pip install --quiet numpy scipy matplotlib squarify
fi

echo "--- rust ---"
if command -v cargo >/dev/null; then
  echo "  present; skipping rustup install"
else
  curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y --default-toolchain stable
fi
rustup component add rust-src >/dev/null 2>&1 || true
# llvm-cov / llvm-profdata for the line-coverage analysis.
rustup component add llvm-tools-preview >/dev/null 2>&1 || true
# rustfilt (rustc-demangle) — plot_coverage_compare.py demangles the raw v0 symbols in
# coverage_compare.json at plot time; without it the by-function labels stay mangled.
command -v rustfilt >/dev/null || cargo install rustfilt >/dev/null 2>&1 || echo "WARN: cargo install rustfilt failed (coverage_compare labels will be mangled)"

# Guided runs build/run cargo-fuzz sancov targets, which require the nightly toolchain
# (for -Cpasses=sancov-module) and the cargo-fuzz subcommand.
if [[ "$GUIDED_RUN" == "1" ]]; then
  echo "--- nightly + cargo-fuzz (guided) ---"
  rustup toolchain list 2>/dev/null | grep -q nightly || rustup toolchain install nightly --profile minimal >/dev/null 2>&1 || true
  rustup component add rust-src --toolchain nightly >/dev/null 2>&1 || true
  rustup component add llvm-tools-preview --toolchain nightly >/dev/null 2>&1 || true
  if command -v cargo-fuzz >/dev/null; then
    echo "  cargo-fuzz present; skipping cargo install"
  else
    cargo install cargo-fuzz >/dev/null 2>&1 || echo "WARN: cargo install cargo-fuzz failed"
  fi
fi

echo "--- lean (elan) ---"
if command -v elan >/dev/null || command -v lean >/dev/null; then
  echo "  present; skipping elan install"
else
  wget -q https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -O /tmp/elan-init.sh
  sh /tmp/elan-init.sh -y --default-toolchain none
fi

echo "--- protoc ---"
if command -v protoc >/dev/null || [[ -x "$WORK/protoc/bin/protoc" ]]; then
  echo "  present; skipping protoc download"
else
  wget -q https://github.com/protocolbuffers/protobuf/releases/download/v29.0/protoc-29.0-linux-x86_64.zip -O /tmp/protoc.zip
  mkdir -p "$WORK/protoc"; unzip -oq /tmp/protoc.zip -d "$WORK/protoc"
fi

echo "--- fetch source tarball ---"
aws s3 cp "s3://$BUCKET/$SRC_PREFIX/src.tgz" "$WORK/src.tgz"
tar xzf "$WORK/src.tgz" -C "$WORK"
ls -la "$WORK"

CEDAR_SPEC="$WORK/cedar-spec"
echo "--- the Lean archive for the derived generators (libCedarFFIGen_all.a) ---"
cd "$CEDAR_SPEC/cedar-lean"
elan toolchain install "$(cat lean-toolchain)" || true
# Prebuilt Lean archive (uploaded by package_and_upload.sh with LEAN_CACHE=1): unpacking it into
# cedar-lean/.lake/build/lib/ replaces the ~15-minute lake build. The cache is rooted at $WORK, so it
# lands at cedar-spec/cedar-lean/.lake/build/lib/libCedarFFIGen_all.a.
aws s3 cp "s3://$BUCKET/$SRC_PREFIX/lean_cache.tgz" "$WORK/lean_cache.tgz" \
  && tar xzf "$WORK/lean_cache.tgz" -C "$WORK" && rm -f "$WORK/lean_cache.tgz"
if [[ -f "$CEDAR_SPEC/cedar-lean/.lake/build/lib/libCedarFFIGen_all.a" ]]; then
  echo "  prebuilt libCedarFFIGen_all.a present; skipping the lake build"
else
  # Needs lake to fetch the dependencies, including Specimen's git pin in cedar-lean/lakefile.lean
  # (package_and_upload.sh SPECIMEN_GIT_URL; a local file:// pin does not exist on this machine).
  echo "--- no prebuilt Lean archive; building (slow) ---"
  bash "$CEDAR_SPEC/cedar-lean-ffi/build_lean_lib_gen.sh"
fi
echo "--- lean env vars ---"
source "$CEDAR_SPEC/cedar-drt/set_env_vars.sh"

# The experiment binaries link the derived generators (`specimen-gen`; that also makes every Lean call
# of theirs go through libCedarFFIGen_all.a). A symcc-* target needs the `symcc` feature in BOTH
# binaries (cedar-experiment runs the SymccTermDrt oracle in the probe and the collect, and
# cedar-drt-coverage runs it on replay).
PHASE1_FEATURES="specimen-gen,s3"
DRTCOV_FEATURES="profraw,s3,specimen-gen"
if [[ "${TARGET:-}" == symcc-* ]]; then
  PHASE1_FEATURES="$PHASE1_FEATURES,symcc"
  DRTCOV_FEATURES="$DRTCOV_FEATURES,symcc"
  # Measure the symbolic COMPILER, not the validator: instrument ONLY cedar_policy_symcc (+ the
  # cedar_drt_coverage bin, for the __llvm_profile_* runtime link), so that the validator crates
  # produce NO coverage at all. The analyze filter KEEPS cedar-policy-symcc and drops the validator
  # crates (cedar-policy-core, cedar-policy-validator) and the harness, belt and braces. Exported so
  # that both the instrumented build below and run_experiment.sh inherit them.
  export INSTRUMENT_CRATES="cedar_policy_symcc cedar_drt_coverage"
  export COVERAGE_IGNORE_REGEX='/\.cargo/registry|/rustc/|/tests/|/test/|_test\.rs|/test\.rs|/kpath|/cedar-policy-generators/|/cedar-drt/|/cedar-lean-ffi/|cedar-policy-core|cedar-policy-validator'
fi

case "${TARGET:-}" in
  validation-drt|level-validation-drt)
    # Validation: the probe and the collect run the Rust-vs-Lean comparison (Lean linked through
    # specimen-gen), but the coverage replay is the Rust validator only (run_experiment.sh sets
    # REPLAY_TARGET=rust-only): the validator is the code measured, and the Lean half hangs the proto
    # replay. So the replay binary is built WITHOUT Lean (no specimen-gen), and INSTRUMENT_CRATES is
    # the validator's crates: at this Cedar version the validator is the `validator` module of
    # cedar-policy-core (cedar_policy re-exports it), so cedar_policy and cedar_policy_core cover it.
    # (cedar_drt_coverage is there only so that the LLVM profiling runtime links.)
    DRTCOV_FEATURES="profraw,s3"
    export INSTRUMENT_CRATES="cedar_policy cedar_policy_core cedar_drt_coverage"
    export REPLAY_TARGET=rust-only
    ;;
esac

echo "--- build the probe and collect binary cedar-experiment: uninstrumented ($PHASE1_FEATURES) ---"
cd "$CEDAR_SPEC/cedar-drt/coverage"
cargo build --release --features "$PHASE1_FEATURES"

if [[ "$GUIDED_RUN" == "1" ]]; then
  # Guided: build the cargo-fuzz targets that the approaches name (every distinct 5th column), with
  # `--features specimen-gen` (the targets on the derived generators need it; the others do not mind),
  # so that no timed run pays the compile. They link the Lean FFI (env vars sourced above).
  # sancov (libFuzzer's feedback) only on the code under test: SANCOV_RESTRICT=1 (default) builds
  # through sancov_wrapper.sh with SANCOV_CRATES by TARGET (sancov_env.sh; exported, so that
  # run_experiment.sh finds the same target dir, checks the counters and records them).
  FUZZ_DIR="$CEDAR_SPEC/cedar-drt/fuzz" FUZZ_TOOLCHAIN=+nightly
  source "$CEDAR_SPEC/cedar-drt/coverage/experiment_scripts/sancov_env.sh"
  echo "--- build the guided cargo-fuzz targets (--features specimen-gen; SANCOV_RESTRICT=$SANCOV_RESTRICT SANCOV_CRATES=$SANCOV_CRATES) ---"
  for ft in $(awk 'NF>=5 && $1!~/^#/{print $5}' "$WORK/approaches.txt" | sort -u); do
    echo "    cargo fuzz build -O -s none --features specimen-gen --target-dir $FUZZ_CARGO_TARGET_DIR $ft"
    fuzz_build "$ft" specimen-gen || echo "WARN: cargo fuzz build failed for $ft"
  done
fi
case ",${PHASES:-all}," in *,all,*|*,collect,*|*,coverage,*|*,collect+coverage,*) NEED_REPLAY=1;; *) NEED_REPLAY=0;; esac
if [[ "${SOURCE_COV:-1}" == "1" && "$NEED_REPLAY" == "1" ]]; then
  # The coverage replay binary, the same for every arm: `cedar-drt-coverage` with instrument-coverage
  # on the code under test only (RUSTC_WRAPPER; INSTRUMENT_CRATES above), driving the same oracle
  # as the run (--target) with reset-once cumulative counters. It is the only instrumented binary:
  # the probe and the collect are uninstrumented. Only the `collect` phase replays.
  echo "--- build the coverage replay binary cedar-drt-coverage (target_cov) ---"
  RUSTC_WRAPPER="$CEDAR_SPEC/cedar-drt/coverage/experiment_scripts/instrument_cedar_only.sh" \
    cargo build --release --bin cedar-drt-coverage \
    --features "$DRTCOV_FEATURES" --target-dir target_cov \
    || echo "WARN: instrumented replay build failed; coverage will be skipped"
fi

echo "===== running experiment, PHASES=${PHASES:-all} ($(date -u +%FT%TZ)) ====="
# The box authenticates via its instance role; there is no named AWS profile here,
# so tell run_experiment.sh to use the default credential chain (not the named profile).
export USE_INSTANCE_ROLE=1
export STORAGE=s3 BUCKET S3ROOT
export OUT="$CEDAR_SPEC/cedar-drt/coverage/exp_ci_results"
export APPROACHES_FILE="$WORK/approaches.txt"
# The guided runs execute the fuzz binaries that were built above, with the features they were built with.
export FUZZ_FEATURES=specimen-gen
# One job per physical core (at most nproc/2) is the default in run_experiment.sh; MAX_PARALLEL can only lower it.
bash "$CEDAR_SPEC/cedar-drt/coverage/experiment_scripts/run_experiment.sh" || echo "run_experiment.sh returned $?"

# Everything goes to S3, the timelines (throughput/*.json, collect/_fuzz_stats_*.json) included: the
# plots need them, and they are small. The corpora were streamed during the collect. The final merged
# coverage data of every rep (rep_NN_final.profdata) IS a result and is uploaded; raw profiles and
# build logs are not results.
echo "--- upload results to S3 ---"
aws s3 cp --recursive "$OUT" "s3://$BUCKET/$RESULTS_PREFIX/" \
  --exclude "*.profraw" || true
echo "===== experiment complete ====="
