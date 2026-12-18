#!/usr/bin/env bash
# smoke.sh - a LOCAL end-to-end smoke of the experiment (same phases as EC2, local storage): build, probe,
# collect + cut + coverage replay + features + plots. Use it before every EC2 launch: it catches missing files
# in the package, broken targets, and wrong approaches files in about 25-40 minutes on a 16-core machine.
# Two reps, a 180 s probe, HYBRID_K1=2000, everything under $SMOKE_DIR.
#
# Usage: smoke.sh <val|symcc> build     build the binaries (once; long: the Lean library must already be built)
#        smoke.sh <val|symcc> run       probe, then collect(+coverage+features+plots) on local storage
#        smoke.sh <val|symcc> check     look at the result: run health, valid/violations per arm, invalid reps
# Inputs (environment):
#   SMOKE_DIR     required  working/output directory (outside the repo)
#   LEAN_TOOLCHAIN_BIN  optional  directory of the `lean` binary (default: whatever `lean` is on PATH); the repo's
#                 cedar-drt/set_env_vars.sh is sourced for LD_LIBRARY_PATH
#   APPROACHES_FILE optional  default: the six-arm file of the target (EC2 uses the same)
#   REPS (2), RUN_SECS (180), HYBRID_K1 (2000), COV_JOBS (8), FEATURE_JOBS (4), FEATURE_THREADS (2), CARGO_BUILD_JOBS (8)
#   FUZZ_CARGO_TARGET_DIR  optional  the cargo target dir of the guided fuzz binaries (default under SMOKE_DIR)
#   CONFIRM=1     required to build or run (they take CPU for minutes to hours); without it only the plan is printed
# Output: $SMOKE_DIR/<target>/out/ with the same layout as an EC2 results tree (probe.log, collect.log next to it).
# After `run`, you can point every results/ script at $SMOKE_DIR/<target>/out (e.g. results/plots.sh, summarize.py).
# Do not run it on a machine that has timing-sensitive jobs: it uses COV_JOBS + FEATURE_JOBS*THREADS cores.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/../lib/common.sh"
help_if_asked "${1:-}"
[[ $# -eq 2 ]] || { help_if_asked --help; exit 2; }
TARGET="$(resolve_target "$1")"; SHORT="$(target_short "$TARGET")"; MODE="$2"
need SMOKE_DIR
mkdir -p "$SMOKE_DIR/$SHORT"; B="$SMOKE_DIR/$SHORT"
APPROACHES_FILE="${APPROACHES_FILE:-$(default_approaches "$TARGET")}"
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-8}"
export FUZZ_CARGO_TARGET_DIR="${FUZZ_CARGO_TARGET_DIR:-$SMOKE_DIR/fuzz-target-$SHORT}"
export REPS="${REPS:-2}" RUN_SECS="${RUN_SECS:-180}" HYBRID_K1="${HYBRID_K1:-2000}" STORAGE=local USE_INSTANCE_ROLE=1
export FUZZ_FEATURES=specimen-gen FUZZ_TOOLCHAIN="${FUZZ_TOOLCHAIN:-+nightly}"
export COV_JOBS="${COV_JOBS:-8}" FEATURE_JOBS="${FEATURE_JOBS:-4}" FEATURE_THREADS="${FEATURE_THREADS:-2}"
export TARGET APPROACHES_FILE OUT="$B/out"
# The coverage settings of each target (as aws/user_data_body.sh).
case "$TARGET" in
  validation-drt)
    export INSTRUMENT_CRATES="cedar_policy cedar_policy_core cedar_drt_coverage" REPLAY_TARGET=rust-only
    COV_TARGET_DIR=target_cov_val; COV_FEATURES_REPLAY="profraw,s3"; EXP_FEATURES="specimen-gen,s3" ;;
  symcc-term-never-errors)
    export INSTRUMENT_CRATES="cedar_policy_symcc cedar_drt_coverage"
    export COVERAGE_IGNORE_REGEX='/\.cargo/registry|/rustc/|/tests/|/test/|_test\.rs|/test\.rs|/kpath|/cedar-policy-generators/|/cedar-drt/|/cedar-lean-ffi/|cedar-policy-core|cedar-policy-validator'
    COV_TARGET_DIR=target_cov; COV_FEATURES_REPLAY="profraw,s3,specimen-gen,symcc"; EXP_FEATURES="specimen-gen,s3,symcc" ;;
  *) die "smoke.sh supports val and symcc" ;;
esac
export BIN_DRT_COV="$COVERAGE_DIR/$COV_TARGET_DIR/release/cedar-drt-coverage"

env_lean() { # shellcheck disable=SC1091
  [[ -z "${LEAN_TOOLCHAIN_BIN:-}" ]] || export PATH="$LEAN_TOOLCHAIN_BIN:$PATH"
  source "$REPO_ROOT/cedar-drt/set_env_vars.sh" > /dev/null
  unset RUSTC_WRAPPER; unset CARGO_TARGET_DIR
}
plan() { echo "smoke $MODE $SHORT: dir=$B approaches=$APPROACHES_FILE reps=$REPS probe=${RUN_SECS}s fuzz-target-dir=$FUZZ_CARGO_TARGET_DIR"; }

case "$MODE" in
  build)
    plan
    echo "would run: (1) cargo build --release --features $EXP_FEATURES  [probe/collect binary]"
    echo "           (2) instrumented replay build -> $COV_TARGET_DIR (INSTRUMENT_CRATES=$INSTRUMENT_CRATES)"
    echo "           (3) restricted-sancov cargo-fuzz build of every fuzz target of the approaches file"
    is_confirmed || { plan_notice; exit 0; }
    env_lean
    ( cd "$COVERAGE_DIR" && cargo build --release --features "$EXP_FEATURES" > "$B/build_exp.log" 2>&1 ) || die "build 1 failed: $B/build_exp.log"
    ( cd "$COVERAGE_DIR" && RUSTC_WRAPPER="$EXP_SCRIPTS/instrument_cedar_only.sh" cargo build --release --bin cedar-drt-coverage \
        --features "$COV_FEATURES_REPLAY" --target-dir "$COV_TARGET_DIR" > "$B/build_cov.log" 2>&1 ) || die "build 2 failed: $B/build_cov.log"
    export FUZZ_DIR="$REPO_ROOT/cedar-drt/fuzz"
    source "$EXP_SCRIPTS/sancov_env.sh"
    for ft in $(awk 'NF>=5 && $1!~/^#/{print $5}' "$APPROACHES_FILE" | sort -u); do
      echo "fuzz build $ft"; fuzz_build "$ft" specimen-gen > "$B/build_fuzz_$ft.log" 2>&1 || die "fuzz build $ft failed: $B/build_fuzz_$ft.log"
    done
    echo "build done" ;;
  run)
    plan
    is_confirmed || { echo "would run: PHASES=probe, then PHASES=collect (KEEP_OUT=1, PROBE_LOCAL_ROOT=\$OUT) of run_experiment.sh"; plan_notice; exit 0; }
    env_lean
    cd "$B"; t0=$(date +%s)
    echo "##### PROBE start $(date +%T)"
    PHASES=probe "$EXP_SCRIPTS/run_experiment.sh" > "$B/probe.log" 2>&1; echo "probe exit $? wall $(( $(date +%s) - t0 ))s"
    t1=$(date +%s); echo "##### COLLECT+COVERAGE start $(date +%T)"
    KEEP_OUT=1 PHASES=collect PROBE_LOCAL_ROOT="$OUT" "$EXP_SCRIPTS/run_experiment.sh" > "$B/collect.log" 2>&1; echo "collect exit $? wall $(( $(date +%s) - t1 ))s"
    echo "##### DONE total $(( $(date +%s) - t0 ))s; check with: smoke.sh $SHORT check" ;;
  check)
    [[ -d "$OUT" ]] || die "no $OUT: run first"
    python3 "$EXP_SCRIPTS/run_health.py" --root "$OUT" --reps "$REPS" | tail -n 30
    [[ ! -s "$OUT/invalid_reps.json" ]] || { echo "invalid_reps.json:"; head -c 600 "$OUT/invalid_reps.json"; echo; }
    python3 "$RB_SCRIPTS_DIR/results/summarize.py" --root "$SHORT=$OUT:$SHORT smoke" --out "$B/SUMMARY.md" --no-gettag && cat "$B/SUMMARY.md" ;;
  *) die "mode must be build, run or check" ;;
esac
