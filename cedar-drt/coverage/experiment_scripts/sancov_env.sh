# Sourced by run_experiment.sh and aws/user_data_body.sh: how the guided cargo-fuzz targets are built.
#
# libFuzzer's feedback must come from the code under test only. By default (SANCOV_RESTRICT=1) the
# fuzz targets are built through sancov_wrapper.sh, which keeps the sancov instrumentation only on
# SANCOV_CRATES (default by TARGET: symcc-* -> cedar_policy_symcc; otherwise the validator,
# cedar_policy_core,cedar_policy). SANCOV_RESTRICT=0 is the plain `cargo fuzz build` (every crate
# instrumented: generators, harness, dependencies).
#
# cargo does not see SANCOV_CRATES, so a restricted and a plain build must not share a target dir:
# FUZZ_CARGO_TARGET_DIR (default ${CARGO_TARGET_DIR:-$FUZZ_DIR/target}, plus -sancov-<crates>
# when restricted) is the one used by fuzz_build, and FUZZ_BIN_DIR defaults to its release dir.
#
# Needs FUZZ_DIR (cedar-drt/fuzz) and TARGET. Exports SANCOV_RESTRICT SANCOV_CRATES
# FUZZ_CARGO_TARGET_DIR. Defines fuzz_build and sancov_check.
SANCOV_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SANCOV_RESTRICT="${SANCOV_RESTRICT:-1}"
if [[ -z "${SANCOV_CRATES:-}" ]]; then
  case "${TARGET:-}" in
    symcc-*) SANCOV_CRATES=cedar_policy_symcc ;;
    *)       SANCOV_CRATES=cedar_policy_core,cedar_policy ;;
  esac
fi
if [[ -z "${FUZZ_CARGO_TARGET_DIR:-}" ]]; then
  FUZZ_CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$FUZZ_DIR/target}"
  [[ "$SANCOV_RESTRICT" == "1" ]] && FUZZ_CARGO_TARGET_DIR="$FUZZ_CARGO_TARGET_DIR-sancov-${SANCOV_CRATES//,/-}"
fi
export SANCOV_RESTRICT SANCOV_CRATES FUZZ_CARGO_TARGET_DIR

# fuzz_build <fuzz target> [features]: cargo-fuzz build (toolchain FUZZ_TOOLCHAIN, default +nightly).
fuzz_build() {
  local ft="$1" feats="${2:-}"
  local wrap=()
  [[ "$SANCOV_RESTRICT" == "1" ]] && wrap=(env RUSTC_WRAPPER="$SANCOV_DIR/sancov_wrapper.sh" SANCOV_CRATES="$SANCOV_CRATES")
  ( cd "$FUZZ_DIR" && "${wrap[@]}" cargo ${FUZZ_TOOLCHAIN-+nightly} fuzz build -O -s none \
      ${feats:+--features "$feats"} --target-dir "$FUZZ_CARGO_TARGET_DIR" "$ft" )
}

# sancov_check <binary> <out.json>: the binary's sancov counters per crate (check_sancov.py).
# Restricted: fails (exit 1) if any counter is outside SANCOV_CRATES.
sancov_check() {
  local allow=()
  [[ "$SANCOV_RESTRICT" == "1" ]] && allow=(--allow "$SANCOV_CRATES")
  python3 "$SANCOV_DIR/check_sancov.py" "$1" --top 10 "${allow[@]}" --json "$2"
}
