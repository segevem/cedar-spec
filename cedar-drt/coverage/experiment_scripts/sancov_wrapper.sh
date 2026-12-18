#!/bin/bash
#
# RUSTC_WRAPPER for `cargo fuzz build` that keeps libFuzzer's SanitizerCoverage (sancov)
# instrumentation ONLY on the crates under test, listed in $SANCOV_CRATES (comma or space
# separated crate names, as given to rustc's --crate-name, i.e. with underscores).
#
# Why: cargo-fuzz puts the sancov flags in RUSTFLAGS, so by default EVERY crate of the fuzz
# binary is instrumented: the handwritten generator (cedar_policy_generators), the harness
# (cedar_drt, cedar_drt_inner, cedar_lean_ffi) and all dependencies. libFuzzer then gets "new
# coverage" feedback from the generator and the harness, not only from the code under test,
# while the derived (Lean) generator gets none. With this wrapper both generators are guided by
# the same code: the validator (cedar_policy_core, cedar_policy) or the symbolic compiler
# (cedar_policy_symcc).
#
# For every other crate the wrapper drops the sancov flags and keeps everything else
# (--cfg fuzzing, opt level, debug-assertions, overflow-checks, ...):
#   -Cpasses=sancov-module                 (also the split form: -C passes=sancov-module)
#   -Cllvm-args=-sanitizer-coverage-*      (also: -C llvm-args=-sanitizer-coverage-*)
#   -Zsanitizer-coverage*                  (older spelling, if present)
# libFuzzer itself (libfuzzer-sys, C++) is not affected: it is compiled by cc, not rustc, and
# it finds the counters/pc tables of the instrumented crates through the __sancov_* sections.
#
# Usage (see user_data_body.sh):
#   RUSTC_WRAPPER=/abs/path/sancov_wrapper.sh SANCOV_CRATES=cedar_policy_core,cedar_policy \
#     cargo +nightly fuzz build -O -s none --features specimen-gen <target>
# Empty/unset SANCOV_CRATES = strip sancov from every crate (libFuzzer would then have no
# coverage at all; do not do that). SANCOV_WRAPPER_LOG=<file> appends one line per rustc call
# (crate name, kept/stripped) for checking.
rustc="$1"; shift
crate=""
prev=""
for a in "$@"; do
  [[ "$prev" == "--crate-name" ]] && crate="$a"
  prev="$a"
done
keep=0
for want in ${SANCOV_CRATES//,/ }; do
  [[ "$crate" == "$want" ]] && keep=1
done
if [[ "$keep" == "1" ]]; then
  [[ -n "${SANCOV_WRAPPER_LOG:-}" ]] && echo "keep  $crate" >> "$SANCOV_WRAPPER_LOG"
  exec "$rustc" "$@"
fi
args=()
stripped=0
while [[ $# -gt 0 ]]; do
  a="$1"; shift
  case "$a" in
    -Cpasses=sancov-module|-Cllvm-args=-sanitizer-coverage*|-Zsanitizer-coverage*)
      stripped=$((stripped+1)); continue ;;
    -C|-Z)
      nxt="${1:-}"
      case "$nxt" in
        passes=sancov-module|llvm-args=-sanitizer-coverage*|sanitizer-coverage*)
          shift; stripped=$((stripped+1)); continue ;;
      esac ;;
  esac
  args+=("$a")
done
[[ -n "${SANCOV_WRAPPER_LOG:-}" ]] && echo "strip $crate ($stripped flags)" >> "$SANCOV_WRAPPER_LOG"
exec "$rustc" "${args[@]}"
