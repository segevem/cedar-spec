#!/usr/bin/env bash
# run_iir_check.sh - decode the derived generator's output and count extension-function calls, in particular
# the arities of isInRange (variadic: an address plus one or more ranges; multi-range calls are rare, see
# README "known issues"). Calls in dead branches are excluded ("shaped=false" = not live).
#
# Usage: run_iir_check.sh <outdir> [attempts_small=5000 attempts_large=2000]
#   runs `iir_check <seed|bytes> <size> <attempts> <start_seed> <timeout>` in parallel for generation size 8 and 12, in
#   the two input modes (seed = the unguided generator from a seed; bytes = the guided generator from 64 KB random
#   bytes), then aggregates with agg.py. Needs the Lean library (source cedar-drt/set_env_vars.sh first).
# Output: <outdir>/<mode>-<size>-<i>.txt and the aggregate on stdout (ip / isIpv4 / isInRange policies, live and dead
#   arities per mode and size). Each process uses one core; 16 + 12 processes by default.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/../../lib/common.sh"
help_if_asked "${1:-}"
[[ $# -ge 1 ]] || { help_if_asked --help; exit 2; }
OUT="$1"; A8="${2:-5000}"; A12="${3:-2000}"; mkdir -p "$OUT"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HERE/target}"
ensure_lean_env
(cd "$HERE" && cargo build --release > "$HERE/build.log" 2>&1) || { tail -20 "$HERE/build.log"; die "build failed (is the Lean library built and set_env_vars.sh sourced?)"; }
B="$CARGO_TARGET_DIR/release/iir_check"
for mode in seed bytes; do
  for i in 0 1 2 3 4 5; do "$B" "$mode" 8 "$A8" $((1000000 + i * A8)) 10 > "$OUT/$mode-8-$i.txt" 2> "$OUT/$mode-8-$i.err" & done
  for i in 0 1 2 3 4 5 6 7 8 9; do "$B" "$mode" 12 "$A12" $((2000000 + i * A12)) 10 > "$OUT/$mode-12-$i.txt" 2> "$OUT/$mode-12-$i.err" & done
done
wait
python3 -I "$HERE/agg.py" "$OUT"
