#!/usr/bin/env bash
# triage_symcc.sh - triage SymCC never-errors violations (Lean vs Rust symbolic compilation disagree).
# For every saved violation input (viol_*.schema.bin + viol_*.policies.bin) it runs the `triage` tool
# (analysis/symcc_triage): for each request environment and policy it compiles with BOTH the Rust SymCC
# and the Lean one and prints the two sets of never-errors assertion terms. EQUAL = the compilers agree on that
# (policy, env) (the violation came from the harness, the SMT solving step, or a depth/limit artefact);
# DIFFER = real structural disagreement: the term lists are printed side by side, and with OUT_PREFIX the two
# SMT-LIB problems are written as <prefix>.e<env>.p<policy>.{rust,lean}.smt2 for a solver run.
#
# Usage: triage_symcc.sh <dir-or-schema.bin>...     (dirs are searched for *.schema.bin recursively)
# Inputs (environment):
#   TRIAGE_BIN   the built `triage` binary; default: build analysis/symcc_triage (needs the Lean library built and
#                `source cedar-drt/set_env_vars.sh`, see README "local build")
#   ALL=1        print EQUAL (policy, env) pairs too (default: only DIFFER and errors)
#   OUT_PREFIX   write the SMT-LIB files of DIFFER pairs under this prefix
#   TIMEOUT (120) seconds per input
# Output: one block per input. Also reads schema `.cedarschema` / policy `.cedar` text files if you pass those instead
#   of `.bin` (hand-written reproductions: analysis/symcc_triage/README.md).
# Known false-positive classes seen so far: (1) a record whose attributes the proto wire order and the sorted order
#   disagree on, when the harness compiled in wire order (fixed in the harness); (2) deeply nested inputs that exceed a
#   JSON depth limit of 128 in the serializer; neither shows as DIFFER here.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/../lib/common.sh"
help_if_asked "${1:-}"
[[ $# -ge 1 ]] || { help_if_asked --help; exit 2; }
if [[ -z "${TRIAGE_BIN:-}" ]]; then
  ensure_lean_env
  (cd "$RB_SCRIPTS_DIR/analysis/symcc_triage" && cargo build --release > build.log 2>&1) || { tail -20 "$RB_SCRIPTS_DIR/analysis/symcc_triage/build.log"; die "triage build failed (Lean library built? set_env_vars.sh sourced?)"; }
  TRIAGE_BIN="${CARGO_TARGET_DIR:-$RB_SCRIPTS_DIR/analysis/symcc_triage/target}/release/triage"
fi
ensure_lean_env
[[ -x "$TRIAGE_BIN" ]] || die "TRIAGE_BIN=$TRIAGE_BIN is not executable"
if [[ "${ALL:-0}" == 1 ]]; then unset QUIET; else export QUIET=1; fi
mapfile -t INPUTS < <(for a in "$@"; do if [[ -d "$a" ]]; then find "$a" -name '*.schema.bin' | sort; else echo "$a"; fi; done)
[[ ${#INPUTS[@]} -gt 0 ]] || die "no inputs found"
n_eq=0; n_diff=0
for s in "${INPUTS[@]}"; do
  p="${s%.schema.bin}.policies.bin"; [[ "$s" == *.schema.bin ]] || p="${s%.*}.cedar"
  echo "##### $s"
  full="$(timeout "${TIMEOUT:-120}" "$TRIAGE_BIN" "$s" "$p" "${OUT_PREFIX:--}" 2>&1)" || true
  if [[ -z "$full" ]]; then echo "  EQUAL (all policies and request environments)"; n_eq=$((n_eq+1))
  else printf '%s\n' "$full" | cut -c1-400; grep -q ': DIFFER$' <<< "$full" && n_diff=$((n_diff+1)); fi
done
echo "summary: $n_eq inputs fully EQUAL, $n_diff inputs with a DIFFER pair, out of ${#INPUTS[@]}"
