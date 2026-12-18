#!/usr/bin/env bash
# classify_violations.sh - classify saved VALIDATION violations (Rust validator vs Lean validator).
# Runs `repro_val1 --classify` on every saved input: it re-validates the policies with both validators and
# applies the fuzz targets' own classification:
#   known_action_spelling  Lean ACCEPTS, Rust REJECTS, and Rust accepts the policies once the `action` variable is
#                          replaced by each action literal. This is the known divergence: Lean substitutes the
#                          request's action literal for the variable BEFORE typechecking (Validator.lean:
#                          substituteAction), Rust keeps `action`, so a capability (hasTag/has) established on `action`
#                          is not seen for the literal (and vice versa) and an `if` whose branches spell the action
#                          both ways typechecks differently. Not a bug of the harness; counted apart and NOT a violation.
#   violation              any other disagreement, and the opposite direction (Lean rejects, Rust accepts) always
#   agree                  no longer disagrees (e.g. a stale input, or a flaky Lean call)
# The fuzz targets and the experiment's probe/collect apply the same filter, so a saved `viol_*` file that
# classifies as known_action_spelling means the run predates the filter (re-classify, do not count it);
# `known_*` files (the first 20 per process) are the filtered ones, kept for inspection.
#
# Usage: classify_violations.sh <dir>...        (searches viol_*.schema.bin and known_*.schema.bin recursively)
#        classify_violations.sh --selftest      (runs repro_val1 --selftest: 10 hand-written cases, expects 0 failures)
# Inputs (environment):
#   REPRO_BIN  the built repro_val1; default: build it in coverage/ (`cargo build --release --bin repro_val1
#              --features specimen-gen,symcc,s3`; needs the Lean library and `source cedar-drt/set_env_vars.sh`)
#   SHOW (0)   1 prints the first Rust error line of each real violation
# Output: a tally, the list of real `violation` files, and the per-input TSV (tag, file, Rust errors) in $TSV_OUT (default: stdout tally only).
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/../lib/common.sh"
help_if_asked "${1:-}"
[[ $# -ge 1 ]] || { help_if_asked --help; exit 2; }
if [[ -z "${REPRO_BIN:-}" ]]; then
  ensure_lean_env
  (cd "$COVERAGE_DIR" && cargo build --release --bin repro_val1 --features specimen-gen,symcc,s3 > "${TMPDIR:-/tmp}/repro_build.log" 2>&1) \
    || { tail -20 "${TMPDIR:-/tmp}/repro_build.log"; die "repro_val1 build failed"; }
  REPRO_BIN="${CARGO_TARGET_DIR:-$COVERAGE_DIR/target}/release/repro_val1"
fi
ensure_lean_env
[[ -x "$REPRO_BIN" ]] || die "REPRO_BIN=$REPRO_BIN is not executable"
if [[ "$1" == "--selftest" ]]; then exec "$REPRO_BIN" --selftest; fi
mapfile -t FILES < <(for d in "$@"; do find "$d" \( -name 'viol_*.schema.bin' -o -name 'known_*.schema.bin' \) | sort; done)
[[ ${#FILES[@]} -gt 0 ]] || die "no viol_*.schema.bin / known_*.schema.bin under: $*"
TSV="${TSV_OUT:-$(mktemp)}"
"$REPRO_BIN" --classify "${FILES[@]}" > "$TSV"
echo "classified ${#FILES[@]} inputs:"; cut -f1 "$TSV" | sort | uniq -c | sort -rn | sed 's/^/  /'
if grep -q '^violation' "$TSV"; then
  echo "REAL violations (triage these):"; grep '^violation' "$TSV" | cut -f2 | sed 's/^/  /'
  [[ "${SHOW:-0}" != 1 ]] || grep '^violation' "$TSV" | cut -f2,3 | cut -c1-300
fi
[[ -n "${TSV_OUT:-}" ]] && echo "per-input TSV: $TSV" || rm -f "$TSV"
exit 0
