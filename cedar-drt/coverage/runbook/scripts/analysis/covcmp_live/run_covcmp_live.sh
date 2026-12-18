#!/usr/bin/env bash
# run_covcmp_live.sh - replay a libFuzzer CORPUS (raw bytes files, e.g. a nightly campaign's corpus of the
# type-directed handwritten generator) through the handwritten generator and the STRICT validator, and count
# the LIVE (typechecked) nodes of the policies the validator ACCEPTS: per operator and per extension function
# ("ext call:<fn>"), as the share of valid policies with >= 1 and the mean per policy per request environment.
# It is the nightly-corpus counterpart of ../livecount (which reads a run's own corpus format). Its output
# is turned into the table by ../ext_function_tables.py nightly.
#
# Usage: run_covcmp_live.sh <corpus-dir> <out.tsv>
# Inputs (environment):
#   UNDIRECTED=1   corpus of the UNDIRECTED generator (validation-drt); default is the type-directed settings
#   ONLY=file      only the corpus entries named in this file (one file name per line), e.g. the valid ones from LISTVALID=1
#   DUMPJSON=1     also print every policy as JSON with a V/I (valid/ill-typed) tag (stdout)
#   LISTVALID=1    print the names of the corpus files whose policies validate
#   KPATH_OUT=f    also write the 2-paths (parent>child labels) with their policy counts to f
#   CARGO_TARGET_DIR (default <dir of this script>/target)
# Output: <out.tsv>: first line `policies N`, then `feature<TAB>mean per policy per env<TAB>share of policies with >= 1`;
#   the summary line "validated X (valid Y), skipped Z" goes to stderr (<out.tsv>.err).
# To match a campaign's Cedar version exactly, point the paths in Cargo.toml at a checkout of its commit first.
# Build needs no Lean. Idempotent (overwrites <out.tsv>).
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/../../lib/common.sh"
help_if_asked "${1:-}"
[[ $# -eq 2 ]] || { help_if_asked --help; exit 2; }
CORPUS="$1"; OUT="$2"
[[ -d "$CORPUS" ]] || die "corpus dir not found: $CORPUS"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HERE/target}"
(cd "$HERE" && cargo build --release > "$HERE/build.log" 2>&1) || { tail -20 "$HERE/build.log"; die "build failed"; }
FEAT=1 "$CARGO_TARGET_DIR/release/covcmp" hw "$CORPUS" > "$OUT" 2> "$OUT.err"
tail -1 "$OUT.err"; echo "wrote $OUT ($(wc -l < "$OUT") lines); table: python3 -I $HERE/../ext_function_tables.py nightly $OUT"
