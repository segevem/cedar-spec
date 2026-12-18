#!/usr/bin/env bash
# package.sh - snapshot the LOCAL working tree (cedar-spec + the cedar checkout) into a source tarball
# (and the prebuilt Lean archive) and upload both to s3://$BUCKET/$SRC_PREFIX/. Thin wrapper around
# experiment_scripts/aws/package_and_upload.sh that
#   * insists on a NEW SRC_PREFIX per package (never overwrite a tarball a running instance may read),
#   * ships the Lean archive by default (LEAN_CACHE=1: the instance does not run lake),
#   * and VERIFIES the tarball afterwards: it must contain experiment_scripts/corpus_cut.py (an old
#     exclude pattern `*/corpus_*` silently dropped it: the collect then failed at the cut), the
#     runbook, and the fuzz targets of the approaches file.
#
# Inputs (environment):
#   BUCKET        required  S3 bucket of the experiment (placeholder: your bucket)
#   SRC_PREFIX    required  key prefix of this package, e.g. bootstrap-$(date -u +%Y%m%d)
#   LEAN_CACHE    optional  1 (default) also builds+uploads lean_cache.tgz (needs libCedarFFIGen_all.a, see README)
#   SPECIMEN_GIT_URL optional  URL to put in the packaged lakefile (only needed without LEAN_CACHE)
#   DRY_RUN       optional  1: build the tarball into $DRY_RUN_DIR (default /tmp/runbook-package-dry) and upload nothing
#   APPROACHES_FILE optional  if set, each fuzz target named in column 5 must exist in the tarball
#   AWS_PROFILE, REGION   see README.md
# Output: the S3 objects; prints the tarball listing check. Not destructive (uploads new keys only);
#   without DRY_RUN=1 it needs CONFIRM=1 because it writes to S3.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/../lib/common.sh"
help_if_asked "${1:-}"

DRY_RUN="${DRY_RUN:-0}"
if [[ "$DRY_RUN" == "1" ]]; then BUCKET="${BUCKET:-__DRY__}"; SRC_PREFIX="${SRC_PREFIX:-dry}"; fi
need BUCKET SRC_PREFIX
export BUCKET SRC_PREFIX DRY_RUN LEAN_CACHE="${LEAN_CACHE:-1}"
export DRY_RUN_DIR="${DRY_RUN_DIR:-/tmp/runbook-package-dry}"
if [[ "$DRY_RUN" != "1" ]]; then
  if ! is_confirmed; then
    echo "DRY RUN (nothing built or uploaded): would run package_and_upload.sh with BUCKET=$BUCKET SRC_PREFIX=$SRC_PREFIX LEAN_CACHE=$LEAN_CACHE"
    echo "Use DRY_RUN=1 to build the tarball locally and check it, CONFIRM=1 to upload."; exit 0
  fi
  if awsx s3 ls "s3://$BUCKET/$SRC_PREFIX/src.tgz" >/dev/null 2>&1; then
    die "s3://$BUCKET/$SRC_PREFIX/src.tgz already exists: use a new SRC_PREFIX (a running instance may be reading it)"
  fi
fi

"$AWS_SCRIPTS/package_and_upload.sh"

# ---- verify the tarball ----
if [[ "$DRY_RUN" == "1" ]]; then
  TGZ="$DRY_RUN_DIR/src.tgz"; LIST="$(mktemp)"; tar tzf "$TGZ" > "$LIST"
else
  LIST="$(mktemp)"; awsx s3 cp "s3://$BUCKET/$SRC_PREFIX/src.tgz" - | tar tzf - > "$LIST"
fi
trap 'rm -f "$LIST"' EXIT
bad=0
check() { if grep -q -E "$1" "$LIST"; then echo "  ok      $2"; else echo "  MISSING $2"; bad=1; fi; }
echo "tarball check ($(wc -l < "$LIST") entries):"
check 'experiment_scripts/corpus_cut\.py$'       "experiment_scripts/corpus_cut.py"
check 'experiment_scripts/run_experiment\.sh$'   "experiment_scripts/run_experiment.sh"
check 'experiment_scripts/coverage_analyze\.py$' "experiment_scripts/coverage_analyze.py"
check 'coverage/runbook/README\.md$'             "runbook/README.md (so the remote helpers exist on the instance)"
check 'coverage/src/bin/repro_val1\.rs$'         "repro_val1.rs"
if [[ -n "${APPROACHES_FILE:-}" && -f "$APPROACHES_FILE" ]]; then
  while read -r _ _ _ _ tgt _; do
    [[ -n "${tgt:-}" ]] || continue
    check "fuzz/fuzz_targets/$tgt\.rs\$" "fuzz target $tgt"
  done < <(grep -vE '^[[:space:]]*(#|$)' "$APPROACHES_FILE")
fi
[[ $bad == 0 ]] || die "the tarball is incomplete (see MISSING above); do NOT launch from it"
echo "package OK: s3://$BUCKET/$SRC_PREFIX/"
