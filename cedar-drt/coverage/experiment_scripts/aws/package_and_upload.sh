#!/bin/bash
#
# Snapshot the LOCAL working tree (this cedar-spec worktree and the cedar checkout its `cedar`
# symlink points to) into a tarball and upload it to S3, so that a fresh EC2 instance builds exactly
# this code, including uncommitted changes.
#
# Layout of the tarball (one parent for all):   cedar-spec/  cedar/
#   * `cedar-spec/cedar` is a symlink to `../cedar`; the real target of this tree's `./cedar`
#     symlink (CEDAR_DIR, found by resolving it) is shipped as `cedar/` next to it.
#   * Specimen is NOT shipped as a directory. It is a git dependency of cedar-lean/lakefile.lean
#     (`require specimen from git ...`), and the instance does not run lake: it uses the prebuilt
#     Lean archive from lean_cache.tgz (LEAN_CACHE=1, below).
#
# THE SPECIMEN PIN. In this tree cedar-lean/lakefile.lean and lake-manifest.json pin Specimen with a
# LOCAL file:// URL, which only exists on this machine. That is fine as long as the instance does not
# run lake (the normal case, with LEAN_CACHE=1). When Specimen's branch is on GitHub, set
# SPECIMEN_GIT_URL below to its URL: the packaged copy of the two files then gets that URL instead,
# so that a lake build on the instance (no cache) also works. NOTHING is pushed by this script, and
# the files in the working tree are not touched.
#
# DRY_RUN=1 builds the tarball (and, with LEAN_CACHE=1, the cache) into $DRY_RUN_DIR and uploads
# nothing; use it to check the layout.
set -euo pipefail

CONFIG="${CONFIG:-}"
[[ -n "$CONFIG" && -f "$CONFIG" ]] && source "$CONFIG"

# Source dirs. CEDAR_SPEC_DIR is this worktree (default: the one holding this script); CEDAR_DIR is
# where its `cedar` symlink points.
CEDAR_SPEC_DIR="${CEDAR_SPEC_DIR:-$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd)}"
CEDAR_DIR="${CEDAR_DIR:-$(readlink -f "$CEDAR_SPEC_DIR/cedar")}"
# PLACEHOLDER, to be set once the Specimen branch is on GitHub, e.g. https://github.com/<owner>/specimen
SPECIMEN_GIT_URL="${SPECIMEN_GIT_URL:-}"
BUCKET="${BUCKET:-__S3_BUCKET__}"
SRC_PREFIX="${SRC_PREFIX:-bootstrap}"
DRY_RUN="${DRY_RUN:-0}"
DRY_RUN_DIR="${DRY_RUN_DIR:-/tmp/cedar-package-dry-run}"
export AWS_PROFILE="${AWS_PROFILE:-default}"

for d in "$CEDAR_SPEC_DIR" "$CEDAR_DIR"; do
  [[ -d "$d" ]] || { echo "ERROR: source dir not found: $d" >&2; exit 1; }
done
[[ -f "$CEDAR_DIR/cedar-policy/Cargo.toml" ]] || { echo "ERROR: $CEDAR_DIR does not look like the cedar checkout" >&2; exit 1; }

if [[ "$DRY_RUN" == "1" ]]; then TMP="$DRY_RUN_DIR"; rm -rf "$TMP"; mkdir -p "$TMP"
else TMP="$(mktemp -d)"; trap 'rm -rf "$TMP"' EXIT; fi
TARBALL="$TMP/src.tgz"

EXCLUDES=(
  --exclude-vcs --exclude='*/.claude' --exclude='.claude'
  --exclude='*/.lake' --exclude='.lake'
  --exclude='*/target' --exclude='target'            # build dirs (NOT src/target.rs)
  --exclude='*/target_cov' --exclude='target_cov' --exclude='*/target_sancov' --exclude='target_sancov'
  --exclude='*/build' --exclude='*.profraw' --exclude='*.rlib' --exclude='*.rmeta'
  --exclude='*/exp_ci_results' --exclude='exp_ci_results' --exclude='*/exp_results*'
  --exclude='*/corpus' --exclude='*/corpus_*' --exclude='*/repeated_results' --exclude='*/coverage_results*'
  --exclude='*/fuzz_binary' --exclude='fuzz_binary' --exclude='*/artifacts'
  --exclude='*/dumped_tests*' --exclude='*/crash_dump' --exclude='__pycache__'
  --exclude='*/kept_examples' --exclude='*/pruned_examples' --exclude='*/validation_dump*'
  --exclude='*/.experiment_holding' --exclude='*/node_modules' --exclude='*.png' --exclude='*.pptx' --exclude='*.odp'
)

# Provenance: commits and dirty files, so that the run is traceable.
PROV="$TMP/PROVENANCE.txt"
{
  echo "packaged (UTC): $(date -u +%FT%TZ)"
  echo "sources: cedar-spec=$CEDAR_SPEC_DIR  cedar=$CEDAR_DIR  specimen_git_url=${SPECIMEN_GIT_URL:-<local pin kept>}"
  for d in "$CEDAR_SPEC_DIR" "$CEDAR_DIR"; do
    echo "== $d =="
    echo "  HEAD: $(git -C "$d" rev-parse HEAD 2>/dev/null || echo n/a)"
    echo "  branch: $(git -C "$d" rev-parse --abbrev-ref HEAD 2>/dev/null || echo n/a)"
    echo "  dirty:"; git -C "$d" status -s 2>/dev/null | sed 's/^/    /' || true
  done
} > "$PROV"

echo "Assembling the tarball (layout cedar-spec/ + cedar/) ..."
# One archive, each source dir given its top-level name by --transform, so the sources can live anywhere.
add() { # <src_dir> <top_name>
  local src="$1" top="$2" base; base="$(basename "$src")"
  tar rf "$TMP/src.tar" "${EXCLUDES[@]}" \
    --transform "s,^${base}\(/\|$\),${top}\1," \
    -C "$(dirname "$src")" "$base"
}
tar cf "$TMP/src.tar" -C "$TMP" PROVENANCE.txt
add "$CEDAR_SPEC_DIR" cedar-spec
add "$CEDAR_DIR"      cedar
# The excludes above (`*/corpus_*`, meant for corpus dirs) also match experiment_scripts/corpus_cut.py: add it explicitly.
tar rf "$TMP/src.tar" --transform "s,^,cedar-spec/," -C "$CEDAR_SPEC_DIR" cedar-drt/coverage/experiment_scripts/corpus_cut.py
# cedar-spec/cedar must be the relative link ../cedar (the worktree's is absolute and local).
mkdir -p "$TMP/lnk/cedar-spec"; ln -sfn ../cedar "$TMP/lnk/cedar-spec/cedar"
tar --delete -f "$TMP/src.tar" cedar-spec/cedar 2>/dev/null || true
tar rf "$TMP/src.tar" -C "$TMP/lnk" cedar-spec/cedar
# The Specimen pin: with SPECIMEN_GIT_URL, ship a copy of the two files that has it.
if [[ -n "$SPECIMEN_GIT_URL" ]]; then
  mkdir -p "$TMP/pin/cedar-spec/cedar-lean"
  for f in lakefile.lean lake-manifest.json; do
    sed -E "s,file://[^\"]*specimen[^\"]*,${SPECIMEN_GIT_URL},g" "$CEDAR_SPEC_DIR/cedar-lean/$f" > "$TMP/pin/cedar-spec/cedar-lean/$f"
    tar --delete -f "$TMP/src.tar" "cedar-spec/cedar-lean/$f" 2>/dev/null || true
  done
  tar rf "$TMP/src.tar" -C "$TMP/pin" cedar-spec/cedar-lean/lakefile.lean cedar-spec/cedar-lean/lake-manifest.json
  echo "  Specimen pin rewritten to $SPECIMEN_GIT_URL in the packaged lakefile.lean and lake-manifest.json"
else
  echo "  Specimen pin: the local file:// pin is kept (fine with LEAN_CACHE=1: the instance does not run lake)"
fi
gzip -c "$TMP/src.tar" > "$TARBALL"

SIZE="$(du -h "$TARBALL" | cut -f1)"
DEST="s3://$BUCKET/$SRC_PREFIX/src.tgz"
if [[ "$DRY_RUN" == "1" ]]; then
  echo "DRY RUN: $SIZE tarball at $TARBALL (not uploaded; would go to $DEST)"
else
  echo "Uploading $SIZE -> $DEST"
  aws s3 cp "$TARBALL" "$DEST"
  echo "Done: $DEST"
fi

# Prebuilt Lean side, so that the instance does not run `lake build` (about 15 minutes, and it needs
# Specimen's git pin). The Rust FFI links ONE archive, `libCedarFFIGen_all.a`: everything that
# `CedarFFIGen` reaches (Cedar, the SymCC compiler, the protobuf code, Specimen, Basalt, ...), built
# by `cedar-lean-ffi/build_lean_lib_gen.sh`. It is rooted so that `tar x -C $WORK` puts it at
# cedar-spec/cedar-lean/.lake/build/lib/. Valid for as long as the Lean sources and toolchain are the
# ones it was built from; re-run with LEAN_CACHE=1 after any change to the Lean side.
if [[ "${LEAN_CACHE:-0}" == "1" ]]; then
  A="$CEDAR_SPEC_DIR/cedar-lean/.lake/build/lib/libCedarFFIGen_all.a"
  [[ -f "$A" ]] || { echo "ERROR: $A missing; run cedar-lean-ffi/build_lean_lib_gen.sh" >&2; exit 1; }
  tar czf "$TMP/lean_cache.tgz" -C "$CEDAR_SPEC_DIR/cedar-lean" \
    --transform 's,^[.]lake,cedar-spec/cedar-lean/.lake,' .lake/build/lib/libCedarFFIGen_all.a
  LDEST="s3://$BUCKET/$SRC_PREFIX/lean_cache.tgz"
  if [[ "$DRY_RUN" == "1" ]]; then
    echo "DRY RUN: $(du -h "$TMP/lean_cache.tgz" | cut -f1) lean cache at $TMP/lean_cache.tgz (would go to $LDEST)"
  else
    echo "Uploading $(du -h "$TMP/lean_cache.tgz" | cut -f1) -> $LDEST"
    aws s3 cp "$TMP/lean_cache.tgz" "$LDEST"
    echo "Done: $LDEST"
  fi
fi
