---
name: specimen-native-derivation
description: "cedar-lean lake builds run Specimen from per-module .so that `lake build` never rebuilds — in-place Specimen edits are silently ignored; plus whole-lib .so trick 722 s → 152 s"
---

**Stale-dynlib gotcha (found 2026-12-12):** cedar-lean's lakefile `nativeLibs` passes `--load-dynlib` for
(nearly) every Specimen module's per-module .so (`.lake/packages/specimen/.lake/build/lib/lean/specimen_Specimen_*.so`,
incl. ScoringInversion, DeriveConstrainedProducer, DeriveSchedules). `lake build <target>` does NOT rebuild those
`:dynlib` facets, so after editing/patching the Specimen package in a cedar worktree, derivations keep running the
OLD native scheduler — schedules and generated code don't change, with no error. (Cost: a whole build + DRT
comparison came out bit-identical before this was caught.) Fix: rebuild them —
`T=$(grep -o "specimen_Specimen_[A-Za-z_]*\.so" lakefile.lean | sed 's/specimen_//; s/\.so//; s/_/./g; s/$/:dynlib/')`
then `lake build ${=T}` — and force re-derivation (lake won't re-run the derive since oleans' hashes are unchanged:
move the module's `.trace` aside). Check: sample a fixed-seed generator against the lake-built olean and against
an in-file derive with the intended Specimen (LEAN_PATH swap); hashes must match. Probe files in ~/sv3/tmp/inv/probe/.
Same hazard for Basalt package edits.

**Whole-lib .so speedup:** `lake env lean <derive file>` loads no dynlibs → interpreted. Build `lake build
Specimen:shared basalt/Basalt:shared splitmix/SplitMix:shared splitmix/SplitMixFFI:shared` (in ~/pr-stack/specimen-inv;
basalt/splitmix copied not symlinked) and pass `--load-dynlib` for batteries, Qq, aesop, proofwidgets, importGraph,
LeanSearchClient, plausible, mathlib, splitmix FFI, splitmix, basalt, specimen (that order; ~/sv3/tmp/inv/libs.sh,
runners run_cedar_native.sh / run_with.sh <specimen-dir> — need LD_LIBRARY_PATH from `lake env`). ExprGen derive:
722 s → 152 s, identical schedules. zsh: ${=L} to split.
Related: [[recvpath-experiment]]
