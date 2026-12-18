---
name: project_specimen-drt-layer3
description: Layer-3 branch cedar/specimen-drt (on #1088): DRT on the Specimen-derived generators via FFI; ParserImage receiver gap found
---

Branch `cedar/specimen-drt` in ~/pr-stack/cedar-l2 (on cedar/relational-gen 4a01f236), commit 0a6a3ad0, pushed to <fork-user> fork 2026-11-11 (no PR). Fork-only.

Contents: `CedarProto/Encode.lean` (Lean→protobuf, ported from ~/drt-basalt), `CedarFFI/Generate.lean` (`@[export generateSchemaPolicies]`: derived GenTypeEnvF all flags on + ValidGuidedPolicy at IO/SplitMix; needs `set_option maxHeartbeats 0` for codegen), `CedarFFIGen.lean` root + `lean_lib CedarFFIGen`, `scripts/ListMods.lean`; Rust: `cedar-lean-ffi` feature `specimen-gen` (cfg_attr links `CedarFFIGen_all` archive in lean_ffi.rs AND lean_ffi/tpe.rs, `Lake_shared` dylib, init `initialize_Cedar_CedarFFIGen`, `generate_schema_policies` → `Generated{schema,policies,undecodable}`, test `generated_policies_validate` 64/64), `build_lean_lib_gen.sh` (archive of 2123 modules + splitmix.o from libsplitmix.a), fuzz target `validation-drt-specimen` (seed: u64, required-features), cedar-drt README section. Needs `./cedar` = cedar main bdcd6a5c (worktree of ~/cedar-main).

Finding: `ParserImage.call` (layer 1, Typing.lean) admits method-style ext calls with no receiver (`toMilliseconds()`) in dead operands; Rust proto decode rejects → harness skips + logs (~0.6%). Fix ParserImage later (not yet done). Fix touches only ParserImage.call (#1087) + parserImageB/parserImage_iff/anyExprB proofs (#1088); derived code unchanged (ParserImage is hand-written DecOpt + DeadOperand generate-and-filter). 10-min run: 88,677 seeds (~350k policies), 0 mismatches. Related: [[pr-stacks-2026-11]].
