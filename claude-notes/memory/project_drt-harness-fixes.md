---
name: drt-harness-fixes
description: 2026-10-22 DRT harness bug fixes (record-order + JSON-depth false positives, silent schema skip) on two local branches, plus the multi-oracle multienv DRT driver and campaigns
---

Branches (local only, NOT pushed — ask before pushing/PRs):
- Upstream-ready `drt-proto-record-order-json-depth` (worktree ~/cedar-spec-drtfix, off origin/main d087792d), commit cb162d81: Lean proto decoder sorts record fields (`CedarProto/Expr.lean` `Record.toExpr` canonicalize), `lean_object.rs` serde_json `disable_recursion_limit` + serde_stacker, unit test `testRecordFieldOrder` (508/508 Lean unit tests pass), `cargo check` ok against cedar main (worktree ~/cedar-main).
- Fork `drt-harness-fixes` (worktree ~/cedar-spec-drtfix-fork, off relational-typeof 0c96364e): 99bb64fc fixes 1–3 (3 = SymCC schema-load failure is a violation/panic, not skip), 4f511c78 `multienv_drt` driver + `multienv_entgen` (schema-driven entities/requests) — oracles val/symcc/level/rt/manifest + auth/slice/batched/tpe over GROUP-policy sets.
Latent upstream issue NOT fixed: Lean validate stops at first error + FFI filters `impossiblePolicy` → multi-policy sets can mask/fabricate validation mismatches (test_implementation.rs filter_warnings).
Campaign tree: ~/st-drt (4.34 copy, proof-stubbed). Runs: runs/ (val+symcc, 7.4M), runs2/ (phase 1 all per-policy oracles), runs3/ (phase 2 world oracles). Related: [[symcc-crash-findings-and-hardening]].
RESULTS (2026-10-22, 12×30min each): phase 1 (runs2) 2.08M policies × {strict val Rust-vs-Lean, levels 0..8, symcc terms (with fixes), 7 roundtrips, manifest} → 0 violations. Phase 2 (runs3) 1.38M 4-policy sets / 1.88M requests (27% Allow, 0.22% with eval errors) × {auth, slicing, batched, TPE} → 0 violations. No Cedar bugs found; only the 2 harness false positives (fixed) + review findings. Limits: old ./cedar (9eb34ec4) + 4.34 research Lean spec, no extHasAttr/templates, error paths sparse, no cvc5 solve path.
