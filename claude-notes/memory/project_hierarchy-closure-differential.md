---
name: hierarchy-closure-differential
description: "2026-11-04 demonstrated Lean-vs-Rust validation differential on a non-closed (declared) entity hierarchy that Lean's validateWellFormed accepts; repro files"
---

Lean's `validateWellFormed` does not require entity-type ancestor sets to be transitively closed, but Lean's typechecker (`descendentOf`, one-hop `contains`) assumes it; Rust closes the hierarchy at schema construction AND on `Schema::decode` (`try_validate` → `compute_tc`, schema.rs:1480; entity types allow cycles: `compute_tc(_, false)`; actions acyclic: `true`).

Repro (schema `User in [Team]`, `Team in [Org]`, action view principal User resource Org; `validateWellFormed` = ok):
- `when { if principal in Org::"o" then 1 else true }`: Lean on declared schema VALID, Rust lubErr (Lean on closed schema also lubErr).
- `when { principal in Org::"o" }`: Lean on declared schema `impossiblePolicy`, Rust VALID (Lean closed VALID) — the direction the DRT checks (Rust passes ⇒ Lean passes).
Files: Lean ~/relpr/hierdiff/Diff.lean (run with `lake env lean` from cedar-spec-relational/cedar-lean); Rust /tmp/hierdiff_rs (cargo run against cedar-main).
Not reachable in the standard DRT path (Lean gets Rust's re-encoded, closed schema). Decision implied: spec should state `TypeEnvWF ↔ validateWellFormed = ok ∧ HierarchyClosed`; worth reporting to Cedar team (missing check or documented assumption). Related: [[relational-spec-items-1-4]].
