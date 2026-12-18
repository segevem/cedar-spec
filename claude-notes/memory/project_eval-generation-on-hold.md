---
name: eval-generation-on-hold
description: "Specimen-derived eval/authorization input generation scoped then put ON HOLD by user (2026-12-09); what exists and what's missing"
---

User put Specimen-based eval testing on hold (2026-12-09). Don't start it unprompted.

State when paused:
- No Specimen-derived eval target exists. `multienv_drt` (~/st-drt/cedar-spec/cedar-drt/coverage) runs auth/slice/batched/tpe oracles on Specimen schemas+policies, but entities/requests come from hand-written `multienv_entgen.rs` (231 lines, rand).
- `ValidRequest` (Relational/Request.lean, 108 lines) and `ValidEntities` (Relational/Entities.lean, 136 lines) already exist with `_iff` proofs in the #1087 tree but nothing in CedarGen derives from them.
- Plan if resumed: (1) derive request/entity generators (check Specimen schedulability of ActionsExist/AncestorsAllowed), (2) tie policy entity literals to the store, else most results are entityDoesNotExist. A relational evaluator (~40–60 rules est.) only if outcome steering is wanted; on valid inputs only 3 error kinds remain (`EvaluatesTo`, Thm/Validation/Typechecker/Basic.lean:61).

**How to apply:** if eval comes up again, start from this state rather than re-surveying.
