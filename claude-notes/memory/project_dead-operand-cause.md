---
name: dead-operand-cause
description: Why the derived gen puts size into dead operands (3 structural causes) vs how the Rust type-directed gen does getTag/records (unguarded = ill-typed); code pointers
---

Follow-up to [[dead-operand-dominance]] (2026-12-10). Three structural causes in ours:

1. **Dead operands are free, live ones constrained.** `Typing.lean` andShort/orShort/iteTt/iteFf
   send the skipped operand to `DeadOperand` (CedarGen/Relational/DeadOperand.lean: only declared +
   parser image, never fails, takes full remaining size). ff/tt-typed left operands are abundant
   (`false`, hasTagFf, `is` mismatch, eq of distinct lits, has on absent attr). Live subterms fail and
   backtrack to small base cases → live stays ~13 nodes while total grows.
2. **Multi-env splitting guards** (PolicyGen.lean:27 ValidGuidedPolicy: conditions "guarded by a test
   on the request that is false in some" env) → branch live only in its own env (mean << best env).
3. **Capabilities:** `getTag` needs `c ⊩ x₁ ∋ᵗᵃᵍ x₂` from a prior hasTagAnyBool on the left of
   `&&`/ite cond, same receiver+key; premises generated left-to-right → rare live; free in dead ops.

Rust gen (cedar-policy-generators/src/expr.rs): type-directed, capability-blind.
`generate_get_tag_for_type` (expr.rs:897) emits getTag with NO hasTag guard → ill-typed in strict
validation (exercises validator ERROR path, not success path). Record target (expr.rs:719): literal 2,
ite 2, entity attr 4, record attr 3, tag 3, context 1. Weights for ours: ExprGenWeights.lean
(favorStructure/favorRequestVars: record ×8, getTag ×2, isEmpty ×10, callExt ×2).

**Why:** both gens fail opposite ways — hw produces the ops but mostly ill-typed; ours well-typed but
hides hard ops where the validator never looks. **How to apply:** fix by shrinking dead-operand size
(size cap on DeadOperand draws / weight down short-circuit rules) and by a capability-pairing
production (generate `hasTag k x && <body using getTag x k>` as one rule), not by raising op weights.
Union-over-envs measure (`livePaths` in CedarHybrid.lean) separates cause 1 vs 2.
