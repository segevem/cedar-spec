---
name: recvpath-experiment
description: "record-demand getAttr PoC in ~/pr-stack/cedar-recv: v1 RecvPath (depth-indexed, ckpt 4b4f6a47) then v2 inside-out getAttrPath (PathBase/AttrPath/FieldReach, uncommitted): live Record 0.018→0.58, 2.6–4.4x faster than v1"
---

2026-12-10, worktree ~/pr-stack/cedar-recv, branch exp/recvpath (local only). Rollback commit
e842b706 = baseline; RecvPath edits to Cedar/Validation/Relational/Typing.lean UNCOMMITTED; proofs
stubbed with `sorry -- RECVPATH-EXPERIMENT` (7 theorems). User scoped it: records only, proof of concept.

Design: `HasType.getAttrRecord` → `RecvPath x₁ c env 0 ty [a] rty oc₁` (+ getAttrRecordOptional,
caps-first). RecvPath ctors = record-compatible HasType ctors (varContext, record via RecvFields,
getAttrRecord (n+1), getAttrEntity, getTag, iteTt, iteFf, iteAnyBool w/ LubAt); no "general" ctor.
New relations must go at END of the mutual block (recursor motive numbering).

Pitfall fixed: Specimen scheduled RecvPath.iteAnyBool by fabricating c₁ via CapMerge and checking x₁
last → cout-given/caps-output HasType modes → RecordTypeOf/SortsTo ∃ a b → `BacktrackGenFor Attr
a < a'` failure (dep graph 1224 edges). Fix: `c ∪ᶜᵃᵖ id c₁`, `id c₁ ∪ᶜᵃᵖ c₂`, `x₃ : .record (.mk (id r₃))`
→ schedule x₁ → CapMerge → Lub inv → RecvPath x₂ → LubAt gives r₃,r → x₃ (683 edges).

Results (ophist 3000 8, ~/sv3/drt436/ophist/recv/): Record live-any 0.018→0.997 (hw-valid 0.081, now
12x OVER hw), GetAttr 0.118→1.136; ctx GetAttr.0 1.4→500/1000, If branches 348, nested 125; other ops
−10–25% live; 28 s vs 20 s. Binary cedar-drt-hybrid-recv (LEAN_COVERAGE=0 EXE=… build.sh).
Next likely: weight down RecvPath record ctor. Related [[dead-operand-dominance]], [[dead-operand-cause]],
[[exprgen-derivation-inspection]], [[specimen-id-force-check-mode]].

v2 (2026-12-10, uncommitted on top of 4b4f6a47): inside-out `HasType.getAttrPath` = PathBase b (context /
entityAttrReq/Opt via AttrsReach / tag / sorted literal via ReachFields / ite family via ReachExpr, LubReach)
→ AttrPath fs b c ty x a (walks fields outward; FieldReach fuses the ReachField guard into field choice so
TotalFor picks only reaching fields). Baseline `getAttrRecord` KEPT for infer/check modes; weights in
ExprGenWeights pick by mode: outputIndices index the flags too, so the expr is index 2 (not 0!).
Schedule pitfalls fixed by `id`: SortsTo (id axs'), ReachField (id fs), AttrsReach (id ety), iteTt caps
(c ∪ id c₁, id c₁ ∪ id c₂ — else CapMerge fabricates out-caps), LubReach (id fs₂). Added
BacktrackGenFor Attr (a < b) instance (Instances.lean). Derivation ~16 min verbose, 1226 generator specs
(v1 604) — getAttrPath still derived in all HasType modes. Binary cedar-drt-hybrid-recv2.
Results vs recv-dead2 (same DeadOperand weights): ms/policy sz12 3.0 vs 8.0, sz16 7.2 vs 31.8; live-any
Record 0.58 vs 1.00 (sz8), GetAttr 0.71 vs 1.14; other ops ≈ same or slightly up. Results ~/sv3/drt436/ophist/recv2/.

**iteAnyBool regression + scorer cause (2026-12-11).** v5 iteAnyBool picks `fs₂ ← arbitrary` then ReachExpr_2_7 (must hit fs₂ exactly). Pinned intended order (perm [2,0,1,3,4,5,6,7], ~/sv3/tmp/recv/derive_pin_fast.lean) scores {unbounded 1, Checking, varDeps 11} vs selected {unbounded 1, Partial, varDeps 12} → loses on density. Why: leaf aggregator `bestOf` uses full lexicographic Ord (unbounded first), so PathBase_2_6_7's advertised score = `context` ctor (unbounded 0, but its ReachField step is a Check → Checking); fs-input mode PathBase_2_7 advertises Partial. Free draw costs Total/fabrication 0 and inversion only counts same-relation, so nothing penalizes it. Derivation 709 s wall, profiler attributes only ~75 s (typeclass 52 s, codegen <1 s) → bulk is unprofiled Specimen search; noncomputableDefs saves little.
