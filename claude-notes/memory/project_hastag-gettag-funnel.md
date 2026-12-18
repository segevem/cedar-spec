---
name: hastag-gettag-funnel
description: "Measured funnel explaining why derived policy gen (F) almost never produces live hasTag-anyBool/getTag; per-1000-policy numbers at size 8, causes per stage, fix directions"
---

Measured 2026-12-12/13 on cedar-recv (`exp/recvpath`) binaries recv4j/recv6/recv7, `tagdiag 2000 8`,
`tagschema 150 8`, `scopediag 150 8` (CedarHybrid.lean diagnostics; outputs ~/sv3/tmp/inv/cmp2k/,
~/sv3/tmp/inv/tagschema-sz8.txt, scopediag-sz8.txt). Per 1000 policies, size 8:

| stage | count |
|---|---|
| live hasTag: ff ~400, anyBool ~275, tt ~1 | |
| anyBool hasTag at a granting position (&&-left / ite cond) | ~89–111 scopes |
| nodes inside those scopes | ~720–810 |
| …of the tag type | ~53–64 |
| …not size-0 leaves (getTag fits) | ~6–10 |
| getTag generated | ~0–1 |

Causes per stage:
- hasTag mix: weights come from schedule badness; hasTagFf is Partial (weight 7), hasTagAnyBool is
  Checking because of `check ¬CapTagMem` (weight 3). tt needs the cap already present. Schema is not the
  bottleneck: 95% envs have a tagged type, 59% tag principal/resource; ff mostly hits tagless receivers in
  envs that HAVE tagged types. Receivers ~60% entity literals.
- scope bodies tiny (39% one node, 26% 2–3); bool body gets leftover size.
- tag types mostly record 34% / ext 32% / string 15% / entity 13% → few matching positions in a bool body,
  mostly literal leaves.
- getTag needs size ≥1 (receiver+key). Its schedule ALREADY takes receiver+key from the cap
  (`[x₁,x₂] ← CapTagMem`), picks ety by tag type (`HasTagSchema`), re-checks `x₁ : entity ety`. Per
  eligible slot it fires ~35% (tagprobe: cap given, slot of tag type, size≥1: root 37% at sz1). So the
  ceiling ≈ 6–10 slots × 0.35 ≈ 2–3/1000; typed caps would NOT raise frequency (only save the retype).
  (An earlier claim that "premise needs independent syntactic match" was WRONG — corrected 2026-12-13.)
- some scopes dead (ff && → DeadOperand) or env-guarded (multi-env).

**Why:** the ceiling (~6–10 slots/1000) is structural; raising getTag weight can't pass it. Raising
hasTagAnyBool weight CAN widen the top of the funnel (more scopes), user thinks worth trying.
Fix directions: weight on hasTagAnyBool (top of funnel; tried 2026-12-13 as baseWeight*6+1 in
favorRequestVars), demand rule / hasTag&&getTag pairing for stages 2–3 (the real limiter). Typed caps: see update below. Related: [[dead-operand-cause]],
[[dead-operand-dominance]], [[nightly-vs-f-coverage]].

**Update 2026-12-13 (typed caps, cedar-recv uncommitted, outputs ~/sv3/tmp/inv/cmp2k/*tcaps*):** the earlier
"typed caps only save the retype" was WRONG (user's point): the base-case rule makes getTag usable at size 0.
Implemented: `TKey.tag e ety S` (S = erased context at hasTagAnyBool, `EraseCaps`), `CapTagUsable x e ety c`
(merged membership + `CapsWithin S c`, user's suggestion; hand-written total instances), rule `getTagCap`
(no recursive premise, `id ety` in schema lookup), weight 8×. Proofs off (3 `TCAPS-EXPERIMENT` sorries).
Soundness later needs typing monotonicity in caps (S ⊆ c check). Per 1000 policies: getTag in scope
0.375 → 9.1, live GetTag 0.07 → 1.4; tagprobe size-0 getTag 0% → 94%. Other ops ±3%.
Funnel correction: the "118 tag-typed slots" were ~2/3 bool-tag slots (every bool node counts: litBool 35,
and 10, not 9 …); real non-bool slots ≈ 41/1000 (string lits 17, ext 8, entity 6, long 3), getTag fills
~16% of those. Remaining limiter = few scopes (~185/1000) × tiny bodies, i.e. structural → pairing rule.
**Weights + size (2026-12-13, 500 schemas, per 1000 policies):** hasTagAnyBool 10×, andAny{Any,Tt,Ff} 2×,
binaryAppEqNonLitLub 4× (ExprGenWeights favorRequestVars; backup ~/sv3/tmp/inv/bak/ExprGenWeights.lean.tcaps4).
In-scope getTag sz8 13.5→41, sz16 35→60; live-any GetTag sz8 8→24.5, sz16 17→39. Scopes sz8 196→288,
sz16 330→490. Side effects: Eq +20%, HasTag +20%, HasAttr −8%, Less −9%, rest ±3%. sz20 gendiag times out (>25 min).
**Attr caps + size-scaled base weights (2026-12-13, 2000 schemas sz8, per 1000 policy-envs, cmp2k/*ac1,ac2,bs1*):**
typed attr caps `TKey.attrT a aty S`, `CapAttrUsable`, rule `getAttrCap` (mirror of getTagCap). Optional-attr
reads 0 → 1.9 (8×) → 2.9 (40×, "ac2"). Specimen quirk found: base rules' weight fn/modifier always sees size 0
(base producer term shared by size-0 and size>0 pools, weight folded). Patched specimen-inv
DeriveConstrainedProducer.compileInductiveSchedule: generators build base-rule weights twice (0 / `size'`),
neutral when weight ignores size (all built-ins do); backup bak/DeriveConstrainedProducer.lean.pre-basesize.
Tried caps at `baseWeight*(40+8*size)+1` ("bs1"): NO GAIN — getTag in scope 30.5→26.4, x.a reads 2.9→1.4,
attrprobe sz4 84→89%. Higher weight at larger sizes ends scope bodies early (scope nodes 2549→2255,
attr-typed slots 109→56). Confirms limiter = exact-type slots in scope, not the choice at a slot.
