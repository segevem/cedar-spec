---
name: inference-totality-path-fix
description: "HasType inference mode (expr known) made TOTAL by receiver-recursive ReachExpr.step + getAttrPath via ReachExpr, dropping 2 id devices; worktree ~/pr-stack/cedar-path (2026-12-15)"
---

2026-12-15. Roots of non-total HasType[5,6] (inference) found with fundep5 Specimen explain
(`SPECIMEN_EXPLAIN_INF=. SPECIMEN_NO_KNOWNINF=1`, the second disables the knownInfinite re-derive
that otherwise produces misleading fallback schedules):
1. getAttrPath / ReachExpr.chain had an existential base `b` (not a syntactic subterm) chosen by
   AttrPath/AttrPathTo walking outward on a growing `.getAttr x b` → selfTerminates=false and fs generated.
2. `id` devices `axs ⇝ˢᵒʳᵗ id axs'` (PathBase.record) and `id fs₂`/`id fs₃` (PathBase.iteAnyBool)
   forced generation-direction producers in every mode.
Everything else (UsesHole, HasPathStart, RecordTypeOf, ExtCall, List, Lub choices) was knock-on.
Schema-lookup fundeps (mapContains/mapContainsAttrs/hasTagSchema unique, Nodup side hyp) fixed hasAttrEntityNotFound.

Fix in copy worktree ~/pr-stack/cedar-path (copied from cedar-recv incl. uncommitted gap fixes):
`ReachExpr.step : ReachExpr x … fs₁ ob → GetRecordAttr fs₁ x a c ty fs → ReachExpr (.getAttr x a) … fs []`,
`getAttrPath : ReachExpr x … fs ob → c ⊢ᵍᵉᵗ (x : .mk fs) a : ty → …`, ids removed (no pins yet).
Result: whole HasType block incl. HasType[5,6], HasType[6], UsesHole, PathBase, ReachExpr = total
(well-founded). Runner ~/sv3/tmp/inv/run_with_path.sh. Benches EG_p_new/EG_p_old in ~/sv3/tmp/inv/fd
(gen speed new vs old, inferTotal vs sized vs typeOf). Related [[fundep-prototype]], [[recvpath-experiment]].

Bench results (2026-12-15, interpreted, 156 exprs/size from FdA gen, cached derive modules
~/sv3/tmp/inv/fd/mods_{new,old}/EGBenchDerive.olean via build_mod.sh; benches run_bench_interp.sh in seconds):
total worker (TotalFor.run) at ListM/AnyM = 156/156 ok at sz 8/12/16, agrees with typeOf, never 2 types
(54–67% have >1 caps solution); AnyM 1.1/3.5/2.3 s vs sized 0.1/0.23/0.45 s (sized ok 134/111/81).
PITFALL: running TotalFor.run at the generator monad G (ExceptT/OptionT IO) is NOT complete — backtrack
commits to one branch, so continuation failure can't retry (gave false "refuted 30/38/51"). Use ListM/AnyM.
Total enumerator schedule for hasTagAnyBool enumerates (ety,ty) from HasTagSchema before typing x₁
(no fundep rewrite in enumerator modes) → wasted search. Gen new vs old: similar speed (8.4 vs 6.7 s at sz16),
~30% fewer getAttr nodes (no pins yet).

Option B / sharing (2026-12-15, Specimen ~/pr-stack/specimen-fundep6, UNCOMMITTED): options
`specimen.totalShare` (Tree.bind: rules with same first SuchThat share it) and `specimen.totalOnce`
(enum SuchThat whose outputs a fundep determines → `Specimen.Total.once` = single backtrack branch of
weight `onceWeight`=7919; law `holds_once`; registry `totalOnceWorkers` IO.Ref set in blockCmds).
Both derive on Cedar with 0 errors, HasType block total. Only HasType[5,6] gets once (fundep [2,3,4]→[5,6]).
Test monad SelM (lazy DFS stream, commit at once) in ~/sv3/tmp/inv/fd/selM.lean.inc; bench EGB_once.lean
(mods_fd6 base / mods_fd6s share / mods_fd6o once). Results: all 156/156 complete, agree w/ typeOf.
SelM totals base→once: 3.5→1.1 s, 1.8→1.4 s, 6.9→5.0 s (sz 8/12/16); medians −5–12%; share ≈ no effect
(few rules share a first search). SelM vs ListM timing not comparable (SelM interpreted, ListM bind native).
Soundness of once still needs deep CapsEquiv uniqueness + congruence lemmas (fundep lemmas sorry).

Fundep proofs (2026-12-15): ~/sv3/tmp/inv/fd/lemmas/FdLemmas.lean (imports only Typing; compile with
run_with_path.sh, 4 s) — 34 theorems, 0 sorry: lub family, AllLub, EraseCaps, CapMerge (mem-equiv),
map lookups (need KeysNodup), HasTagSchema, AttrTypeIs, RequestVarType/Step, Get/HasAttrInRecord,
Get/HasAttrOn (need LookupsNodup env ty), FieldReach/GetRecordAttr/AttrsReach (b and fs unique, ty free).
Lean 4.36 gotcha: uniform leading indices get promoted to params → cases/induction alts take no names for them.
FINDING: hasType_ty_unique as declared (∀ c) is FALSE — getAttrCap/getTagCap read the type from the
capability (c=[(x, attrT a .int [])] with x.a : string gives .int and .string). True only for sound caps
(those built by derivations from []); block lemmas need a caps-soundness hypothesis + output invariant ≈
porting TypingSoundness (1.6k lines, old relation) to the TCaps/path relation. Also ExtHasAttrChain needs deep
CapsEquiv (foundNotKnown records S = EraseCaps c, order-dependent).

getAttr breakdown (EGB_ga_{old,new}.log, 156 exprs/size): both relations read almost only REQUIRED attrs of
record literals / ite-of-records (old sz16: 77 lit + 75 ite of 196); the new-relation drop is in record-lit
(77→59, 67→39), chains (10→4) and entity-req (13→0 at 16) → PathBase.record pin, not optional reads.
Optional reads ≈0 in BOTH (entity opt 1–4, record opt 0) → andHasAttrUse/iteHasAttrUse is a new-coverage win.
PolicyGen+FdC combined module: ~/sv3/tmp/inv/fd/mods_pg (build_mod NOCC), gentime bench PGB_gentime.lean.
