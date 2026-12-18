---
name: relational-soundness-proof
description: "Soundness of relational HasType vs functional typeOf (TypeOfLeanSound.lean) — COMPLETE, 0 sorries, axiom-clean (tip e9986e6). Golf/lint pass remains."
---

`CedarGen/Relational/TypeOfLeanSound.lean` (ns `CedarGen.Relational.Lean`), branch `relational-typeof`. `hasType_sound : WfTypeEnv env → HasType x c env ty cout → ∃ tx c', typeOf x c env = .ok (tx,c') ∧ tx.typeOf = ty ∧ CapsEquiv cout c'`.

**STATUS: COMPLETE. 0 sorries. Builds green (`lake build CedarGen.Relational.TypeOfLeanSound`, 144 jobs). `lean_verify` → axioms {propext, Classical.choice, Quot.sound} only (NO sorryAx).** Survived TWO spec relaxations, still 0 sorries: (1) operand caps `[]`→arbitrary `oc<N>` + arbitrary untaken ite branches (3fd7edc); (2) 7 ext-method first-arg `[]`-pins the regex missed → `oc96..oc102` (20023fe). Tip now 20023fe. Golf/lint pass still pending.

**COMPLETENESS (in progress, separate files):** `TypeOfLeanComplete.lean` (`typeOf_complete`: converse, on WfTypeEnv+WfExpr) + `TypeOfLeanCapsCongr.lean` (`hasType_capsCongr`: input-cap congruence, needed for and/ite cases since typeOf types the 2nd branch at `c∪c₁` but the spec's CapMerge witness is `c++c₁` — only CapsEquiv, not eq: proved `CapMerge c₁ c₂ (c₁∪c₂)` is FALSE). Key: ext/non-bool exprs always have EMPTY output caps in typeOf (caps only from `has`→bool; ite propagates but intersects the empty else-branch), so the ext `[]`-pins were harmless — relaxed only for uniformity. capsCongr helpers: capMerge_append'/capAttrMem_congr(via capAttrMem_iff)/capTagMem_congr/hasAttrInRecord_congr/getAttrInRecord_congr'.

**KEY PIECES (all committed):**
- `lub_tyWf` (94fd3c7): lub? preserves the TyWf record-canonicity invariant. 12-case `lub?.induct`.
- TyWf helpers (3d04533): `sortedBy_map_nodup`, `tyWf_record_find`, `foldlM_lub_tyWf`, schema extractors `wfEntitiesGo_mem_{attrs,tags}_tyWf`/`requestFromAction_ctx_mem`/`wfActionsGo_mem_ctx_wf` → `wfTypeEnv_{context,attrs?,tags?}_tyWf`.
- per-typeOf-helper TyWf lemmas (c64132f): typeOfLit/Var/UnaryApp/HasAttr/And/Or/Call/Constructor + typeOfEq/HasTag_bool/ifLubThenBool_bool/GetTag/getAttrInRecord/BinaryApp/If/Set.
- **`typeOf_tyWf`** (ed071b8): `WfTypeEnv env → typeOf x c env = .ok (tx,c') → TyWf tx.typeOf`, 12-case `typeOf.induct`; set/record via `mapM_forall_tyWf`/`mapM₂_record_forall_tyWf` + `Map.make` canonicity (`toList_make_eq_canonicalize`+`canonicalize_sortedBy`+`mem_make_mem_list`). Record case IH is `sizeOf`-guarded → convert via `List.sizeOf_lt_of_mem`.
- attr cases (8524f35): getAttr/hasAttr record+entity. Record-receiver: `typeOf_tyWf` on receiver → TyWf record → keys Nodup → `mapContains_find?_nodup` matches `MapContains` witness. Entity-receiver: `mapContainsAttrs_attrs?`+`wfTypeEnv_attrs?_tyWf`. `capAttrMem_iff` added.
- record literal + HasTypeRecord.nil/cons + mem-action-set Tt/Ff (75413e1, e3a17be, e9986e6).

**HARD-WON LEAN GOTCHAS (reuse these):**
- **Two `KeyAbove`s**: `Schema.KeyAbove` (Schema.lean, threads `WfAttrs`) vs `CedarGen.Relational.Lean.KeyAbove` (TypeOfLean.lean, threads `HasTypeRecord`). Use the UNQUALIFIED one for HasTypeRecord/motive_3; `Schema.KeyAbove` only for `wfAttrs_keys`.
- **HasTypeList & HasTypeRecord share `.rec` tags `nil`/`cons`** → cannot name the 2nd inductive's in `induction ... with` (duplicate/`nil_1` invalid). Handle HasTypeRecord.nil/cons in a trailing `| _ =>` catch-all via `first | <nil> | <cons>`. In that catch-all the record-cons IHs are **goal ANTECEDENTS** (`intro ihHT ihR hwf`), while the 11 data/premise binders are context inaccessibles (`rename_i lb a x axs c env ty atyList hka hHT hHTR`). Use `lean_goal` at the sorry to read exact binder count/order.
- monadic `some >>= f` reduces via `Option.bind_some_fun` (NOT `Option.some_bind`, unknown); mapM binds: `simp only [Option.bind_some_fun, Option.pure_def, Option.some.injEq]`.
- `simp only [f]` leaves an internal matcher for `do`-blocks that `split`/`Option.bind_eq_some` can't crack → `cases h : e; rw [h]; simp only [Option.bind_some_fun,…]`.
- functional-induction quirk: user-supplied aux-motive premises AUTO-introduced (`rename_i`), primary-motive needs manual `intro`. WfTypeEnv threaded through all motives is auto-intro'd → `rename_i hwf`.
- `cases` on constructors with only-in-premise vars: grab by TYPE with `have h := ‹T›` (hole for value) when binder position is uncertain (used for `HasAttrInRecord.found_in_caps`).
- shadowed `let ok := ok ∘ …` reduces with `simp only [ok, Except.bind_ok, TypedExpr.typeOf]`; `∘`/if-conditions need full `simp`.
- record-construction type goal: don't `simp [TypedExpr.typeOf]` (over-unfolds inner `p.2.typeOf`) — use `show CedarType.record (Map.make …) = …; rw [hmap, hmake]`.

**PROCESS:** read `Build completed successfully`/`REAL_LAKE_EXIT=0` from the LOG (echo-exit masks lake). `lean_run_code` import of TypeOfLeanSound goes STALE after edits (persistent) — dev extractor-free lemmas there, but verify anything depending on new defs via file + scoped `lake build`. Use `lean_goal` to read case contexts. Do NOT full-project build (variant generators). See [[functional-to-relational-pitfalls]].
