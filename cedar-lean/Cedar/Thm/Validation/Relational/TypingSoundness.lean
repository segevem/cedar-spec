/-
 Copyright Cedar Contributors

 Licensed under the Apache License, Version 2.0 (the "License");
 you may not use this file except in compliance with the License.
 You may obtain a copy of the License at

      https://www.apache.org/licenses/LICENSE-2.0

 Unless required by applicable law or agreed to in writing, software
 distributed under the License is distributed on an "AS IS" BASIS,
 WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 See the License for the specific language governing permissions and
 limitations under the License.
-/

module

public import Cedar.Thm.Validation.Relational.Lemmas
public import Cedar.Thm.Validation.Typechecker.LUB
public import Cedar.Validation.Relational.Assumptions
import Batteries.Data.List.Lemmas
import all Cedar.Data.List
import all Cedar.Data.Map
import all Cedar.Data.Set
import all Cedar.Spec.Entities
import all Cedar.Spec.Policy
import all Cedar.Spec.Value
import all Cedar.Validation.Subtyping
import all Cedar.Validation.Typechecker
import all Cedar.Validation.TypedExpr
import all Cedar.Validation.Types
import all Cedar.Validation.Validator

/-! # Soundness of the relational typing spec

Every `HasType` derivation is a successful run of `typeOf` (`hasType_sound`), with the output
capabilities equal up to `CapsEquiv`. -/

@[expose] public section

namespace Cedar.Validation.Relational

open Cedar.Spec
open Cedar.Data
open Cedar.Validation

/-! ## `EnvAssumptions` read through lookups -/

theorem entitySchemaWf_iff {env : TypeEnv} {l : List (EntityType × EntitySchemaEntry)} :
    EntitySchemaWf env l ↔ ∀ p ∈ l, TyWf (.record p.2.attrs) ∧ TypeValid env (.record p.2.attrs) ∧
      TagsWf env p.2.tags? :=
  list_rel_iff_forall .nil fun (_, _) _ =>
    ⟨fun (.cons _ _ _ ha hv ht hl) => ⟨⟨ha, hv, ht⟩, hl⟩,
      fun ⟨⟨ha, hv, ht⟩, hl⟩ => .cons _ _ _ ha hv ht hl⟩

theorem find?_eq_some_of_mem_nodup {α β} [BEq α] [LawfulBEq α] {l : List (α × β)} {k : α} {v : β}
    (hnd : (l.map Prod.fst).Nodup) (hm : (k, v) ∈ l) :
    (Map.mk l).find? k = some v := by
  simp only [Map.find?, Map.toList]
  induction l with
  | nil => exact nomatch hm
  | cons p l ih =>
    obtain ⟨k', v'⟩ := p
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.1 hm with h | h
    · cases h; simp
    · have hne : k' ≠ k := fun he => hnd.1 ⟨(k, v), h, he ▸ rfl⟩
      have hb : (k' == k) = false := beq_false_of_ne hne
      simp only [List.find?_cons, hb]
      exact ih hnd.2 h

theorem entitySchemaWf_of_find? {env : TypeEnv} {ets : EntitySchema} {ety : EntityType}
    {e : EntitySchemaEntry} (h : EntitySchemaWf env ets.toList) (hf : ets.find? ety = some e) :
    TyWf (.record e.attrs) ∧ TypeValid env (.record e.attrs) ∧ TagsWf env e.tags? :=
  entitySchemaWf_iff.1 h (ety, e) (Map.find?_mem_toList hf)

private theorem EnvAssumptions.attrs_wf {env : TypeEnv} (hwf : EnvAssumptions env) {ety rty}
    (h : EntitySchema.attrs? env.ets ety = some rty) :
    TyWf (.record rty) ∧ TypeValid env (.record rty) := by
  simp only [EntitySchema.attrs?, Option.map_eq_some_iff] at h
  obtain ⟨e, hf, rfl⟩ := h
  exact (entitySchemaWf_of_find? hwf.ets_wf hf).imp_right And.left

private theorem EnvAssumptions.tags_wf {env : TypeEnv} (hwf : EnvAssumptions env) {ety ty}
    (h : EntitySchema.tags? env.ets ety = some (some ty)) : TyWf ty ∧ TypeValid env ty := by
  simp only [EntitySchema.tags?, Option.map_eq_some_iff] at h
  obtain ⟨e, hf, ht⟩ := h
  have h3 := (entitySchemaWf_of_find? hwf.ets_wf hf).2.2
  rw [ht] at h3
  cases h3 with | some _ h h' => exact ⟨h, h'⟩

theorem EnvAssumptions.attrs_tyWf {env : TypeEnv} (hwf : EnvAssumptions env) {ety rty}
    (h : EntitySchema.attrs? env.ets ety = some rty) : TyWf (.record rty) :=
  (hwf.attrs_wf h).1

theorem EnvAssumptions.attrs_typeValid {env : TypeEnv} (hwf : EnvAssumptions env) {ety rty}
    (h : EntitySchema.attrs? env.ets ety = some rty) : TypeValid env (.record rty) :=
  (hwf.attrs_wf h).2

theorem EnvAssumptions.tags_tyWf {env : TypeEnv} (hwf : EnvAssumptions env) {ety ty}
    (h : EntitySchema.tags? env.ets ety = some (some ty)) : TyWf ty :=
  (hwf.tags_wf h).1

theorem EnvAssumptions.tags_typeValid {env : TypeEnv} (hwf : EnvAssumptions env) {ety ty}
    (h : EntitySchema.tags? env.ets ety = some (some ty)) : TypeValid env ty :=
  (hwf.tags_wf h).2

/-- `EnvAssumptions` from its properties read through `attrs?` and `tags?` lookups. -/
theorem EnvAssumptions.ofLookups {env : TypeEnv}
    (ets_keys_nodup : (env.ets.toList.map Prod.fst).Nodup)
    (acts_keys_nodup : (env.acts.toList.map Prod.fst).Nodup)
    (attrs_tyWf : ∀ {ety rty}, EntitySchema.attrs? env.ets ety = some rty → TyWf (.record rty))
    (tags_tyWf : ∀ {ety ty}, EntitySchema.tags? env.ets ety = some (some ty) → TyWf ty)
    (context_tyWf : TyWf (.record env.reqty.context))
    (attrs_typeValid :
      ∀ {ety rty}, EntitySchema.attrs? env.ets ety = some rty → TypeValid env (.record rty))
    (tags_typeValid :
      ∀ {ety ty}, EntitySchema.tags? env.ets ety = some (some ty) → TypeValid env ty)
    (reqty_valid :
      ValidEntityType env.reqty.principal env.ets env.acts ∧
      ValidEntityType env.reqty.resource env.ets env.acts ∧
      ValidEntityType env.reqty.action.ty env.ets env.acts ∧
      TypeValid env (.record env.reqty.context)) :
    EnvAssumptions env where
  ets_keys_nodup := ets_keys_nodup
  acts_keys_nodup := acts_keys_nodup
  ets_wf := by
    refine entitySchemaWf_iff.2 fun ⟨ety, e⟩ hm => ?_
    have hf : env.ets.find? ety = some e := find?_eq_some_of_mem_nodup ets_keys_nodup hm
    have ha : EntitySchema.attrs? env.ets ety = some e.attrs := by
      simp only [EntitySchema.attrs?, hf, Option.map_some]
    refine ⟨attrs_tyWf ha, attrs_typeValid ha, ?_⟩
    cases ht : e.tags? with
    | none => exact .none
    | some ty =>
      have htg : EntitySchema.tags? env.ets ety = some (some ty) := by
        simp only [EntitySchema.tags?, hf, Option.map_some, ht]
      exact .some ty (tags_tyWf htg) (tags_typeValid htg)
  context_tyWf := context_tyWf
  reqty_valid := reqty_valid

/-! ## Foundational lemmas about the auxiliary relations

These are self-contained (no induction over `HasType`) and establish that each
structural relation faithfully mirrors the function it replaces. -/

/-- `PrimNeq` faithfully witnesses primitive disequality. -/
theorem primNeq_ne {p₁ p₂ : Prim} (h : PrimNeq p₁ p₂) : p₁ ≠ p₂ := by
  cases h <;> simp_all

/-- `BoolTypeNeq` faithfully witnesses `BoolType` disequality. -/
theorem boolTypeNeq_ne {b₁ b₂ : BoolType} (h : BoolTypeNeq b₁ b₂) : b₁ ≠ b₂ := by
  cases h <;> simp

/-- Membership in `capIntersect` is membership in both operands, up to erasure. -/
theorem capIntersect_mem (c₁ c₂ : TCaps) (k : Expr × Key) :
    k ∈ eraseCaps (capIntersect c₁ c₂) ↔ k ∈ eraseCaps c₁ ∧ k ∈ eraseCaps c₂ := by
  obtain ⟨ke, kk⟩ := k
  simp only [eraseCaps, capIntersect, List.mem_map, List.mem_filter, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq, Prod.exists, Prod.mk.injEq, TKey.sameKey]
  grind

/-- `capIntersect` is set-equivalent to the functional `∩`. -/
theorem capIntersect_capsEquiv_inter (c₁ c₂ : TCaps) :
    CapsEquiv (eraseCaps (capIntersect c₁ c₂)) (eraseCaps c₁ ∩ eraseCaps c₂) := by
  intro k
  rw [capIntersect_mem c₁ c₂ k, List.mem_inter_iff]

/-- `SetContains` is exactly list membership on the underlying elements. -/
theorem setContains_mem {α} [BEq α] {x : α} {s : Set α} (h : SetContains x s) :
    x ∈ s.elts := by
  induction h with
  | here => simp [Set.elts]
  | there _ _ _ ih => simp only [Set.elts] at *; exact List.mem_cons_of_mem _ ih

/-! ## Structural map/set membership ↔ lookup

`MapContains`/`SetContains` mirror `Map.find?`/`Set.contains`. The `find?`
direction needs the map to have distinct keys, which `EnvAssumptions` supplies. -/

/-- `MapContains` implies the pair is in the underlying list (well-formedness free). -/
theorem mapContains_mem {α β : Type} [DecidableEq α] {k : α} {v : β} {m : Map α β}
    (h : MapContains k v m) : (k, v) ∈ m.toList := by
  induction h with
  | here => simp [Map.toList]
  | there _ _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

/-- With duplicate-free keys, list membership rebuilds a `MapContains` witness. -/
theorem mem_toList_mapContains {α β : Type} [DecidableEq α] {k : α} {v : β} {m : Map α β}
    (hnd : (m.toList.map Prod.fst).Nodup) (h : (k, v) ∈ m.toList) : MapContains k v m := by
  obtain ⟨l⟩ := m
  simp only [Map.toList] at h hnd
  induction l with
  | nil => simp at h
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp h with heq | hmem
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact MapContains.here _ _ _
    · exact MapContains.there _ _ _ _ _ (fun hk => hnd.1 ⟨(k, v), hmem, hk⟩) (ih hnd.2 hmem)

/-- `MapContains` is the first binding, as `find?` finds it. -/
theorem mapContains_find? {α β : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    {k : α} {v : β} {m : Map α β} (h : MapContains k v m) : m.find? k = some v := by
  induction h with
  | here rest => simp [Map.find?, Map.toList]
  | there k' v' rest hne _ ih =>
    have hb : (k' == k) = false := beq_false_of_ne (Ne.symm hne)
    simpa only [Map.find?, Map.toList, List.find?_cons, hb] using ih

/-- Converse of `mapContains_find?`. -/
theorem find?_mapContains {α β : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    {k : α} {v : β} {m : Map α β} (h : m.find? k = some v) : MapContains k v m := by
  obtain ⟨l⟩ := m
  simp only [Map.find?, Map.toList] at h
  induction l with
  | nil => simp at h
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    by_cases hk : k' == k
    · have := beq_iff_eq.mp hk
      subst this
      simp only [List.find?_cons, hk, Option.some.injEq] at h
      subst h
      exact .here _ _ _
    · simp only [List.find?_cons, hk] at h
      exact .there _ _ _ _ _ (fun e => hk (by simp [e])) (ih h)

/-- `MapNotContainsKey` mirrors `find? = none`. -/
theorem mapNotContainsKey_find? {α β : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    {k : α} {m : Map α β} (h : MapNotContainsKey k m) : m.find? k = none := by
  induction h with
  | empty => simp [Map.find?, Map.toList]
  | skip k' v' rest hne hrec ih =>
    have : (k' == k) = false := by rw [beq_eq_false_iff_ne]; exact fun heq => hne heq.symm
    simp only [Map.find?, Map.toList, List.find?_cons, this] at ih ⊢
    exact ih

/-- Converse of `setContains_mem`. -/
theorem mem_elts_setContains {α} {x : α} {s : Set α} (h : x ∈ s.elts) : SetContains x s := by
  obtain ⟨l⟩ := s
  simp only [Set.elts] at h
  induction l with
  | nil => simp at h
  | cons hd tl ih =>
    rcases List.mem_cons.mp h with rfl | hmem
    · exact SetContains.here _ _
    · exact SetContains.there _ _ _ (ih hmem)

/-- `SetContains` mirrors `Set.contains`. -/
theorem setContains_iff_contains {α} [DecidableEq α] {x : α} {s : Set α} :
    SetContains x s ↔ s.contains x = true := by
  constructor
  · intro h; simp only [Set.contains, List.elem_eq_mem, decide_eq_true_eq]; exact setContains_mem h
  · intro h; simp only [Set.contains, List.elem_eq_mem, decide_eq_true_eq] at h
    exact mem_elts_setContains h

/-! ## Least-upper-bound soundness

`Lub` mirrors `⊔`/`lub?`.  Mutual with `LubRecord`/`LubQualified`. -/

mutual

theorem lub_sound {t₁ t₂ t : CedarType} (h : Lub t₁ t₂ t) : (t₁ ⊔ t₂) = some t := by
  cases h with
  | boolSame b => simp [lub?, lubBool]
  | boolDiff b₁ b₂ hne => simp [lub?, lubBool, ite_eq_right (boolTypeNeq_ne hne)]
  | int => simp [lub?]
  | string => simp [lub?]
  | entity ety => simp [lub?]
  | ext xty => simp [lub?]
  | set s₁ s₂ s hs => simp [lub?, lub_sound hs]
  | record r₁ r₂ r hr => simp [lub?, lubRecord_sound hr]

theorem lubQualified_sound {q₁ q₂ q : QualifiedType} (h : LubQualified q₁ q₂ q) :
    lubQualifiedType q₁ q₂ = some q := by
  cases h with
  | optional t₁ t₂ t ht => simp [lubQualifiedType, lub_sound ht]
  | required t₁ t₂ t ht => simp [lubQualifiedType, lub_sound ht]

theorem lubRecord_sound {r₁ r₂ r : List (Attr × QualifiedType)} (h : LubRecord r₁ r₂ r) :
    lubRecordType r₁ r₂ = some r := by
  cases h with
  | nil => simp [lubRecordType]
  | cons k v₁ v₂ v a b c hq hr => simp [lubRecordType, lubQualified_sound hq, lubRecord_sound hr]

end

/-! ## `typeOf` capability congruence -/

/-- `hasAttrInRecord` reads capabilities only via `(x, .attr a) ∈ c`, so
    `≈`-equivalent capabilities give an identical result. -/
theorem hasAttrInRecord_capsEquiv {rty : RecordType} {x : Expr} {a : Attr}
    {c₁ c₂ : Capabilities} {b : Bool} (h : CapsEquiv c₁ c₂) :
    hasAttrInRecord rty x a c₁ b = hasAttrInRecord rty x a c₂ b := by
  unfold hasAttrInRecord
  simp only [h (x, .attr a)]

/-- `getAttrInRecord` reads capabilities only via `(x, .attr a) ∈ c`. -/
theorem getAttrInRecord_capsEquiv {ty : CedarType} {rty : RecordType} {x : Expr} {a : Attr}
    {c₁ c₂ : Capabilities} (h : CapsEquiv c₁ c₂) :
    getAttrInRecord ty rty x a c₁ = getAttrInRecord ty rty x a c₂ := by
  unfold getAttrInRecord
  simp only [h (x, .attr a)]

/-- `typeOfHasTag` reads capabilities only via `(x, .tag t) ∈ c`. -/
theorem typeOfHasTag_capsEquiv {ety : EntityType} {x t : Expr}
    {c₁ c₂ : Capabilities} {env : TypeEnv} (h : CapsEquiv c₁ c₂) :
    typeOfHasTag ety x t c₁ env = typeOfHasTag ety x t c₂ env := by
  unfold typeOfHasTag
  simp only [h (x, .tag t)]

/-- `typeOfGetTag` reads capabilities only via `(x, .tag t) ∈ c`. -/
theorem typeOfGetTag_capsEquiv {ety : EntityType} {x t : Expr}
    {c₁ c₂ : Capabilities} {env : TypeEnv} (h : CapsEquiv c₁ c₂) :
    typeOfGetTag ety x t c₁ env = typeOfGetTag ety x t c₂ env := by
  unfold typeOfGetTag
  simp only [h (x, .tag t)]

theorem typeOfBinaryApp_capsEquiv {op : BinaryOp} {ty₁ ty₂ : TypedExpr} {x₁ x₂ : Expr}
    {c₁ c₂ : Capabilities} {env : TypeEnv} (h : CapsEquiv c₁ c₂) :
    typeOfBinaryApp op ty₁ ty₂ x₁ x₂ c₁ env = typeOfBinaryApp op ty₁ ty₂ x₁ x₂ c₂ env := by
  unfold typeOfBinaryApp
  simp only [typeOfHasTag_capsEquiv h, typeOfGetTag_capsEquiv h]

theorem typeOfHasAttr_capsEquiv {ty : TypedExpr} {x : Expr} {a : Attr}
    {c₁ c₂ : Capabilities} {env : TypeEnv} (h : CapsEquiv c₁ c₂) :
    typeOfHasAttr ty x a c₁ env = typeOfHasAttr ty x a c₂ env := by
  unfold typeOfHasAttr
  simp only [hasAttrInRecord_capsEquiv h]

theorem typeOfGetAttr_capsEquiv {ty : TypedExpr} {x : Expr} {a : Attr}
    {c₁ c₂ : Capabilities} {env : TypeEnv} (h : CapsEquiv c₁ c₂) :
    typeOfGetAttr ty x a c₁ env = typeOfGetAttr ty x a c₂ env := by
  unfold typeOfGetAttr
  simp only [getAttrInRecord_capsEquiv h]

/-- The extended-`has` chain reads capabilities only through `typeOfHasAttr` and
    `typeOfGetAttr`, so its result is unchanged under `≈`-equivalent capabilities. -/
theorem typeOfExtHasAttr_capsEquiv {ty : TypedExpr} {x : Expr} {attrs : List Attr}
    {c₁ c₂ : Capabilities} {env : TypeEnv} (h : CapsEquiv c₁ c₂) :
    typeOfExtHasAttr ty x attrs c₁ env = typeOfExtHasAttr ty x attrs c₂ env := by
  induction attrs generalizing ty x c₁ c₂ with
  | nil => simp only [typeOfExtHasAttr]
  | cons a rest ih =>
    cases rest with
    | nil => simp only [typeOfExtHasAttr, typeOfHasAttr_capsEquiv h]
    | cons b rest' =>
      simp only [typeOfExtHasAttr, typeOfHasAttr_capsEquiv h]
      cases hhas : typeOfHasAttr ty x a c₂ env with
      | error e => rfl
      | ok r =>
        obtain ⟨tyHas, ci⟩ := r
        have hu : CapsEquiv (c₁ ∪ ci) (c₂ ∪ ci) := CapsEquiv.union h (CapsEquiv.refl ci)
        simp only [Except.bind_ok, typeOfGetAttr_capsEquiv hu, ih hu]

/-- `mapM` keeps a success when each element's success carries over from `f` to `g`. -/
private theorem mapM_ok_of_forall {α β ε} {f g : α → Except ε β} {xs : List α} {ys : List β}
    (hfg : ∀ x ∈ xs, ∀ {y}, f x = .ok y → g x = .ok y) (h : xs.mapM f = .ok ys) :
    xs.mapM g = .ok ys := by
  rw [List.mapM_ok_iff_forall₂] at h ⊢
  induction h with
  | nil => exact .nil
  | cons hr _ ih =>
    exact .cons (hfg _ List.mem_cons_self hr) (ih fun x hx => hfg x (List.mem_cons_of_mem _ hx))

/-- Capability-congruence for a `mapM` of `justType ∘ typeOf` (the `set`/`call`
    element pass): given per-element congruence, a successful run under `c₁`
    reruns identically under `≈`-equivalent `c₂`. -/
theorem typeOfList_capsEquiv {xs : List Expr} {c₁ c₂ : Capabilities} {env : TypeEnv}
    (ih : ∀ x ∈ xs, ∀ {tx : TypedExpr} {o : Capabilities}, typeOf x c₁ env = .ok (tx, o) →
            ∃ o', typeOf x c₂ env = .ok (tx, o') ∧ CapsEquiv o o') :
    ∀ {tys : List TypedExpr}, xs.mapM (fun x => justType (typeOf x c₁ env)) = .ok tys →
             xs.mapM (fun x => justType (typeOf x c₂ env)) = .ok tys := by
  refine mapM_ok_of_forall fun x hx t hj => ?_
  obtain ⟨⟨t, o⟩, hx1, rfl⟩ := except_map_eq_ok.mp hj
  obtain ⟨o', hx2, _⟩ := ih x hx hx1
  exact except_map_eq_ok.mpr ⟨_, hx2, rfl⟩

/-- Capability-congruence for the `record` element pass (`mapM₂`). -/
theorem typeOfRecordList_capsEquiv {axs : List (Attr × Expr)} {c₁ c₂ : Capabilities} {env : TypeEnv}
    (ih : ∀ ax ∈ axs, ∀ {tx : TypedExpr} {o : Capabilities}, typeOf ax.2 c₁ env = .ok (tx, o) →
            ∃ o', typeOf ax.2 c₂ env = .ok (tx, o') ∧ CapsEquiv o o') :
    ∀ {atys : List (Attr × TypedExpr)},
      axs.mapM (fun ax => (typeOf ax.2 c₁ env).map (fun r => (ax.1, r.1))) = .ok atys →
      axs.mapM (fun ax => (typeOf ax.2 c₂ env).map (fun r => (ax.1, r.1))) = .ok atys := by
  refine mapM_ok_of_forall fun ax hx t hj => ?_
  obtain ⟨⟨t, o⟩, hx1, rfl⟩ := except_map_eq_ok.mp hj
  obtain ⟨o', hx2, _⟩ := ih ax hx hx1
  exact except_map_eq_ok.mpr ⟨_, hx2, rfl⟩

/-- An `ok` result carries over to `≈`-equivalent output capabilities. -/
private theorem ok_capsEquiv {tx tx' : TypedExpr} {c c' o : Capabilities}
    (h : (ok tx c : ResultType) = .ok (tx', o)) (hc : CapsEquiv c c') :
    ∃ o', (ok tx c' : ResultType) = .ok (tx', o') ∧ CapsEquiv o o' := by
  obtain ⟨rfl, rfl⟩ := ok_inj h
  exact ⟨_, rfl, hc⟩

/-- A `do` step whose output capabilities the continuation ignores can be replaced by one
    producing the same typed expression. -/
private theorem bind_fst_ok {α} {r₁ r₂ : ResultType}
    {f₁ f₂ : TypedExpr × Capabilities → Except TypeError α} {v : α} (h : r₁ >>= f₁ = .ok v)
    (hr : ∀ {tx o}, r₁ = .ok (tx, o) → ∃ o', r₂ = .ok (tx, o') ∧ CapsEquiv o o')
    (hf : ∀ {tx o o'}, f₁ (tx, o) = .ok v → f₂ (tx, o') = .ok v) : r₂ >>= f₂ = .ok v := by
  obtain ⟨⟨tx, o⟩, h₁, h⟩ := do_eq_ok.mp h
  obtain ⟨o', h₂, _⟩ := hr h₁
  simp only [h₂, Except.bind_ok]
  exact hf h

theorem typeOf_capsEquiv {x : Expr} {c₁ c₂ : Capabilities} {env : TypeEnv}
    {tx : TypedExpr} {o₁ : Capabilities}
    (h : CapsEquiv c₁ c₂) (h1 : typeOf x c₁ env = .ok (tx, o₁)) :
    ∃ o₂, typeOf x c₂ env = .ok (tx, o₂) ∧ CapsEquiv o₁ o₂ := by
  induction x, c₁ using typeOf.induct generalizing c₂ tx o₁ with
  -- lit, var: `typeOfLit` and `typeOfVar` ignore capabilities
  | case1 | case2 =>
    simp only [typeOf] at h1 ⊢
    exact ⟨o₁, h1, .refl _⟩
  -- ite: the then-branch runs under `c ∪ c₁`; the outputs combine via `∪`/`∩`
  | case3 c x₁ x₂ x₃ ihA ihB ihC =>
    simp only [typeOf] at h1 ⊢
    obtain ⟨⟨ty₁, cc₁⟩, hx1, h1⟩ := do_eq_ok.mp h1
    obtain ⟨cc₁', hx1', hcc1⟩ := ihA h hx1
    have hu : CapsEquiv (c ∪ cc₁) (c₂ ∪ cc₁') := .union h hcc1
    simp only [hx1', Except.bind_ok, typeOfIf] at h1 ⊢
    split at h1
    next => -- condition : .bool .tt
      obtain ⟨⟨ty₂, c2⟩, hx2, h1⟩ := do_eq_ok.mp h1
      obtain ⟨c2', hx2', hc2⟩ := ihB cc₁ hu hx2
      simp only [hx2', Except.bind_ok] at h1 ⊢
      exact ok_capsEquiv h1 (.union hcc1 hc2)
    next => -- condition : .bool .ff
      obtain ⟨⟨ty₃, c3⟩, hx3, h1⟩ := do_eq_ok.mp h1
      obtain ⟨c3', hx3', hc3⟩ := ihC h hx3
      simp only [hx3', Except.bind_ok] at h1 ⊢
      exact ok_capsEquiv h1 hc3
    next => -- condition : .bool .anyBool
      obtain ⟨⟨ty₂, c2⟩, hx2, h1⟩ := do_eq_ok.mp h1
      obtain ⟨⟨ty₃, c3⟩, hx3, h1⟩ := do_eq_ok.mp h1
      obtain ⟨c2', hx2', hc2⟩ := ihB cc₁ hu hx2
      obtain ⟨c3', hx3', hc3⟩ := ihC h hx3
      simp only [hx2', hx3', Except.bind_ok] at h1 ⊢
      split at h1
      next => exact ok_capsEquiv h1 (.inter (.union hcc1 hc2) hc3)
      next => simp [err] at h1
    next => simp [err] at h1 -- condition : non-boolean
  -- and: the second operand runs under `c ∪ c₁`
  | case4 c x₁ x₂ ihA ihB =>
    simp only [typeOf] at h1 ⊢
    obtain ⟨⟨ty₁, cc₁⟩, hx1, h1⟩ := do_eq_ok.mp h1
    obtain ⟨cc₁', hx1', hcc1⟩ := ihA h hx1
    simp only [hx1', Except.bind_ok, typeOfAnd] at h1 ⊢
    split at h1
    next => exact ok_capsEquiv h1 (.refl _) -- ty₁ = .bool .ff : short-circuit, output ∅
    next => -- ty₁ = .bool _ (tt / anyBool)
      obtain ⟨⟨ty₂, c2⟩, hx2, h1⟩ := do_eq_ok.mp h1
      obtain ⟨c2', hx2', hc2⟩ := ihB cc₁ (.union h hcc1) hx2
      simp only [hx2', Except.bind_ok] at h1 ⊢
      split at h1
      next => exact ok_capsEquiv h1 (.refl _) -- ty₂ = .bool .ff : output ∅
      next => exact ok_capsEquiv h1 (.union hcc1 hc2) -- ty₂ = .bool .tt
      next => exact ok_capsEquiv h1 (.union hcc1 hc2) -- ty₂ = .bool .anyBool
      next => simp [err] at h1 -- ty₂ non-boolean
    next => simp [err] at h1 -- ty₁ non-boolean
  -- or: the second operand runs under `c` (not threaded)
  | case5 c x₁ x₂ ihA ihB =>
    simp only [typeOf] at h1 ⊢
    obtain ⟨⟨ty₁, cc₁⟩, hx1, h1⟩ := do_eq_ok.mp h1
    obtain ⟨cc₁', hx1', hcc1⟩ := ihA h hx1
    simp only [hx1', Except.bind_ok, typeOfOr] at h1 ⊢
    split at h1
    next => exact ok_capsEquiv h1 (.refl _) -- ty₁ = .bool .tt : output ∅
    next => -- ty₁ = .bool .ff
      obtain ⟨⟨ty₂, c2⟩, hx2, h1⟩ := do_eq_ok.mp h1
      obtain ⟨c2', hx2', hc2⟩ := ihB h hx2
      simp only [hx2', Except.bind_ok] at h1 ⊢
      split at h1
      next => exact ok_capsEquiv h1 hc2 -- ty₂ = .bool _ : output c₂
      next => simp [err] at h1
    next => -- ty₁ = .bool .anyBool
      obtain ⟨⟨ty₂, c2⟩, hx2, h1⟩ := do_eq_ok.mp h1
      obtain ⟨c2', hx2', hc2⟩ := ihB h hx2
      simp only [hx2', Except.bind_ok] at h1 ⊢
      split at h1
      next => exact ok_capsEquiv h1 (.refl _) -- ty₂ = .bool .tt : output ∅
      next => exact ok_capsEquiv h1 hcc1 -- ty₂ = .bool .ff : output c₁
      next => exact ok_capsEquiv h1 (.inter hcc1 hc2) -- ty₂ = .bool .anyBool : output c₁ ∩ c₂
      next => simp [err] at h1
    next => simp [err] at h1 -- ty₁ non-boolean
  -- unaryApp, binaryApp, hasAttr, extHasAttr, getAttr: the operands' output capabilities are
  -- discarded, and the helpers read `c` only through `≈`-invariant membership tests
  | case6 c op x₁ ih =>
    simp only [typeOf] at h1 ⊢
    exact ⟨o₁, bind_fst_ok h1 (ih h) id, .refl _⟩
  | case7 c op x₁ x₂ ih₁ ih₂ =>
    simp only [typeOf, typeOfBinaryApp_capsEquiv h] at h1 ⊢
    exact ⟨o₁, bind_fst_ok h1 (ih₁ h) (bind_fst_ok · (ih₂ h) id), .refl _⟩
  | case8 c x₁ a ih =>
    simp only [typeOf, typeOfHasAttr_capsEquiv h] at h1 ⊢
    exact ⟨o₁, bind_fst_ok h1 (ih h) id, .refl _⟩
  | case9 c x₁ a as ih =>
    simp only [typeOf, typeOfExtHasAttr_capsEquiv h] at h1 ⊢
    exact ⟨o₁, bind_fst_ok h1 (ih h) id, .refl _⟩
  | case10 c x₁ a ih =>
    simp only [typeOf, typeOfGetAttr_capsEquiv h] at h1 ⊢
    exact ⟨o₁, bind_fst_ok h1 (ih h) id, .refl _⟩
  -- set, call: the element pass via `typeOfList_capsEquiv`; `typeOfSet`/`typeOfCall` are cap-free
  | case11 c xs ih | case13 c _ xs ih =>
    simp only [typeOf, List.mapM₁_eq_mapM (fun x => justType (typeOf x c env)),
      List.mapM₁_eq_mapM (fun x => justType (typeOf x c₂ env))] at h1 ⊢
    obtain ⟨tys, hm, h1⟩ := do_eq_ok.mp h1
    simp only [typeOfList_capsEquiv (fun x hx => ih x hx h) hm, Except.bind_ok]
    exact ⟨_, h1, .refl _⟩
  -- record: the element pass via `typeOfRecordList_capsEquiv`; the builder is cap-free
  | case12 c axs ih =>
    simp only [typeOf,
      List.mapM₂_eq_mapM (fun p : Attr × Expr => (typeOf p.2 c env).map (fun r => (p.1, r.1))),
      List.mapM₂_eq_mapM (fun p : Attr × Expr => (typeOf p.2 c₂ env).map (fun r => (p.1, r.1)))]
      at h1 ⊢
    obtain ⟨atys, hm, h1⟩ := do_eq_ok.mp h1
    simp only [typeOfRecordList_capsEquiv
      (fun ax hx => ih ax.1 ax.2 (List.sizeOf_snd_lt_sizeOf_list hx) h) hm, Except.bind_ok]
    exact ⟨_, h1, .refl _⟩

/-! ## Action ancestry -/

/-- `MaybeActionDescendentOf` implies `ActionSchema.maybeDescendentOf`. -/
theorem maybeActionDescendentOf_sound {acts : ActionSchema} {ety₁ ety₂ : EntityType}
    (h : MaybeActionDescendentOf acts ety₁ ety₂) : acts.maybeDescendentOf ety₁ ety₂ = true := by
  simp only [ActionSchema.maybeDescendentOf, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Prod.exists, Set.any, beq_iff_eq]
  cases h with
  | mk uid entry anc hmc hsc =>
    exact ⟨uid, entry, mapContains_mem hmc, rfl, anc, setContains_mem hsc, rfl⟩

/-- `ActionSchema.maybeDescendentOf` gives `MaybeActionDescendentOf`, on an action schema with
    distinct keys. -/
theorem maybeActionDescendentOf_complete {acts : ActionSchema} {ety₁ ety₂ : EntityType}
    (hnd : (acts.toList.map Prod.fst).Nodup) (h : acts.maybeDescendentOf ety₁ ety₂ = true) :
    MaybeActionDescendentOf acts ety₁ ety₂ := by
  simp only [ActionSchema.maybeDescendentOf, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Prod.exists, Set.any, beq_iff_eq] at h
  obtain ⟨uid, entry, hmem, rfl, anc, hanc, rfl⟩ := h
  exact .mk _ _ _ _ (mem_toList_mapContains hnd hmem) (mem_elts_setContains hanc)

/-- `MaybeActionDescendentOf` mirrors `ActionSchema.maybeDescendentOf`. -/
theorem maybeActionDescendentOf_iff {acts : ActionSchema} {ety₁ ety₂ : EntityType}
    (hnd : (acts.toList.map Prod.fst).Nodup) :
    MaybeActionDescendentOf acts ety₁ ety₂ ↔ acts.maybeDescendentOf ety₁ ety₂ = true :=
  ⟨maybeActionDescendentOf_sound, maybeActionDescendentOf_complete hnd⟩

/-! ## Structural extractors ↔ schema lookups -/

theorem mapContainsAttrs_mc {ety rty ets} (h : MapContainsAttrs ety rty ets) :
    ∃ entry, MapContains ety entry ets ∧ EntitySchemaEntry.attrs entry = rty := by
  induction h with
  | here => exact ⟨_, MapContains.here _ _ _, rfl⟩
  | there _ _ _ _ hne _ ih =>
    obtain ⟨e, hmc, he⟩ := ih
    exact ⟨e, MapContains.there _ _ _ _ _ hne.symm hmc, he⟩

theorem mapContainsTagType_mc {ety ty ets} (h : MapContainsTagType ety ty ets) :
    ∃ entry, MapContains ety entry ets ∧ EntitySchemaEntry.tags? entry = some ty := by
  induction h with
  | here => exact ⟨_, MapContains.here _ _ _, rfl⟩
  | there _ _ _ hne _ ih =>
    obtain ⟨e, hmc, he⟩ := ih
    exact ⟨e, MapContains.there _ _ _ _ _ hne.symm hmc, he⟩

theorem mapContainsNoTags_mc {ety ets} (h : MapContainsNoTags ety ets) :
    ∃ entry, MapContains ety entry ets ∧ EntitySchemaEntry.tags? entry = none := by
  induction h with
  | here => exact ⟨_, MapContains.here _ _ _, rfl⟩
  | there _ _ _ hne _ ih =>
    obtain ⟨e, hmc, he⟩ := ih
    exact ⟨e, MapContains.there _ _ _ _ _ hne.symm hmc, he⟩

theorem mapContainsEnum_mc {ety eids ets} (h : MapContainsEnum ety eids ets) :
    MapContains ety (.enum eids) ets := by
  induction h with
  | here => exact MapContains.here _ _ _
  | there _ _ _ hne _ ih => exact MapContains.there _ _ _ _ _ hne.symm ih

theorem mapContainsAncestors_mc {ety ancs ets} (h : MapContainsAncestors ety ancs ets) :
    ∃ entry, MapContains ety entry ets ∧ EntitySchemaEntry.ancestors entry = ancs := by
  induction h with
  | here => exact ⟨_, MapContains.here _ _ _, rfl⟩
  | there _ _ _ hne _ ih =>
    obtain ⟨e, hmc, he⟩ := ih
    exact ⟨e, MapContains.there _ _ _ _ _ hne.symm hmc, he⟩

theorem mapContainsPairKey_mc {v : Type} {ety : EntityType} {eid : String} {entry : v}
    {acts : Map EntityUID v} (h : MapContainsPairKey ety eid entry acts) :
    MapContains ⟨ety, eid⟩ entry acts := by
  induction h with
  | here => exact MapContains.here _ _ _
  | nextA hne _ ih =>
    exact MapContains.there _ _ _ _ _ (fun e => hne (congrArg EntityUID.ty e)) ih
  | nextB hne _ ih =>
    exact MapContains.there _ _ _ _ _ (fun e => hne (congrArg EntityUID.eid e)) ih

/-- A `MapContainsPairKey` witness makes the type an action type (`actionType?`). -/
theorem mapContainsPairKey_actionType? {ety eid entry acts}
    (h : MapContainsPairKey ety eid entry acts) : ActionSchema.actionType? acts ety = true := by
  simp only [ActionSchema.actionType?, Set.any, Map.keys, Map.toList, List.any_eq_true]
  induction h with
  | here => exact ⟨_, List.mem_cons_self, by simp⟩
  | nextA hne hrec ih => obtain ⟨x, hx, hxe⟩ := ih; exact ⟨x, List.mem_cons_of_mem _ hx, hxe⟩
  | nextB hne hrec ih => obtain ⟨x, hx, hxe⟩ := ih; exact ⟨x, List.mem_cons_of_mem _ hx, hxe⟩

/-- `MapContainsAttrs` gives `EntitySchema.attrs?` (on distinct-keyed store). -/
theorem mapContainsAttrs_attrs? {ety rty ets} (h : MapContainsAttrs ety rty ets) : EntitySchema.attrs? ets ety = some rty := by
  obtain ⟨entry, hmc, he⟩ := mapContainsAttrs_mc h
  simp only [EntitySchema.attrs?, mapContains_find? hmc, Option.map_some, he]

/-- `HasTagSchema` gives `EntitySchema.tags? = some (some ty)`. -/
theorem hasTagSchema_tags? {ety ty ets} (h : HasTagSchema ets ety ty) : EntitySchema.tags? ets ety = some (some ty) := by
  cases h with
  | mk hmct =>
    obtain ⟨entry, hmc, he⟩ := mapContainsTagType_mc hmct
    simp only [EntitySchema.tags?, mapContains_find? hmc, Option.map_some, he]

/-- `NoTags` gives `EntitySchema.tags? = some none`. -/
theorem noTags_tags? {ety ets} (h : NoTags ets ety) : EntitySchema.tags? ets ety = some none := by
  cases h with
  | none hmcn =>
    obtain ⟨entry, hmc, he⟩ := mapContainsNoTags_mc hmcn
    simp only [EntitySchema.tags?, mapContains_find? hmc, Option.map_some, he]
  | enum eids hmce =>
    have hmc := mapContainsEnum_mc hmce
    simp only [EntitySchema.tags?, mapContains_find? hmc, Option.map_some,
      EntitySchemaEntry.tags?]

/-- `lub?` of two distinct entity types is `none`. -/
theorem lub_entity_ne {ety₁ ety₂ : EntityType} (h : ety₁ ≠ ety₂) :
    lub? (.entity ety₁) (.entity ety₂) = none := by
  simp only [lub?, CedarType.entity.injEq, ite_eq_right_iff]
  intro heq; exact absurd heq h

/-! ## Entity/action hierarchy ↔ `descendentOf` -/

/-- `DescendentOf` gives `TypeEnv.descendentOf = true`. -/
theorem descendentOf_sound {ets acts ety₁ ety₂ reqty} (h : DescendentOf ets acts ety₁ ety₂) :
    TypeEnv.descendentOf ⟨ets, acts, reqty⟩ ety₁ ety₂ = true := by
  cases h with
  | refl => simp only [TypeEnv.descendentOf, ↓reduceIte]
  | ancestor _ _ hanc hsc =>
    by_cases heq : ety₁ = ety₂
    · simp only [TypeEnv.descendentOf, heq, ↓reduceIte]
    · obtain ⟨entry, hmc, he⟩ := mapContainsAncestors_mc hanc
      simp only [TypeEnv.descendentOf, ite_eq_right heq, mapContains_find? hmc, he,
        (setContains_iff_contains).mp hsc]
  | action _ hnc hmd =>
    by_cases heq : ety₁ = ety₂
    · simp only [TypeEnv.descendentOf, heq, ↓reduceIte]
    · simp only [TypeEnv.descendentOf, heq, ↓reduceIte, mapNotContainsKey_find? hnc]
      exact maybeActionDescendentOf_sound hmd

/-- `NotDescendentOf` gives `TypeEnv.descendentOf = false`. -/
theorem notDescendentOf_sound {ets acts ety₁ ety₂ reqty} (h : NotDescendentOf ets acts ety₁ ety₂) :
    TypeEnv.descendentOf ⟨ets, acts, reqty⟩ ety₁ ety₂ = false := by
  cases h with
  | diff _ hne hanc hnsc =>
    obtain ⟨entry, hmc, he⟩ := mapContainsAncestors_mc hanc
    have hc : Set.contains _ ety₂ = false :=
      Bool.eq_false_iff.mpr (fun hcon => hnsc ((setContains_iff_contains).mpr hcon))
    simp only [TypeEnv.descendentOf, ite_eq_right hne, mapContains_find? hmc, he, hc]
  | enum eids hne hmce =>
    have hmc := mapContainsEnum_mc hmce
    have hc : Set.contains (EntitySchemaEntry.enum eids).ancestors ety₂ = false := by
      simp [EntitySchemaEntry.ancestors, Set.contains, Set.elts_empty]
    simp only [TypeEnv.descendentOf, ite_eq_right hne, mapContains_find? hmc, hc]

/-- `ActionDescendentOf` gives `ActionSchema.descendentOf = true`. -/
theorem actionDescendentOf_sound {acts uid₁ uid₂} (h : ActionDescendentOf acts uid₁ uid₂) :
    ActionSchema.descendentOf acts uid₁ uid₂ = true := by
  cases h with
  | refl => simp only [ActionSchema.descendentOf, beq_self_eq_true, ↓reduceIte]
  | ancestor _ _ hmc hsc =>
    by_cases heq : uid₁ = uid₂
    · simp only [ActionSchema.descendentOf, heq, beq_self_eq_true, ↓reduceIte]
    · simp only [ActionSchema.descendentOf, beq_iff_eq, ite_eq_right heq,
        mapContains_find? hmc, (setContains_iff_contains).mp hsc]

/-- `NotActionDescendentOf` gives `ActionSchema.descendentOf = false`. -/
theorem notActionDescendentOf_sound {acts uid₁ uid₂} (h : NotActionDescendentOf acts uid₁ uid₂) :
    ActionSchema.descendentOf acts uid₁ uid₂ = false := by
  cases h with
  | diff _ hne hmc hnsc =>
    have hc : Set.contains _ uid₂ = false :=
      Bool.eq_false_iff.mpr (fun hcon => hnsc ((setContains_iff_contains).mpr hcon))
    simp only [ActionSchema.descendentOf, beq_iff_eq, ite_eq_right hne,
      mapContains_find? hmc, hc]

/-! ## `AllLub` ↔ `foldlM lub?` -/

/-- `AllLub` mirrors the `foldlM lub?` pass in `typeOfSet`. -/
theorem allLub_foldlM {acc tyList result} (h : AllLub acc tyList result) :
    tyList.foldlM lub? acc = some result := by
  induction h with
  | nil => simp [List.foldlM]
  | cons acc hd tl lubTy result hlub hrest ih =>
    rw [List.foldlM_cons, lub_sound hlub]; exact ih

/-! ## `ValidEntityUID` ↔ `typeOfLit` entity validity -/

/-- `ValidEntityUID` gives the `typeOfLit` validity guard holds. -/
theorem validEntityUID_lit {ety eid ets acts}
    (h : ValidEntityUID ety eid ets acts) :
    (EntitySchema.isValidEntityUID ets ⟨ety, eid⟩ || ActionSchema.contains acts ⟨ety, eid⟩) =
      true := by
  cases h with
  | standard _ _ _ hmc =>
    simp only [EntitySchema.isValidEntityUID, mapContains_find? hmc,
      EntitySchemaEntry.isValidEntityEID, Bool.true_or]
  | enum _ _ _ hmc hsc =>
    simp only [EntitySchema.isValidEntityUID, mapContains_find? hmc,
      EntitySchemaEntry.isValidEntityEID, (setContains_iff_contains).mp hsc, Bool.true_or]
  | action _ _ _ hpk =>
    simp only [ActionSchema.contains, mapContains_find? (mapContainsPairKey_mc hpk),
      Option.isSome_some, Bool.or_true]

/-! ## `lub?` succeeds on `LubCompat` types -/

mutual
/-- `LubCompat` gives the two types have a least upper bound. -/
theorem lubCompat_lub? {t₁ t₂} (h : LubCompat t₁ t₂) : ∃ t, lub? t₁ t₂ = some t := by
  cases h with
  | bool b₁ b₂ => exact ⟨.bool (lubBool b₁ b₂), by simp [lub?]⟩
  | int => exact ⟨.int, by simp [lub?]⟩
  | string => exact ⟨.string, by simp [lub?]⟩
  | entity ety => exact ⟨.entity ety, by simp [lub?]⟩
  | ext xty => exact ⟨.ext xty, by simp [lub?]⟩
  | set s₁ s₂ hs => obtain ⟨t, ht⟩ := lubCompat_lub? hs; exact ⟨.set t, by simp [lub?, ht]⟩
  | record r₁ r₂ hr =>
    obtain ⟨r, hrr⟩ := lubCompatRecord_lubRecord hr; exact ⟨.record (.mk r), by simp [lub?, hrr]⟩
theorem lubCompatRecord_lubRecord {r₁ r₂} (h : LubCompatRecord r₁ r₂) :
    ∃ r, lubRecordType r₁ r₂ = some r := by
  cases h with
  | nil => exact ⟨[], by simp [lubRecordType]⟩
  | consReq k t₁ t₂ r₁ r₂ ht hr =>
    obtain ⟨t, htt⟩ := lubCompat_lub? ht; obtain ⟨r, hrr⟩ := lubCompatRecord_lubRecord hr
    exact ⟨(k, .required t) :: r, by simp [lubRecordType, lubQualifiedType, htt, hrr]⟩
  | consOpt k t₁ t₂ r₁ r₂ ht hr =>
    obtain ⟨t, htt⟩ := lubCompat_lub? ht; obtain ⟨r, hrr⟩ := lubCompatRecord_lubRecord hr
    exact ⟨(k, .optional t) :: r, by simp [lubRecordType, lubQualifiedType, htt, hrr]⟩
end

/-! ## Action-literal membership: `entityUID?`/`actionUID?` inversion + `typeOfIn` fallback -/

/-- `MapContains` reconstructs from `contains = true` (converse via `find?`). -/
theorem contains_mapContains {α β : Type} [DecidableEq α] [LT α] [DecidableLT α] [StrictLT α]
    {k : α} {m : Map α β} (h : m.contains k = true) : ∃ v, MapContains k v m := by
  simp only [Map.contains, Option.isSome_iff_exists] at h
  obtain ⟨v, hv⟩ := h
  exact ⟨v, find?_mapContains hv⟩

theorem entityUID?_some {x : Expr} {uid : EntityUID} (h : entityUID? x = some uid) :
    x = .lit (.entityUID uid) := by unfold entityUID? at h; split at h <;> simp_all

theorem actionUID?_some {x : Expr} {acts : ActionSchema} {uid : EntityUID}
    (h : actionUID? x acts = some uid) : x = .lit (.entityUID uid) ∧ acts.contains uid = true := by
  unfold actionUID? at h
  obtain ⟨uid', he, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next hc =>
    obtain rfl := Option.some.inj h
    exact ⟨entityUID?_some he, hc⟩
  next => nomatch h

theorem mapM_entityUID?_lits {xs : List Expr} {uids : List EntityUID}
    (h : xs.mapM entityUID? = some uids) : ∀ y ∈ xs, ∃ uid, y = .lit (.entityUID uid) := by
  intro y hy
  obtain ⟨uid, _, hu⟩ := List.mapM_some_implies_all_some h y hy
  exact ⟨uid, entityUID?_some hu⟩

theorem entityUIDs?_some {x : Expr} {uids : List EntityUID} (h : entityUIDs? x = some uids) :
    ∃ xs, x = .set xs ∧ ∀ y ∈ xs, ∃ uid, y = .lit (.entityUID uid) := by
  unfold entityUIDs? at h
  split at h
  next xs => exact ⟨xs, rfl, mapM_entityUID?_lits h⟩
  · simp at h

/-- When `x₁ in x₂` is not a known action-literal membership, `typeOfInₑ` takes the
    entity-hierarchy fallback branch. -/
theorem typeOfInₑ_fallback {ety₁ ety₂ : EntityType} {x₁ x₂ : Expr} {env : TypeEnv}
    (h : ¬ IsActionLitMem x₁ x₂ env.acts) :
    typeOfInₑ ety₁ ety₂ x₁ x₂ env = if env.descendentOf ety₁ ety₂ then .anyBool else .ff := by
  unfold typeOfInₑ
  cases ha : actionUID? x₁ env.acts with
  | none => simp
  | some uid₁ =>
    cases he : entityUID? x₂ with
    | none => simp
    | some uid₂ =>
      exfalso
      obtain ⟨hx1, hcont⟩ := actionUID?_some ha
      obtain ⟨entry, hmc⟩ := contains_mapContains hcont
      refine h ?_; rw [hx1, entityUID?_some he]
      exact IsActionLitMem.mk uid₁ uid₂ env.acts entry hmc

/-- Set analogue of `typeOfInₑ_fallback`. -/
theorem typeOfInₛ_fallback {ety₁ ety₂ : EntityType} {x₁ x₂ : Expr} {env : TypeEnv}
    (h : ¬ IsActionLitMemSet x₁ x₂ env.acts) :
    typeOfInₛ ety₁ ety₂ x₁ x₂ env = if env.descendentOf ety₁ ety₂ then .anyBool else .ff := by
  unfold typeOfInₛ
  cases ha : actionUID? x₁ env.acts with
  | none => simp
  | some uid₁ =>
    cases he : entityUIDs? x₂ with
    | none => simp
    | some uids =>
      exfalso
      obtain ⟨hx1, hcont⟩ := actionUID?_some ha
      obtain ⟨entry, hmc⟩ := contains_mapContains hcont
      obtain ⟨xs, hxs, hall⟩ := entityUIDs?_some he
      refine h ?_; rw [hx1, hxs]
      obtain ⟨uids', hl⟩ := entityUIDLits_iff.mpr hall
      exact IsActionLitMemSet.mk uid₁ uids' xs env.acts entry hmc hl

/-! ## Sorted lists have distinct keys -/

/-- A strictly-sorted-by-`f` list has duplicate-free `f`-images. -/
theorem sortedBy_map_nodup {α β} [LT β] [StrictLT β] {f : α → β} {xs : List α}
    (h : List.SortedBy f xs) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (List.tail_sortedBy h)⟩
    intro hmem
    simp only [List.mem_map] at hmem
    obtain ⟨y, hy, hfy⟩ := hmem
    have hlt := List.sortedBy_implies_head_lt_tail h y hy
    rw [hfy] at hlt
    exact absurd hlt (StrictLT.irreflexive (f x))

theorem IpAddrTypes.cons_all {tys : List CedarType} (h : IpAddrTypes tys) :
    ∃ t ts, tys = t :: ts ∧ (t :: ts).all (· == .ext .ipAddr) = true := by
  induction h with
  | one => exact ⟨_, _, rfl, by simp⟩
  | cons tys _ ih =>
    obtain ⟨t, ts, rfl, hall⟩ := ih
    exact ⟨_, _, rfl, by simp only [List.all_cons] at hall ⊢; simp [hall]⟩

theorem hasAttrInRecord_bool {rty x a c k bty c'}
    (h : hasAttrInRecord rty x a c k = .ok (bty, c')) : ∃ b, bty = .bool b := by
  simp only [hasAttrInRecord] at h
  split at h
  · split at h <;> exact ⟨_, (ok_inj h).1.symm⟩
  · exact ⟨_, (ok_inj h).1.symm⟩

/-! ## Sorting record literals -/

/-- Inserting an attribute into a list by key, then relating elementwise, is relating
    elementwise, then inserting with `List.insertCanonical`. -/
theorem insertSortedField_forall₂ {β : Type} {R : Attr × Expr → Attr × β → Prop}
    (hR : ∀ {ax r}, R ax r → r.1 = ax.1) {ax : Attr × Expr} {axs axs' : List (Attr × Expr)}
    (h : InsertSortedField ax axs axs') :
    ∀ {rs' : List (Attr × β)}, List.Forall₂ R axs' rs' →
      ∃ r rs, R ax r ∧ List.Forall₂ R axs rs ∧ List.insertCanonical Prod.fst r rs = rs' := by
  induction h with
  | nil a x =>
    intro rs' h
    cases h with
    | cons hr hrest => cases hrest; exact ⟨_, [], hr, .nil, rfl⟩
  | here a x a' x' axs hlt =>
    intro rs' h
    cases h with
    | cons hr hrest =>
      cases hrest with
      | cons hr' hrest' =>
        refine ⟨_, _, hr, .cons hr' hrest', ?_⟩
        simp only [List.insertCanonical, hR hr, hR hr', hlt, ↓reduceIte]
  | there a x a' x' axs axs' hlt _ ih =>
    intro rs' h
    cases h with
    | cons hr' hrest =>
      obtain ⟨r, rs, hr, hrs, heq⟩ := ih hrest
      refine ⟨r, _, hr, .cons hr' hrs, ?_⟩
      simp only [List.insertCanonical, hR hr, hR hr', StrictLT.asymmetric a' a hlt, hlt,
        ↓reduceIte, heq]

/-- Typing a record literal's attribute keeps its key. -/
theorem typeOfAttr_key {c : Capabilities} {env : TypeEnv} {ax : Attr × Expr}
    {r : Attr × TypedExpr} (h : (typeOf ax.2 c env).map (fun r => (ax.1, r.1)) = .ok r) :
    r.1 = ax.1 := by
  obtain ⟨_, _, rfl⟩ := except_map_eq_ok.mp h
  rfl

/-- Sorting a record literal's attributes, then relating elementwise, is relating elementwise,
    then canonicalizing with `List.canonicalize Prod.fst`. -/
theorem sortsTo_forall₂ {β : Type} {R : Attr × Expr → Attr × β → Prop}
    (hR : ∀ {ax r}, R ax r → r.1 = ax.1) {axs axs' : List (Attr × Expr)} (h : SortsTo axs axs') :
    ∀ {rs' : List (Attr × β)}, List.Forall₂ R axs' rs' →
      ∃ rs, List.Forall₂ R axs rs ∧ List.canonicalize Prod.fst rs = rs' := by
  induction h with
  | nil => intro rs' h; cases h; exact ⟨[], .nil, rfl⟩
  | cons ax axs axs' axs'' _ hins ih =>
    intro rs'' h
    obtain ⟨r, rs', hr, hrs', heq⟩ := insertSortedField_forall₂ hR hins h
    obtain ⟨rs, hrs, heq'⟩ := ih hrs'
    exact ⟨r :: rs, .cons hr hrs, by simp only [List.canonicalize, heq', heq]⟩

/-- `InsertSortedField` computes `List.insertCanonical Prod.fst`. -/
theorem insertSortedField_insertCanonical {ax : Attr × Expr} {axs axs' : List (Attr × Expr)}
    (h : InsertSortedField ax axs axs') : List.insertCanonical Prod.fst ax axs = axs' := by
  induction h with
  | nil => simp only [List.insertCanonical]
  | here a x a' x' axs hlt => simp only [List.insertCanonical, hlt, ↓reduceIte]
  | there a x a' x' axs axs' hlt _ ih =>
    simp only [List.insertCanonical, StrictLT.asymmetric a' a hlt, hlt, ↓reduceIte, ih]

/-- `SortsTo` computes `List.canonicalize Prod.fst`. -/
theorem sortsTo_canonicalize {axs axs' : List (Attr × Expr)} (h : SortsTo axs axs') :
    List.canonicalize Prod.fst axs = axs' := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ hins ih =>
    simp only [List.canonicalize, ih, insertSortedField_insertCanonical hins]

/-- A list of entity-UID literals maps under `entityUID?` to `some` list. -/
theorem mapM_entityUID?_all_lits {xs : List Expr}
    (h : ∀ x ∈ xs, ∃ uid, x = .lit (.entityUID uid)) :
    ∃ uids, xs.mapM entityUID? = some uids := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons hd tl ih =>
    obtain ⟨uid, rfl⟩ := h hd (by simp)
    obtain ⟨uids, huids⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨uid :: uids, by simp [List.mapM_cons, entityUID?, huids]⟩

/-- `ActionInSet` (some element is an action descendent) implies the functional
    `uids.any (acts.descendentOf uid₁ ·)` holds, given the elements are the UID
    literals of `uids`. -/
theorem actionInSet_any {acts : ActionSchema} {uid₁ : EntityUID} {xs : List Expr}
    {uids : List EntityUID} (h : ActionInSet acts uid₁ xs)
    (huids : xs.mapM entityUID? = some uids) :
    uids.any (fun u => acts.descendentOf uid₁ u) = true := by
  rw [List.mapM_some_iff_forall₂] at huids
  induction h generalizing uids with
  | here uid₂ rest hdesc =>
    cases huids with
    | cons hu _ =>
      obtain rfl := Option.some.inj hu
      simp only [List.any_cons, actionDescendentOf_sound hdesc, Bool.true_or]
  | there x rest hin ih =>
    cases huids with
    | cons _ hrest => simp only [List.any_cons, ih hrest, Bool.or_true]

/-- Completeness of `ActionSchema.descendentOf` into `ActionDescendentOf` (given the
    source action is present). Reverse of `actionDescendentOf_sound`. -/
theorem descendentOf_actionDescendentOf {acts : ActionSchema} {uid₁ u : EntityUID} {entry}
    (hmc : MapContains uid₁ entry acts)
    (h : acts.descendentOf uid₁ u = true) : ActionDescendentOf acts uid₁ u := by
  simp only [ActionSchema.descendentOf] at h
  split at h
  next heq =>
    obtain rfl := beq_iff_eq.mp heq
    exact ActionDescendentOf.refl _ _ _ hmc
  · simp only [mapContains_find? hmc] at h
    exact ActionDescendentOf.ancestor _ _ _ _ hmc ((setContains_iff_contains).mpr h)

/-- If some UID in `uids` (the literals of `xs`) is an action-descendent of `uid₁`,
    then `ActionInSet` holds. Reverse of `actionInSet_any`. -/
theorem actionInSet_of_mem {acts : ActionSchema} {uid₁ : EntityUID} {xs : List Expr}
    {uids : List EntityUID} {u : EntityUID}
    (huids : xs.mapM entityUID? = some uids) (hmem : u ∈ uids)
    (hdesc : ActionDescendentOf acts uid₁ u) : ActionInSet acts uid₁ xs := by
  rw [List.mapM_some_iff_forall₂] at huids
  induction huids with
  | nil => simp at hmem
  | cons hu _ ih =>
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rw [entityUID?_some hu]
      exact ActionInSet.here _ _ _ _ hdesc
    · exact ActionInSet.there _ _ _ _ (ih hmem)

/-! ## Attribute access on typed receivers

The relation's capabilities carry typing that `typeOf` does not see; these lemmas read the
relation's capabilities through `eraseCaps`, and the output capabilities of a step are `eraseCaps`
of the relation's. -/

/-- `HasAttrInRecord` agrees with `hasAttrInRecord`. -/
theorem hasAttrInRecord_sound {rty : RecordType} {x : Expr} {a : Attr} {c : TCaps}
    {k : Bool} {ty : CedarType} {ci : TCaps} (h : HasAttrInRecord rty x a c k ty ci) :
    hasAttrInRecord rty x a (eraseCaps c) k = .ok (ty, eraseCaps ci) := by
  cases h with
  | foundInCaps _ qty hcap hmc =>
    simp only [id_eq] at hmc
    simp [hasAttrInRecord, mapContains_find? hmc, capAttrMem_iff.mp hcap, ok]
  | foundRequiredKnown ty' hmc =>
    simp [hasAttrInRecord, mapContains_find? hmc, Qualified.isRequired, ok]
  | foundNotKnown qty aty S hmc hcap _ _ =>
    have hcapneg : (x, Key.attr a) ∉ eraseCaps c := fun hm => hcap (capAttrMem_iff.mpr hm)
    simp [hasAttrInRecord, mapContains_find? hmc, hcapneg, ok, Capabilities.singleton, TKey.erase]
  | foundOptionalKnown ty' S hmc hcap _ =>
    have hcapneg : (x, Key.attr a) ∉ eraseCaps c := fun hm => hcap (capAttrMem_iff.mpr hm)
    simp [hasAttrInRecord, mapContains_find? hmc, Qualified.isRequired, hcapneg, ok,
      Capabilities.singleton, TKey.erase]

/-- `GetAttrInRecord` agrees with `getAttrInRecord`. -/
theorem getAttrInRecord_sound {ty : CedarType} {rty : RecordType} {x : Expr} {a : Attr}
    {c : TCaps} {aty : CedarType} (h : GetAttrInRecord rty x a c aty) :
    getAttrInRecord ty rty x a (eraseCaps c) = .ok (aty, ∅) := by
  cases h with
  | required hmc => simp only [getAttrInRecord, mapContains_find? hmc, ok]
  | optional hcap hmc =>
    simp only [id_eq] at hmc
    simp only [getAttrInRecord, mapContains_find? hmc,
      ite_eq_left (capAttrMem_iff.mp hcap), ok]

/-- `HasAttrOn` agrees with `typeOfHasAttr`, capabilities included. -/
theorem hasAttrOn_sound {env : TypeEnv} {ty : CedarType} {x : Expr} {a : Attr}
    {c : TCaps} {b : BoolType} {ci : TCaps} (h : HasAttrOn env ty x a c b ci)
    {tx : TypedExpr} (ht : tx.typeOf = ty) :
    typeOfHasAttr tx x a (eraseCaps c) env = .ok (.hasAttr tx a (.bool b), eraseCaps ci) := by
  cases h with
  | record _ rty _ _ _ _ _ hin =>
    simp only [typeOfHasAttr, ht, hasAttrInRecord_sound hin, Except.bind_ok, ok]
  | recordNotFound _ rts _ _ _ hnk =>
    simp only [typeOfHasAttr, ht, hasAttrInRecord, mapNotContainsKey_find? hnk, ok]; rfl
  | entity ets acts reqty ety rty _ _ _ _ _ hma hin =>
    have hattr := mapContainsAttrs_attrs? hma
    simp only [typeOfHasAttr, ht, hattr, hasAttrInRecord_sound hin, Except.bind_ok, ok]
  | entityNotFound ets acts reqty ety rty _ _ _ hma hnk =>
    have hattr := mapContainsAttrs_attrs? hma
    simp only [typeOfHasAttr, ht, hattr, hasAttrInRecord, mapNotContainsKey_find? hnk, ok]; rfl
  | enum ets acts reqty ety eids _ _ _ hme =>
    have hfind := mapContains_find? (mapContainsEnum_mc hme)
    have hattr : EntitySchema.attrs? ets ety = some Map.empty := by
      simp only [EntitySchema.attrs?, hfind, Option.map_some, EntitySchemaEntry.attrs]
    simp only [typeOfHasAttr, ht, hattr, hasAttrInRecord,
      show (Map.empty : RecordType).find? a = none from rfl, ok]; rfl
  | action ets acts reqty ety eid entry _ _ _ hnc hpk =>
    simp only [typeOfHasAttr, ht, EntitySchema.attrs?, mapNotContainsKey_find? hnc, Option.map,
      mapContainsPairKey_actionType? hpk, ite_true, ok]; rfl

/-- `GetAttrOn` agrees with `typeOfGetAttr`. -/
theorem getAttrOn_sound {env : TypeEnv} {ty : CedarType} {x : Expr} {a : Attr}
    {c : TCaps} {aty : CedarType} (h : GetAttrOn env ty x a c aty)
    {tx : TypedExpr} (ht : tx.typeOf = ty) :
    typeOfGetAttr tx x a (eraseCaps c) env = .ok (.getAttr tx a aty, ∅) := by
  cases h with
  | record _ rty _ _ _ _ hg =>
    simp only [typeOfGetAttr, ht, getAttrInRecord_sound hg, Except.bind_ok, ok]
  | entity ets acts reqty ety rty _ _ _ _ hma hg =>
    have hattr := mapContainsAttrs_attrs? hma
    simp only [typeOfGetAttr, ht, hattr, getAttrInRecord_sound hg, Except.bind_ok, ok]

/-! ## The extended `has` chain

The chain's steps take the receiver's type as an input, so their soundness lemmas hold for any
receiver `tx` of that type; `tx` is not retyped. -/

/-- The conclusion of the chain's soundness: `typeOfExtHasAttr` succeeds with the same Boolean
    type, and capabilities set-equal to `cout`. -/
abbrev ChainSound (tx : TypedExpr) (x : Expr) (as : List Attr) (c : TCaps) (env : TypeEnv)
    (b : BoolType) (cout : TCaps) : Prop :=
  ∃ c', typeOfExtHasAttr tx x as (eraseCaps c) env = .ok (b, c') ∧ CapsEquiv (eraseCaps cout) c'

/-- A one-name chain with a found or absent last name. -/
theorem chain_sound_last {env ty x a c b ci} (hha : HasAttrOn env ty x a c b ci)
    {tx : TypedExpr} (ht : tx.typeOf = ty) : ChainSound tx x [a] c env b ci :=
  ⟨_, by simp only [typeOfExtHasAttr, hasAttrOn_sound hha ht, Except.bind_ok, TypedExpr.typeOf],
    CapsEquiv.refl _⟩

/-- A name that is absent ends the chain with `.ff`. -/
theorem chain_sound_absent {env ty x a a' as c ci} (hha : HasAttrOn env ty x a c .ff ci)
    {tx : TypedExpr} (ht : tx.typeOf = ty) : ChainSound tx x (a :: a' :: as) c env .ff ci :=
  ⟨_, by simp only [typeOfExtHasAttr, hasAttrOn_sound hha ht, Except.bind_ok, TypedExpr.typeOf],
    CapsEquiv.refl _⟩

/-- The shared step of the three rules that go past a name that may be present. -/
theorem chain_sound_step {env ty x a a' as c hb ci cc tyNext}
    (hha : HasAttrOn env ty x a c hb ci) (hnf : NotFf hb) (hm : CapMerge c ci cc)
    (hga : GetAttrOn env ty x a cc tyNext)
    {tx : TypedExpr} (ht : tx.typeOf = ty) :
    ∃ g, typeOfExtHasAttr tx x (a :: a' :: as) (eraseCaps c) env =
      (typeOfExtHasAttr g (.getAttr x a) (a' :: as) (eraseCaps c ∪ eraseCaps ci) env).bind
        (fun r => match r.1 with
          | .ff => .ok (.ff, ∅)
          | .tt => .ok (hb, eraseCaps ci ∪ r.2)
          | .anyBool => .ok (.anyBool, eraseCaps ci ∪ r.2)) ∧
      g.typeOf = tyNext := by
  have hcc := capMerge_capsEquiv_union hm
  have hg := getAttrOn_sound hga ht
  rw [typeOfGetAttr_capsEquiv hcc] at hg
  refine ⟨.getAttr tx a tyNext, ?_, rfl⟩
  cases hnf <;> simp only [typeOfExtHasAttr, hasAttrOn_sound hha ht, Except.bind_ok,
    TypedExpr.typeOf, hg] <;> rfl

/-- The rest of the chain is `.ff`: the chain is `.ff` with no capabilities. -/
theorem chain_sound_restFf {env ty x a a' as c hb ci cc tyNext cr}
    (hha : HasAttrOn env ty x a c hb ci) (hnf : NotFf hb) (hm : CapMerge c ci cc)
    (hga : GetAttrOn env ty x a cc tyNext)
    (ih : ∀ {tx : TypedExpr}, tx.typeOf = tyNext →
      ChainSound tx (.getAttr x a) (a' :: as) cc env .ff cr)
    {tx : TypedExpr} (ht : tx.typeOf = ty) : ChainSound tx x (a :: a' :: as) c env .ff [] := by
  obtain ⟨g, hg, hgt⟩ := chain_sound_step (as := as) (a' := a') hha hnf hm hga ht
  obtain ⟨cr', hr, _⟩ := ih hgt
  rw [typeOfExtHasAttr_capsEquiv (capMerge_capsEquiv_union hm)] at hr
  exact ⟨∅, by rw [hg, hr]; rfl, CapsEquiv.refl _⟩

/-- The rest of the chain is `.tt` or `.anyBool`: the chain has the capabilities of both steps. -/
theorem chain_sound_restTt {env ty x a a' as c hb ci cc tyNext cr cout}
    (hha : HasAttrOn env ty x a c hb ci) (hnf : NotFf hb) (hm : CapMerge c ci cc)
    (hga : GetAttrOn env ty x a cc tyNext)
    (ih : ∀ {tx : TypedExpr}, tx.typeOf = tyNext →
      ChainSound tx (.getAttr x a) (a' :: as) cc env .tt cr)
    (hm₂ : CapMerge ci cr cout)
    {tx : TypedExpr} (ht : tx.typeOf = ty) : ChainSound tx x (a :: a' :: as) c env hb cout := by
  obtain ⟨g, hg, hgt⟩ := chain_sound_step (as := as) (a' := a') hha hnf hm hga ht
  obtain ⟨cr', hr, hce⟩ := ih hgt
  rw [typeOfExtHasAttr_capsEquiv (capMerge_capsEquiv_union hm)] at hr
  exact ⟨_, by rw [hg, hr]; rfl, capMerge_capsEquiv hm₂ (.refl _) hce⟩

/-- The rest of the chain is `.anyBool`: the chain is `.anyBool` with the capabilities of both. -/
theorem chain_sound_restAnyBool {env ty x a a' as c hb ci cc tyNext cr cout}
    (hha : HasAttrOn env ty x a c hb ci) (hnf : NotFf hb) (hm : CapMerge c ci cc)
    (hga : GetAttrOn env ty x a cc tyNext)
    (ih : ∀ {tx : TypedExpr}, tx.typeOf = tyNext →
      ChainSound tx (.getAttr x a) (a' :: as) cc env .anyBool cr)
    (hm₂ : CapMerge ci cr cout)
    {tx : TypedExpr} (ht : tx.typeOf = ty) :
    ChainSound tx x (a :: a' :: as) c env .anyBool cout := by
  obtain ⟨g, hg, hgt⟩ := chain_sound_step (as := as) (a' := a') hha hnf hm hga ht
  obtain ⟨cr', hr, hce⟩ := ih hgt
  rw [typeOfExtHasAttr_capsEquiv (capMerge_capsEquiv_union hm)] at hr
  exact ⟨_, by rw [hg, hr]; rfl, capMerge_capsEquiv hm₂ (.refl _) hce⟩

/-- `ExtHasAttrChain` agrees with `typeOfExtHasAttr`, capabilities up to `CapsEquiv`. -/
theorem extHasAttrChain_sound {syn b₀ env ty x a as c b cout}
    (h : ExtHasAttrChain syn b₀ env ty x a as c b cout) :
    ∀ {tx : TypedExpr}, tx.typeOf = ty → ChainSound tx x (a :: as) c env b cout := by
  induction h with
  | lastFound => rename_i _ hha; exact fun ht => chain_sound_last hha ht
  | lastAbsent => rename_i _ hha; exact fun ht => chain_sound_last hha ht
  | absent => rename_i _ hha _; exact fun ht => chain_sound_absent hha ht
  | restFf =>
    rename_i _ hha hnf hm hga _ ih
    exact fun ht => chain_sound_restFf hha hnf hm hga ih ht
  | restTt =>
    rename_i _ hha hnf hm hga _ hm₂ ih
    exact fun ht => chain_sound_restTt hha hnf hm hga ih hm₂ ht
  | restAnyBool =>
    rename_i _ hha hnf hm hga _ hm₂ ih
    exact fun ht => chain_sound_restAnyBool hha hnf hm hga ih hm₂ ht

/-! ## Soundness of `HasType`

Each rule has its own lemma, with the induction hypotheses as explicit hypotheses; `hasType_sound`
only dispatches to them. A lemma reduces the `typeOf` run on the expression to its typed operands,
then evaluates the helper (`typeOfUnaryApp`, `typeOfBinaryApp`, …) on their types. -/

/-- The conclusion of `hasType_sound`: `typeOf` succeeds, on the erasure of the input capabilities,
    with type `ty` and capabilities set-equal to the erasure of `cout`. -/
abbrev TypeOfSound (x : Expr) (c : TCaps) (env : TypeEnv) (ty : CedarType) (cout : TCaps) : Prop :=
  ∃ tx c', typeOf x (eraseCaps c) env = .ok (tx, c') ∧ tx.typeOf = ty ∧
    CapsEquiv (eraseCaps cout) c'

/-- The output capabilities of a `TypeOfSound` may be replaced by set-equal ones. -/
theorem TypeOfSound.of_equiv {x c env ty cout cout'} (h : TypeOfSound x c env ty cout)
    (he : CapsEquiv (eraseCaps cout') (eraseCaps cout)) : TypeOfSound x c env ty cout' :=
  have ⟨tx, c', hx, ht, hc⟩ := h
  ⟨tx, c', hx, ht, he.trans hc⟩

/-- An operand typed under the merged capabilities `c ∪ᶜᵃᵖ c₁` is typed under `c ∪ c₁'` too. -/
theorem typeOfSound_capMerge {x c c₁ c_c₁ c₁' env ty cout}
    (ih : TypeOfSound x c_c₁ env ty cout) (hm : CapMerge c c₁ c_c₁)
    (h₁ : CapsEquiv (eraseCaps c₁) c₁') :
    ∃ tx o', typeOf x (eraseCaps c ∪ c₁') env = .ok (tx, o') ∧ tx.typeOf = ty ∧
      CapsEquiv (eraseCaps cout) o' := by
  obtain ⟨tx, o, hx, htx, ho⟩ := ih
  obtain ⟨o', hx', ho'⟩ := typeOf_capsEquiv (capMerge_capsEquiv hm (.refl _) h₁) hx
  exact ⟨tx, o', hx', htx, ho.trans ho'⟩

theorem typeOfSound_unaryApp {op x₁ c env ty₁ oc₁ ty}
    (ih : TypeOfSound x₁ c env ty₁ oc₁)
    (h : ∀ {t₁ : TypedExpr}, t₁.typeOf = ty₁ → typeOfUnaryApp op t₁ = .ok (.unaryApp op t₁ ty, ∅)) :
    TypeOfSound (.unaryApp op x₁) c env ty [] := by
  obtain ⟨t₁, _, h₁, ht₁, _⟩ := ih
  exact ⟨.unaryApp op t₁ ty, ∅, by simp only [typeOf, h₁, Except.bind_ok, h ht₁], rfl, .refl _⟩

theorem typeOfSound_binaryApp {op x₁ x₂ c env ty₁ ty₂ oc₁ oc₂ ty}
    (ih₁ : TypeOfSound x₁ c env ty₁ oc₁) (ih₂ : TypeOfSound x₂ c env ty₂ oc₂)
    (h : ∀ {t₁ t₂ : TypedExpr}, t₁.typeOf = ty₁ → t₂.typeOf = ty₂ →
      typeOfBinaryApp op t₁ t₂ x₁ x₂ (eraseCaps c) env = .ok (.binaryApp op t₁ t₂ ty, ∅)) :
    TypeOfSound (.binaryApp op x₁ x₂) c env ty [] := by
  obtain ⟨t₁, _, h₁, ht₁, _⟩ := ih₁
  obtain ⟨t₂, _, h₂, ht₂, _⟩ := ih₂
  exact ⟨.binaryApp op t₁ t₂ ty, ∅, by simp only [typeOf, h₁, h₂, Except.bind_ok, h ht₁ ht₂], rfl,
    .refl _⟩

theorem typeOfSound_hasAttr {env x₁ a c ty₁ oc₁ b ci}
    (ih : TypeOfSound x₁ c env ty₁ oc₁) (h : HasAttrOn env ty₁ x₁ a c b ci) :
    TypeOfSound (.hasAttr x₁ a) c env (.bool b) ci := by
  obtain ⟨t₁, _, h₁, ht₁, _⟩ := ih
  exact ⟨.hasAttr t₁ a (.bool b), eraseCaps ci, by simp only [typeOf, h₁, Except.bind_ok,
    hasAttrOn_sound h ht₁], rfl, .refl _⟩

theorem typeOfSound_getAttr {env x₁ a c ty₁ oc₁ aty}
    (ih : TypeOfSound x₁ c env ty₁ oc₁) (h : GetAttrOn env ty₁ x₁ a c aty) :
    TypeOfSound (.getAttr x₁ a) c env aty [] := by
  obtain ⟨t₁, _, h₁, ht₁, _⟩ := ih
  exact ⟨.getAttr t₁ a aty, ∅, by simp only [typeOf, h₁, Except.bind_ok,
    getAttrOn_sound h ht₁], rfl, .refl _⟩

theorem hasAttrInRecord_bool_ty {rty x a c k ty ci}
    (h : HasAttrInRecord rty x a c k ty ci) : ∃ b, ty = .bool b := by
  cases h <;> exact ⟨_, rfl⟩

/-- An action type (absent from `ets`) descends from `ety₂` only through `maybeDescendentOf`. -/
theorem descendentOf_action_false {ets acts reqty} {ety₁ ety₂ : EntityType}
    (hnc : MapNotContainsKey ety₁ ets) (hne : ety₁ ≠ ety₂)
    (hnmd : ¬ MaybeActionDescendentOf acts ety₁ ety₂) (hnd : (acts.toList.map Prod.fst).Nodup) :
    TypeEnv.descendentOf ⟨ets, acts, reqty⟩ ety₁ ety₂ = false := by
  simp only [TypeEnv.descendentOf, ite_eq_right hne, mapNotContainsKey_find? hnc]
  exact Bool.eq_false_iff.mpr (fun h => hnmd (maybeActionDescendentOf_complete hnd h))

theorem contains_of_mapContains {acts : ActionSchema} {uid : EntityUID} {entry}
    (hmc : MapContains uid entry acts) : acts.contains uid = true := by
  simp [ActionSchema.contains, mapContains_find? hmc]

/-- The action literal of an `IsActionLitMemSet` is declared, and the set is of UID literals. -/
theorem isActionLitMemSet_inv {uid₁ : EntityUID} {xs : List Expr} {acts : ActionSchema}
    (h : IsActionLitMemSet (.lit (.entityUID uid₁)) (.set xs) acts) :
    (∃ entry, MapContains uid₁ entry acts) ∧ ∃ uids, xs.mapM entityUID? = some uids := by
  cases h with
  | mk _ _ _ _ e hmc hl =>
    exact ⟨⟨e, hmc⟩, mapM_entityUID?_all_lits (entityUIDLits_iff.mp ⟨_, hl⟩)⟩

/-! ### Literals, variables and unary operators -/

theorem sound_litBoolTrue {c env} : TypeOfSound (.lit (.bool true)) c env (.bool .tt) [] :=
  ⟨_, [], by simp only [typeOf, typeOfLit, ok, Function.comp_apply]; rfl, rfl, .refl _⟩

theorem sound_litBoolFalse {c env} : TypeOfSound (.lit (.bool false)) c env (.bool .ff) [] :=
  ⟨_, [], by simp only [typeOf, typeOfLit, ok, Function.comp_apply]; rfl, rfl, .refl _⟩

theorem sound_litInt {i c env} : TypeOfSound (.lit (.int i)) c env .int [] :=
  ⟨_, [], by simp only [typeOf, typeOfLit, ok, Function.comp_apply]; rfl, rfl, .refl _⟩

theorem sound_litString {s c env} : TypeOfSound (.lit (.string s)) c env .string [] :=
  ⟨_, [], by simp only [typeOf, typeOfLit, ok, Function.comp_apply]; rfl, rfl, .refl _⟩

theorem sound_litEntity {ety eid c ets acts reqty} (h : ValidEntityUID ety eid ets acts) :
    TypeOfSound (.lit (.entityUID ⟨ety, eid⟩)) c ⟨ets, acts, reqty⟩ (.entity ety) [] :=
  ⟨.lit (.entityUID ⟨ety, eid⟩) (.entity ety), [], by simp [typeOf, typeOfLit, validEntityUID_lit h, ok],
    rfl, .refl _⟩

theorem sound_varPrincipal {c ets acts princ action resource ctx} :
    TypeOfSound (.var .principal) c ⟨ets, acts, ⟨princ, action, resource, ctx⟩⟩ (.entity princ) [] :=
  ⟨_, [], by simp only [typeOf, typeOfVar, ok, Function.comp_apply]; rfl, rfl, .refl _⟩

theorem sound_varAction {c ets acts princ actionTy actionEid resource ctx} :
    TypeOfSound (.var .action) c ⟨ets, acts, ⟨princ, ⟨actionTy, actionEid⟩, resource, ctx⟩⟩
      (.entity actionTy) [] :=
  ⟨_, [], by simp only [typeOf, typeOfVar, ok, Function.comp_apply]; rfl, rfl, .refl _⟩

theorem sound_varResource {c ets acts princ action resource ctx} :
    TypeOfSound (.var .resource) c ⟨ets, acts, ⟨princ, action, resource, ctx⟩⟩ (.entity resource) [] :=
  ⟨_, [], by simp only [typeOf, typeOfVar, ok, Function.comp_apply]; rfl, rfl, .refl _⟩

theorem sound_varContext {c ets acts princ action resource ctx} :
    TypeOfSound (.var .context) c ⟨ets, acts, ⟨princ, action, resource, ctx⟩⟩ (.record ctx) [] :=
  ⟨_, [], by simp only [typeOf, typeOfVar, ok, Function.comp_apply]; rfl, rfl, .refl _⟩

theorem sound_unaryAppNotTt {x₁ c env oc₁} (ih : TypeOfSound x₁ c env (.bool .tt) oc₁) :
    TypeOfSound (.unaryApp .not x₁) c env (.bool .ff) [] :=
  typeOfSound_unaryApp ih fun ht => by simp only [typeOfUnaryApp, ht, BoolType.not, ok, Function.comp_apply]

theorem sound_unaryAppNotFf {x₁ c env oc₁} (ih : TypeOfSound x₁ c env (.bool .ff) oc₁) :
    TypeOfSound (.unaryApp .not x₁) c env (.bool .tt) [] :=
  typeOfSound_unaryApp ih fun ht => by simp only [typeOfUnaryApp, ht, BoolType.not, ok, Function.comp_apply]

theorem sound_unaryAppNotAny {x₁ c env oc₁} (ih : TypeOfSound x₁ c env (.bool .anyBool) oc₁) :
    TypeOfSound (.unaryApp .not x₁) c env (.bool .anyBool) [] :=
  typeOfSound_unaryApp ih fun ht => by simp only [typeOfUnaryApp, ht, BoolType.not, ok, Function.comp_apply]

theorem sound_unaryAppNeg {x₁ c env oc₁} (ih : TypeOfSound x₁ c env .int oc₁) :
    TypeOfSound (.unaryApp .neg x₁) c env .int [] :=
  typeOfSound_unaryApp ih fun ht => by simp only [typeOfUnaryApp, ht, ok, Function.comp_apply]

theorem sound_unaryAppIsEmpty {x₁ c env elemTy oc₁} (ih : TypeOfSound x₁ c env (.set elemTy) oc₁) :
    TypeOfSound (.unaryApp .isEmpty x₁) c env (.bool .anyBool) [] :=
  typeOfSound_unaryApp ih fun ht => by simp only [typeOfUnaryApp, ht, ok, Function.comp_apply]

theorem sound_unaryAppLike {pat x₁ c env oc₁} (ih : TypeOfSound x₁ c env .string oc₁) :
    TypeOfSound (.unaryApp (.like pat) x₁) c env (.bool .anyBool) [] :=
  typeOfSound_unaryApp ih fun ht => by simp only [typeOfUnaryApp, ht, ok, Function.comp_apply]

theorem sound_unaryAppIsTrue {ety x₁ c env oc₁} (ih : TypeOfSound x₁ c env (.entity ety) oc₁) :
    TypeOfSound (.unaryApp (.is ety) x₁) c env (.bool .tt) [] :=
  typeOfSound_unaryApp ih fun ht => by simp [typeOfUnaryApp, ht, ok]

theorem sound_unaryAppIsFalse {ety₁ ety₂ x₁ c env oc₁} (hne : ety₁ ≠ ety₂)
    (ih : TypeOfSound x₁ c env (.entity ety₂) oc₁) :
    TypeOfSound (.unaryApp (.is ety₁) x₁) c env (.bool .ff) [] :=
  typeOfSound_unaryApp ih fun ht => by simp [typeOfUnaryApp, ht, ok, hne]

/-! ### Equality, comparison, arithmetic and set operators -/

theorem sound_binaryAppEqLitSame {p c env ty oc₁} (ih : TypeOfSound (.lit p) c env ty oc₁) :
    TypeOfSound (.binaryApp .eq (.lit p) (.lit p)) c env (.bool .tt) [] :=
  typeOfSound_binaryApp ih ih fun _ _ => by simp [typeOfBinaryApp, typeOfEq, ok]

theorem sound_binaryAppEqLitDiff {p₁ p₂ c env ty₁ ty₂ oc₁ oc₂} (hne : PrimNeq p₁ p₂)
    (ih₁ : TypeOfSound (.lit p₁) c env ty₁ oc₁) (ih₂ : TypeOfSound (.lit p₂) c env ty₂ oc₂) :
    TypeOfSound (.binaryApp .eq (.lit p₁) (.lit p₂)) c env (.bool .ff) [] :=
  typeOfSound_binaryApp ih₁ ih₂ fun _ _ => by
    simp [typeOfBinaryApp, typeOfEq, ok, beq_eq_false_iff_ne.mpr (primNeq_ne hne)]

theorem sound_binaryAppEqNonLitLub {x₁ x₂ c env t₁ t₂ lubTy oc₁ oc₂} (hlub : Lub t₁ t₂ lubTy)
    (ih₁ : TypeOfSound x₁ c env t₁ oc₁) (ih₂ : TypeOfSound x₂ c env t₂ oc₂)
    (hnl : ¬ BothLit x₁ x₂) : TypeOfSound (.binaryApp .eq x₁ x₂) c env (.bool .anyBool) [] :=
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by
    simp only [typeOfBinaryApp]
    unfold typeOfEq
    split
    · exact absurd (BothLit.mk _ _) hnl
    · simp [ht1, ht2, lub_sound hlub, ok]

theorem sound_binaryAppEqEntityDiff {x₁ x₂ c env ety₁ ety₂ oc₁ oc₂} (hne : ety₁ ≠ ety₂)
    (ih₁ : TypeOfSound x₁ c env (.entity ety₁) oc₁) (ih₂ : TypeOfSound x₂ c env (.entity ety₂) oc₂)
    (hnl : ¬ BothLit x₁ x₂) : TypeOfSound (.binaryApp .eq x₁ x₂) c env (.bool .ff) [] :=
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by
    simp only [typeOfBinaryApp]
    unfold typeOfEq
    split
    · exact absurd (BothLit.mk _ _) hnl
    · simp [ht1, ht2, lub_entity_ne hne, ok]

theorem sound_binaryAppLessInt {x₁ x₂ c env oc₁ oc₂} (ih₁ : TypeOfSound x₁ c env .int oc₁)
    (ih₂ : TypeOfSound x₂ c env .int oc₂) :
    TypeOfSound (.binaryApp .less x₁ x₂) c env (.bool .anyBool) [] :=
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by simp only [typeOfBinaryApp, ht1, ht2, ok]

theorem sound_binaryAppLessDatetime {x₁ x₂ c env oc₁ oc₂}
    (ih₁ : TypeOfSound x₁ c env (.ext .datetime) oc₁)
    (ih₂ : TypeOfSound x₂ c env (.ext .datetime) oc₂) :
    TypeOfSound (.binaryApp .less x₁ x₂) c env (.bool .anyBool) [] :=
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by simp only [typeOfBinaryApp, ht1, ht2, ok]

theorem sound_binaryAppLessDuration {x₁ x₂ c env oc₁ oc₂}
    (ih₁ : TypeOfSound x₁ c env (.ext .duration) oc₁)
    (ih₂ : TypeOfSound x₂ c env (.ext .duration) oc₂) :
    TypeOfSound (.binaryApp .less x₁ x₂) c env (.bool .anyBool) [] :=
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by simp only [typeOfBinaryApp, ht1, ht2, ok]

theorem sound_binaryAppLessEqInt {x₁ x₂ c env oc₁ oc₂} (ih₁ : TypeOfSound x₁ c env .int oc₁)
    (ih₂ : TypeOfSound x₂ c env .int oc₂) :
    TypeOfSound (.binaryApp .lessEq x₁ x₂) c env (.bool .anyBool) [] :=
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by simp only [typeOfBinaryApp, ht1, ht2, ok]

theorem sound_binaryAppLessEqDatetime {x₁ x₂ c env oc₁ oc₂}
    (ih₁ : TypeOfSound x₁ c env (.ext .datetime) oc₁)
    (ih₂ : TypeOfSound x₂ c env (.ext .datetime) oc₂) :
    TypeOfSound (.binaryApp .lessEq x₁ x₂) c env (.bool .anyBool) [] :=
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by simp only [typeOfBinaryApp, ht1, ht2, ok]

theorem sound_binaryAppLessEqDuration {x₁ x₂ c env oc₁ oc₂}
    (ih₁ : TypeOfSound x₁ c env (.ext .duration) oc₁)
    (ih₂ : TypeOfSound x₂ c env (.ext .duration) oc₂) :
    TypeOfSound (.binaryApp .lessEq x₁ x₂) c env (.bool .anyBool) [] :=
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by simp only [typeOfBinaryApp, ht1, ht2, ok]

theorem sound_binaryAppAdd {x₁ x₂ c env oc₁ oc₂} (ih₁ : TypeOfSound x₁ c env .int oc₁)
    (ih₂ : TypeOfSound x₂ c env .int oc₂) : TypeOfSound (.binaryApp .add x₁ x₂) c env .int [] :=
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by simp only [typeOfBinaryApp, ht1, ht2, ok]

theorem sound_binaryAppSub {x₁ x₂ c env oc₁ oc₂} (ih₁ : TypeOfSound x₁ c env .int oc₁)
    (ih₂ : TypeOfSound x₂ c env .int oc₂) : TypeOfSound (.binaryApp .sub x₁ x₂) c env .int [] :=
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by simp only [typeOfBinaryApp, ht1, ht2, ok]

theorem sound_binaryAppMul {x₁ x₂ c env oc₁ oc₂} (ih₁ : TypeOfSound x₁ c env .int oc₁)
    (ih₂ : TypeOfSound x₂ c env .int oc₂) : TypeOfSound (.binaryApp .mul x₁ x₂) c env .int [] :=
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by simp only [typeOfBinaryApp, ht1, ht2, ok]

theorem sound_binaryAppContains {x₁ x₂ c env t₂ elemTy oc₁ oc₂} (hlub : LubCompat t₂ elemTy)
    (ih₁ : TypeOfSound x₁ c env (.set elemTy) oc₁) (ih₂ : TypeOfSound x₂ c env t₂ oc₂) :
    TypeOfSound (.binaryApp .contains x₁ x₂) c env (.bool .anyBool) [] :=
  have ⟨_, hlt⟩ := lubCompat_lub? hlub
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by
    simp only [typeOfBinaryApp, ht1, ht2, ifLubThenBool, hlt, Except.bind_ok, ok]

theorem sound_binaryAppContainsAll {x₁ x₂ c env elemTy₁ elemTy₂ oc₁ oc₂}
    (hlub : LubCompat elemTy₁ elemTy₂)
    (ih₁ : TypeOfSound x₁ c env (.set elemTy₁) oc₁) (ih₂ : TypeOfSound x₂ c env (.set elemTy₂) oc₂) :
    TypeOfSound (.binaryApp .containsAll x₁ x₂) c env (.bool .anyBool) [] :=
  have ⟨_, hlt⟩ := lubCompat_lub? hlub
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by
    simp only [typeOfBinaryApp, ht1, ht2, ifLubThenBool, hlt, Except.bind_ok, ok]

theorem sound_binaryAppContainsAny {x₁ x₂ c env elemTy₁ elemTy₂ oc₁ oc₂}
    (hlub : LubCompat elemTy₁ elemTy₂)
    (ih₁ : TypeOfSound x₁ c env (.set elemTy₁) oc₁) (ih₂ : TypeOfSound x₂ c env (.set elemTy₂) oc₂) :
    TypeOfSound (.binaryApp .containsAny x₁ x₂) c env (.bool .anyBool) [] :=
  have ⟨_, hlt⟩ := lubCompat_lub? hlub
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by
    simp only [typeOfBinaryApp, ht1, ht2, ifLubThenBool, hlt, Except.bind_ok, ok]

/-! ### Membership -/

theorem sound_binaryAppMemEntityEntity {x₁ x₂ c ets acts reqty ety₁ ety₂ oc₁ oc₂}
    (hd : DescendentOf ets acts ety₁ ety₂) (hnal : ¬ IsActionLitMem x₁ x₂ acts)
    (ih₁ : TypeOfSound x₁ c ⟨ets, acts, reqty⟩ (.entity ety₁) oc₁)
    (ih₂ : TypeOfSound x₂ c ⟨ets, acts, reqty⟩ (.entity ety₂) oc₂) :
    TypeOfSound (.binaryApp .mem x₁ x₂) c ⟨ets, acts, reqty⟩ (.bool .anyBool) [] :=
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by
    simp only [typeOfBinaryApp, ht1, ht2, typeOfInₑ_fallback (env := ⟨ets, acts, reqty⟩) hnal,
      descendentOf_sound hd, ite_true, ok]

theorem sound_binaryAppMemEntitySet {x₁ x₂ c ets acts reqty ety₁ ety₂ oc₁ oc₂}
    (hd : DescendentOf ets acts ety₁ ety₂) (hnal : ¬ IsActionLitMemSet x₁ x₂ acts)
    (ih₁ : TypeOfSound x₁ c ⟨ets, acts, reqty⟩ (.entity ety₁) oc₁)
    (ih₂ : TypeOfSound x₂ c ⟨ets, acts, reqty⟩ (.set (.entity ety₂)) oc₂) :
    TypeOfSound (.binaryApp .mem x₁ x₂) c ⟨ets, acts, reqty⟩ (.bool .anyBool) [] :=
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by
    simp only [typeOfBinaryApp, ht1, ht2, typeOfInₛ_fallback (env := ⟨ets, acts, reqty⟩) hnal,
      descendentOf_sound hd, ite_true, ok]

theorem sound_binaryAppMemEntityEntityFf {x₁ x₂ c ets acts reqty ety₁ ety₂ oc₁ oc₂}
    (hnd : NotDescendentOf ets acts ety₁ ety₂) (hnal : ¬ IsActionLitMem x₁ x₂ acts)
    (ih₁ : TypeOfSound x₁ c ⟨ets, acts, reqty⟩ (.entity ety₁) oc₁)
    (ih₂ : TypeOfSound x₂ c ⟨ets, acts, reqty⟩ (.entity ety₂) oc₂) :
    TypeOfSound (.binaryApp .mem x₁ x₂) c ⟨ets, acts, reqty⟩ (.bool .ff) [] :=
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by
    simp only [typeOfBinaryApp, ht1, ht2, typeOfInₑ_fallback (env := ⟨ets, acts, reqty⟩) hnal,
      notDescendentOf_sound hnd, Bool.false_eq_true, ite_false, ok]

theorem sound_binaryAppMemEntitySetFf {x₁ x₂ c ets acts reqty ety₁ ety₂ oc₁ oc₂}
    (hnd : NotDescendentOf ets acts ety₁ ety₂) (hnal : ¬ IsActionLitMemSet x₁ x₂ acts)
    (ih₁ : TypeOfSound x₁ c ⟨ets, acts, reqty⟩ (.entity ety₁) oc₁)
    (ih₂ : TypeOfSound x₂ c ⟨ets, acts, reqty⟩ (.set (.entity ety₂)) oc₂) :
    TypeOfSound (.binaryApp .mem x₁ x₂) c ⟨ets, acts, reqty⟩ (.bool .ff) [] :=
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by
    simp only [typeOfBinaryApp, ht1, ht2, typeOfInₛ_fallback (env := ⟨ets, acts, reqty⟩) hnal,
      notDescendentOf_sound hnd, Bool.false_eq_true, ite_false, ok]

theorem sound_binaryAppMemActionEntityFf {x₁ x₂ c ets acts reqty ety₁ ety₂ oc₁ oc₂}
    (hwf : EnvAssumptions ⟨ets, acts, reqty⟩)
    (hnc : MapNotContainsKey ety₁ ets) (hne : ety₁ ≠ ety₂) (hnmd : ¬ MaybeActionDescendentOf acts ety₁ ety₂)
    (hnal : ¬ IsActionLitMem x₁ x₂ acts)
    (ih₁ : TypeOfSound x₁ c ⟨ets, acts, reqty⟩ (.entity ety₁) oc₁)
    (ih₂ : TypeOfSound x₂ c ⟨ets, acts, reqty⟩ (.entity ety₂) oc₂) :
    TypeOfSound (.binaryApp .mem x₁ x₂) c ⟨ets, acts, reqty⟩ (.bool .ff) [] :=
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by
    simp only [typeOfBinaryApp, ht1, ht2, typeOfInₑ_fallback (env := ⟨ets, acts, reqty⟩) hnal,
      descendentOf_action_false hnc hne hnmd hwf.acts_keys_nodup, Bool.false_eq_true, ite_false, ok]

theorem sound_binaryAppMemActionSetFf {x₁ x₂ c ets acts reqty ety₁ ety₂ oc₁ oc₂}
    (hwf : EnvAssumptions ⟨ets, acts, reqty⟩)
    (hnc : MapNotContainsKey ety₁ ets) (hne : ety₁ ≠ ety₂) (hnmd : ¬ MaybeActionDescendentOf acts ety₁ ety₂)
    (hnal : ¬ IsActionLitMemSet x₁ x₂ acts)
    (ih₁ : TypeOfSound x₁ c ⟨ets, acts, reqty⟩ (.entity ety₁) oc₁)
    (ih₂ : TypeOfSound x₂ c ⟨ets, acts, reqty⟩ (.set (.entity ety₂)) oc₂) :
    TypeOfSound (.binaryApp .mem x₁ x₂) c ⟨ets, acts, reqty⟩ (.bool .ff) [] :=
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by
    simp only [typeOfBinaryApp, ht1, ht2, typeOfInₛ_fallback (env := ⟨ets, acts, reqty⟩) hnal,
      descendentOf_action_false hnc hne hnmd hwf.acts_keys_nodup, Bool.false_eq_true, ite_false, ok]

theorem sound_binaryAppMemActionLitTt {uid₁ uid₂ c ets acts reqty oc₁ oc₂}
    (hdesc : ActionDescendentOf acts uid₁ uid₂)
    (ih₁ : TypeOfSound (.lit (.entityUID uid₁)) c ⟨ets, acts, reqty⟩ (.entity uid₁.ty) oc₁)
    (ih₂ : TypeOfSound (.lit (.entityUID uid₂)) c ⟨ets, acts, reqty⟩ (.entity uid₂.ty) oc₂) :
    TypeOfSound (.binaryApp .mem (.lit (.entityUID uid₁)) (.lit (.entityUID uid₂))) c
      ⟨ets, acts, reqty⟩ (.bool .tt) [] :=
  have ⟨entry, hmc⟩ : ∃ e, MapContains uid₁ e acts := by
    cases hdesc <;> exact ⟨_, by assumption⟩
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by
    simp [typeOfBinaryApp, ht1, ht2, typeOfInₑ, actionUID?, entityUID?,
      contains_of_mapContains hmc, actionDescendentOf_sound hdesc, ok]

theorem sound_binaryAppMemActionLitFf {uid₁ uid₂ c ets acts reqty oc₁ oc₂}
    (hdesc : NotActionDescendentOf acts uid₁ uid₂)
    (ih₁ : TypeOfSound (.lit (.entityUID uid₁)) c ⟨ets, acts, reqty⟩ (.entity uid₁.ty) oc₁)
    (ih₂ : TypeOfSound (.lit (.entityUID uid₂)) c ⟨ets, acts, reqty⟩ (.entity uid₂.ty) oc₂) :
    TypeOfSound (.binaryApp .mem (.lit (.entityUID uid₁)) (.lit (.entityUID uid₂))) c
      ⟨ets, acts, reqty⟩ (.bool .ff) [] :=
  have ⟨entry, hmc⟩ : ∃ e, MapContains uid₁ e acts := by
    cases hdesc with | diff _ _ hmc _ => exact ⟨_, hmc⟩
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by
    simp [typeOfBinaryApp, ht1, ht2, typeOfInₑ, actionUID?, entityUID?,
      contains_of_mapContains hmc, notActionDescendentOf_sound hdesc, ok]

theorem sound_binaryAppMemActionLitSetTt {uid₁ xs c ets acts reqty ety₂ oc₁ oc₂}
    (hmem : IsActionLitMemSet (.lit (.entityUID uid₁)) (.set xs) acts) (hin : ActionInSet acts uid₁ xs)
    (ih₁ : TypeOfSound (.lit (.entityUID uid₁)) c ⟨ets, acts, reqty⟩ (.entity uid₁.ty) oc₁)
    (ih₂ : TypeOfSound (.set xs) c ⟨ets, acts, reqty⟩ (.set (.entity ety₂)) oc₂) :
    TypeOfSound (.binaryApp .mem (.lit (.entityUID uid₁)) (.set xs)) c ⟨ets, acts, reqty⟩
      (.bool .tt) [] :=
  have ⟨⟨entry, hmc⟩, uids, huids⟩ := isActionLitMemSet_inv hmem
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by
    simp [typeOfBinaryApp, ht1, ht2, typeOfInₛ, actionUID?, entityUID?, entityUIDs?,
      contains_of_mapContains hmc, huids, actionInSet_any hin huids, ok]

theorem sound_binaryAppMemActionLitSetFf {uid₁ xs c ets acts reqty ety₂ oc₁ oc₂}
    (hmem : IsActionLitMemSet (.lit (.entityUID uid₁)) (.set xs) acts) (hnin : ¬ ActionInSet acts uid₁ xs)
    (ih₁ : TypeOfSound (.lit (.entityUID uid₁)) c ⟨ets, acts, reqty⟩ (.entity uid₁.ty) oc₁)
    (ih₂ : TypeOfSound (.set xs) c ⟨ets, acts, reqty⟩ (.set (.entity ety₂)) oc₂) :
    TypeOfSound (.binaryApp .mem (.lit (.entityUID uid₁)) (.set xs)) c ⟨ets, acts, reqty⟩
      (.bool .ff) [] := by
  obtain ⟨⟨entry, hmc⟩, uids, huids⟩ := isActionLitMemSet_inv hmem
  have hany : uids.any (fun u => acts.descendentOf uid₁ u) = false := by
    by_contra hne
    simp only [Bool.not_eq_false, List.any_eq_true] at hne
    obtain ⟨u, hu, hdesc⟩ := hne
    exact hnin (actionInSet_of_mem huids hu (descendentOf_actionDescendentOf hmc hdesc))
  exact typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by
    simp [typeOfBinaryApp, ht1, ht2, typeOfInₛ, actionUID?, entityUID?, entityUIDs?,
      contains_of_mapContains hmc, huids, hany, ok]

/-! ### Tags -/

theorem sound_hasTagAnyBool {x₁ x₂ c ets acts reqty ety ty S oc₁ oc₂}
    (htags : HasTagSchema ets ety ty) (hcap : ¬ CapTagMem x₁ x₂ c)
    (ih₁ : TypeOfSound x₁ c ⟨ets, acts, reqty⟩ (.entity ety) oc₁)
    (ih₂ : TypeOfSound x₂ c ⟨ets, acts, reqty⟩ .string oc₂) :
    TypeOfSound (.binaryApp .hasTag x₁ x₂) c ⟨ets, acts, reqty⟩ (.bool .anyBool)
      [(x₁, .tag x₂ ety S)] := by
  obtain ⟨t1, _, h1, ht1, _⟩ := ih₁
  obtain ⟨t2, _, h2, ht2, _⟩ := ih₂
  have hcap : (x₁, Key.tag x₂) ∉ eraseCaps c := fun hm => hcap (capTagMem_iff.mpr hm)
  exact ⟨.binaryApp .hasTag t1 t2 (.bool .anyBool), Capabilities.singleton x₁ (.tag x₂),
    by simp only [typeOf, h1, h2, Except.bind_ok, typeOfBinaryApp, ht1, ht2, typeOfHasTag,
      hasTagSchema_tags? htags, ite_eq_right hcap, ok], rfl, .refl _⟩

theorem sound_hasTagTt {x₁ x₂ c ets acts reqty ety ty oc₁ oc₂}
    (hcap : CapTagMem x₁ x₂ c) (htags : HasTagSchema ets ety ty)
    (ih₁ : TypeOfSound x₁ c ⟨ets, acts, reqty⟩ (.entity ety) oc₁)
    (ih₂ : TypeOfSound x₂ c ⟨ets, acts, reqty⟩ .string oc₂) :
    TypeOfSound (.binaryApp .hasTag x₁ x₂) c ⟨ets, acts, reqty⟩ (.bool .tt) [] :=
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by
    simp only [typeOfBinaryApp, ht1, ht2, typeOfHasTag, hasTagSchema_tags? htags,
      ite_eq_left (capTagMem_iff.mp hcap), Except.bind_ok, ok]

theorem sound_hasTagFf {x₁ x₂ c ets acts reqty ety oc₁ oc₂} (hnt : NoTags ets ety)
    (ih₁ : TypeOfSound x₁ c ⟨ets, acts, reqty⟩ (.entity ety) oc₁)
    (ih₂ : TypeOfSound x₂ c ⟨ets, acts, reqty⟩ .string oc₂) :
    TypeOfSound (.binaryApp .hasTag x₁ x₂) c ⟨ets, acts, reqty⟩ (.bool .ff) [] :=
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by
    simp only [typeOfBinaryApp, ht1, ht2, typeOfHasTag, noTags_tags? hnt, Except.bind_ok, ok]

theorem sound_hasTagActionFf {x₁ x₂ c ets acts reqty ety eid entry oc₁ oc₂}
    (hnc : MapNotContainsKey ety ets) (hpk : MapContainsPairKey ety eid entry acts)
    (ih₁ : TypeOfSound x₁ c ⟨ets, acts, reqty⟩ (.entity ety) oc₁)
    (ih₂ : TypeOfSound x₂ c ⟨ets, acts, reqty⟩ .string oc₂) :
    TypeOfSound (.binaryApp .hasTag x₁ x₂) c ⟨ets, acts, reqty⟩ (.bool .ff) [] :=
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by
    simp only [typeOfBinaryApp, ht1, ht2, typeOfHasTag, EntitySchema.tags?,
      mapNotContainsKey_find? hnc, Option.map, mapContainsPairKey_actionType? hpk, ite_true,
      Except.bind_ok, ok]

theorem sound_getTag {x₁ x₂ c ets acts reqty ety ty oc₁ oc₂}
    (hcap : CapTagMem x₁ x₂ c) (htags : HasTagSchema ets ety ty)
    (ih₁ : TypeOfSound x₁ c ⟨ets, acts, reqty⟩ (.entity ety) oc₁)
    (ih₂ : TypeOfSound x₂ c ⟨ets, acts, reqty⟩ .string oc₂) :
    TypeOfSound (.binaryApp .getTag x₁ x₂) c ⟨ets, acts, reqty⟩ ty [] :=
  typeOfSound_binaryApp ih₁ ih₂ fun ht1 ht2 => by
    simp only [typeOfBinaryApp, ht1, ht2, typeOfGetTag, hasTagSchema_tags? htags,
      ite_eq_left (capTagMem_iff.mp hcap), Except.bind_ok, ok]

/-! ### Conditionals and connectives -/

/-- `ite` on a `.tt` condition. -/
theorem sound_iteTt {x₁ x₂ x₃ c env c₁ c_c₁ t₂ c₂ cout}
    (ih₁ : TypeOfSound x₁ c env (.bool .tt) c₁) (hm : CapMerge c c₁ c_c₁)
    (ih₂ : TypeOfSound x₂ c_c₁ env t₂ c₂) (hout : CapMerge c₁ c₂ cout) :
    TypeOfSound (.ite x₁ x₂ x₃) c env t₂ cout := by
  obtain ⟨t1, cc1', h1, ht1, hcc1⟩ := ih₁
  obtain ⟨tt2, cc2', h2, ht2, hcc2⟩ := typeOfSound_capMerge ih₂ hm hcc1
  exact ⟨.ite t1 tt2 tt2 tt2.typeOf, cc1' ∪ cc2',
    by simp only [typeOf, h1, Except.bind_ok, typeOfIf, ht1, h2, ok], ht2,
    capMerge_capsEquiv hout hcc1 hcc2⟩

/-- `ite` on a `.ff` condition. -/
theorem sound_iteFf {x₁ x₂ x₃ c env c₁ t₃ c₃}
    (ih₁ : TypeOfSound x₁ c env (.bool .ff) c₁) (ih₃ : TypeOfSound x₃ c env t₃ c₃) :
    TypeOfSound (.ite x₁ x₂ x₃) c env t₃ c₃ := by
  obtain ⟨t1, _, h1, ht1, _⟩ := ih₁
  obtain ⟨t3, c3', h3, ht3, hcc3⟩ := ih₃
  exact ⟨.ite t1 t3 t3 t3.typeOf, c3',
    by simp only [typeOf, h1, Except.bind_ok, typeOfIf, ht1, h3, ok], ht3, hcc3⟩

/-- `ite` on an `anyBool` condition. -/
theorem sound_iteAnyBool {x₁ x₂ x₃ c env c₁ c_c₁ t₂ c₂ t₃ c₃ lubTy c₁₂}
    (ih₁ : TypeOfSound x₁ c env (.bool .anyBool) c₁) (hm : CapMerge c c₁ c_c₁)
    (ih₂ : TypeOfSound x₂ c_c₁ env t₂ c₂) (ih₃ : TypeOfSound x₃ c env t₃ c₃)
    (hlub : Lub t₂ t₃ lubTy) (hout : CapMerge c₁ c₂ c₁₂) :
    TypeOfSound (.ite x₁ x₂ x₃) c env lubTy (capIntersect c₁₂ c₃) := by
  obtain ⟨t1, cc1', h1, ht1, hcc1⟩ := ih₁
  obtain ⟨tt2, cc2', h2, ht2, hcc2⟩ := typeOfSound_capMerge ih₂ hm hcc1
  obtain ⟨t3, c3', h3, ht3, hcc3⟩ := ih₃
  exact ⟨.ite t1 tt2 t3 lubTy, (cc1' ∪ cc2') ∩ c3',
    by simp only [typeOf, h1, Except.bind_ok, typeOfIf, ht1, h2, h3, ht2, ht3, lub_sound hlub, ok],
    rfl, (capIntersect_capsEquiv_inter c₁₂ c₃).trans
      (.inter (capMerge_capsEquiv hout hcc1 hcc2) hcc3)⟩

theorem sound_andShort {x₁ x₂ c env c₁} (ih : TypeOfSound x₁ c env (.bool .ff) c₁) :
    TypeOfSound (.and x₁ x₂) c env (.bool .ff) [] := by
  obtain ⟨t1, _, h1, ht1, _⟩ := ih
  exact ⟨t1, ∅, by simp only [typeOf, h1, Except.bind_ok, typeOfAnd, ht1, ok], ht1, .refl _⟩

/-- `and` of `.tt` and `.ff`. -/
theorem sound_andTtFf {x₁ x₂ c env c₁ c_c₁ c₂}
    (ih₁ : TypeOfSound x₁ c env (.bool .tt) c₁) (hm : CapMerge c c₁ c_c₁)
    (ih₂ : TypeOfSound x₂ c_c₁ env (.bool .ff) c₂) :
    TypeOfSound (.and x₁ x₂) c env (.bool .ff) [] := by
  obtain ⟨t1, _, h1, ht1, hcc1⟩ := ih₁
  obtain ⟨t2, _, h2, ht2, _⟩ := typeOfSound_capMerge ih₂ hm hcc1
  exact ⟨.and t1 t2 (.bool .ff), ∅, by simp only [typeOf, h1, Except.bind_ok, typeOfAnd, ht1, h2, ht2, ok],
    rfl, .refl _⟩

/-- `and` of `anyBool` and `.ff`. -/
theorem sound_andAnyFf {x₁ x₂ c env c₁ c_c₁ c₂}
    (ih₁ : TypeOfSound x₁ c env (.bool .anyBool) c₁) (hm : CapMerge c c₁ c_c₁)
    (ih₂ : TypeOfSound x₂ c_c₁ env (.bool .ff) c₂) :
    TypeOfSound (.and x₁ x₂) c env (.bool .ff) [] := by
  obtain ⟨t1, _, h1, ht1, hcc1⟩ := ih₁
  obtain ⟨t2, _, h2, ht2, _⟩ := typeOfSound_capMerge ih₂ hm hcc1
  exact ⟨.and t1 t2 (.bool .ff), ∅, by simp only [typeOf, h1, Except.bind_ok, typeOfAnd, ht1, h2, ht2, ok],
    rfl, .refl _⟩

/-- `and` of `.tt` and `.tt`. -/
theorem sound_andTtTt {x₁ x₂ c env c₁ c_c₁ c₂ cout}
    (ih₁ : TypeOfSound x₁ c env (.bool .tt) c₁) (hm : CapMerge c c₁ c_c₁)
    (ih₂ : TypeOfSound x₂ c_c₁ env (.bool .tt) c₂) (hout : CapMerge c₁ c₂ cout) :
    TypeOfSound (.and x₁ x₂) c env (.bool .tt) cout := by
  obtain ⟨t1, cc1', h1, ht1, hcc1⟩ := ih₁
  obtain ⟨t2, cc2', h2, ht2, hcc2⟩ := typeOfSound_capMerge ih₂ hm hcc1
  exact ⟨.and t1 t2 (.bool .tt), cc1' ∪ cc2',
    by simp only [typeOf, h1, Except.bind_ok, typeOfAnd, ht1, h2, ht2, ok], rfl,
    capMerge_capsEquiv hout hcc1 hcc2⟩

/-- `and` of `.tt` and `.anyBool`. -/
theorem sound_andTtAny {x₁ x₂ c env c₁ c_c₁ c₂ cout}
    (ih₁ : TypeOfSound x₁ c env (.bool .tt) c₁) (hm : CapMerge c c₁ c_c₁)
    (ih₂ : TypeOfSound x₂ c_c₁ env (.bool .anyBool) c₂) (hout : CapMerge c₁ c₂ cout) :
    TypeOfSound (.and x₁ x₂) c env (.bool .anyBool) cout := by
  obtain ⟨t1, cc1', h1, ht1, hcc1⟩ := ih₁
  obtain ⟨t2, cc2', h2, ht2, hcc2⟩ := typeOfSound_capMerge ih₂ hm hcc1
  exact ⟨.and t1 t2 (.bool .anyBool), cc1' ∪ cc2',
    by simp only [typeOf, h1, Except.bind_ok, typeOfAnd, ht1, h2, ht2, ok], rfl,
    capMerge_capsEquiv hout hcc1 hcc2⟩

/-- `and` of `.anyBool` and `.tt`. -/
theorem sound_andAnyTt {x₁ x₂ c env c₁ c_c₁ c₂ cout}
    (ih₁ : TypeOfSound x₁ c env (.bool .anyBool) c₁) (hm : CapMerge c c₁ c_c₁)
    (ih₂ : TypeOfSound x₂ c_c₁ env (.bool .tt) c₂) (hout : CapMerge c₁ c₂ cout) :
    TypeOfSound (.and x₁ x₂) c env (.bool .anyBool) cout := by
  obtain ⟨t1, cc1', h1, ht1, hcc1⟩ := ih₁
  obtain ⟨t2, cc2', h2, ht2, hcc2⟩ := typeOfSound_capMerge ih₂ hm hcc1
  exact ⟨.and t1 t2 (.bool .anyBool), cc1' ∪ cc2',
    by simp only [typeOf, h1, Except.bind_ok, typeOfAnd, ht1, h2, ht2, ok], rfl,
    capMerge_capsEquiv hout hcc1 hcc2⟩

/-- `and` of `.anyBool` and `.anyBool`. -/
theorem sound_andAnyAny {x₁ x₂ c env c₁ c_c₁ c₂ cout}
    (ih₁ : TypeOfSound x₁ c env (.bool .anyBool) c₁) (hm : CapMerge c c₁ c_c₁)
    (ih₂ : TypeOfSound x₂ c_c₁ env (.bool .anyBool) c₂) (hout : CapMerge c₁ c₂ cout) :
    TypeOfSound (.and x₁ x₂) c env (.bool .anyBool) cout := by
  obtain ⟨t1, cc1', h1, ht1, hcc1⟩ := ih₁
  obtain ⟨t2, cc2', h2, ht2, hcc2⟩ := typeOfSound_capMerge ih₂ hm hcc1
  exact ⟨.and t1 t2 (.bool .anyBool), cc1' ∪ cc2',
    by simp only [typeOf, h1, Except.bind_ok, typeOfAnd, ht1, h2, ht2, ok], rfl,
    capMerge_capsEquiv hout hcc1 hcc2⟩

theorem sound_orShort {x₁ x₂ c env c₁} (ih : TypeOfSound x₁ c env (.bool .tt) c₁) :
    TypeOfSound (.or x₁ x₂) c env (.bool .tt) [] := by
  obtain ⟨t1, _, h1, ht1, _⟩ := ih
  exact ⟨t1, ∅, by simp only [typeOf, h1, Except.bind_ok, typeOfOr, ht1, ok], ht1, .refl _⟩

theorem sound_orFfThen {x₁ x₂ c env c₁ b₂ c₂} (ih₁ : TypeOfSound x₁ c env (.bool .ff) c₁)
    (ih₂ : TypeOfSound x₂ c env (.bool b₂) c₂) : TypeOfSound (.or x₁ x₂) c env (.bool b₂) c₂ := by
  obtain ⟨t1, _, h1, ht1, _⟩ := ih₁
  obtain ⟨t2, c2', h2, ht2, hc2⟩ := ih₂
  exact ⟨.or t1 t2 (.bool b₂), c2',
    by simp only [typeOf, h1, h2, Except.bind_ok, typeOfOr, ht1, ht2, ok], rfl, hc2⟩

theorem sound_orAnyTt {x₁ x₂ c env c₁ c₂} (ih₁ : TypeOfSound x₁ c env (.bool .anyBool) c₁)
    (ih₂ : TypeOfSound x₂ c env (.bool .tt) c₂) : TypeOfSound (.or x₁ x₂) c env (.bool .tt) [] := by
  obtain ⟨t1, _, h1, ht1, _⟩ := ih₁
  obtain ⟨t2, _, h2, ht2, _⟩ := ih₂
  exact ⟨.or t1 t2 (.bool .tt), ∅,
    by simp only [typeOf, h1, h2, Except.bind_ok, typeOfOr, ht1, ht2, ok], rfl, .refl _⟩

theorem sound_orAnyFf {x₁ x₂ c env c₁ c₂} (ih₁ : TypeOfSound x₁ c env (.bool .anyBool) c₁)
    (ih₂ : TypeOfSound x₂ c env (.bool .ff) c₂) :
    TypeOfSound (.or x₁ x₂) c env (.bool .anyBool) c₁ := by
  obtain ⟨t1, c1', h1, ht1, hc1⟩ := ih₁
  obtain ⟨t2, _, h2, ht2, _⟩ := ih₂
  exact ⟨.or t1 t2 (.bool .anyBool), c1',
    by simp only [typeOf, h1, h2, Except.bind_ok, typeOfOr, ht1, ht2, ok], rfl, hc1⟩

theorem sound_orAnyAny {x₁ x₂ c env c₁ c₂} (ih₁ : TypeOfSound x₁ c env (.bool .anyBool) c₁)
    (ih₂ : TypeOfSound x₂ c env (.bool .anyBool) c₂) :
    TypeOfSound (.or x₁ x₂) c env (.bool .anyBool) (capIntersect c₁ c₂) := by
  obtain ⟨t1, c1', h1, ht1, hc1⟩ := ih₁
  obtain ⟨t2, c2', h2, ht2, hc2⟩ := ih₂
  exact ⟨.or t1 t2 (.bool .anyBool), c1' ∩ c2',
    by simp only [typeOf, h1, h2, Except.bind_ok, typeOfOr, ht1, ht2, ok], rfl,
    (capIntersect_capsEquiv_inter c₁ c₂).trans (.inter hc1 hc2)⟩

/-! ### Attribute access -/

theorem sound_hasAttrRecord {x₁ a c env rty ty caps oc₁}
    (ih : TypeOfSound x₁ c env (.record rty) oc₁) (hin : HasAttrInRecord rty x₁ a c true ty caps) :
    TypeOfSound (.hasAttr x₁ a) c env ty caps :=
  have ⟨_, hb⟩ := hasAttrInRecord_bool_ty hin
  hb ▸ typeOfSound_hasAttr ih (.record _ _ _ _ _ _ _ (hb ▸ hin))

theorem sound_hasAttrRecordNotFound {x₁ a c env rty oc₁}
    (ih : TypeOfSound x₁ c env (.record (.mk rty)) oc₁) (hnk : MapNotContainsKey a (.mk rty)) :
    TypeOfSound (.hasAttr x₁ a) c env (.bool .ff) [] :=
  typeOfSound_hasAttr ih (.recordNotFound _ _ _ _ _ hnk)

theorem sound_hasAttrEntity {x₁ a c ets acts reqty ety ty caps rty oc₁}
    (hma : MapContainsAttrs ety rty ets) (ih : TypeOfSound x₁ c ⟨ets, acts, reqty⟩ (.entity ety) oc₁)
    (hin : HasAttrInRecord rty x₁ a c false ty caps) :
    TypeOfSound (.hasAttr x₁ a) c ⟨ets, acts, reqty⟩ ty caps :=
  have ⟨_, hb⟩ := hasAttrInRecord_bool_ty hin
  hb ▸ typeOfSound_hasAttr ih (.entity _ _ _ _ _ _ _ _ _ _ hma (hb ▸ hin))

theorem sound_hasAttrEntityNotFound {x₁ a c ets acts reqty ety rty oc₁}
    (hma : MapContainsAttrs ety rty ets) (ih : TypeOfSound x₁ c ⟨ets, acts, reqty⟩ (.entity ety) oc₁)
    (hnk : MapNotContainsKey a rty) :
    TypeOfSound (.hasAttr x₁ a) c ⟨ets, acts, reqty⟩ (.bool .ff) [] :=
  typeOfSound_hasAttr ih (.entityNotFound _ _ _ _ _ _ _ _ hma hnk)

theorem sound_hasAttrEnum {x₁ a c ets acts reqty ety eids oc₁} (hme : MapContainsEnum ety eids ets)
    (ih : TypeOfSound x₁ c ⟨ets, acts, reqty⟩ (.entity ety) oc₁) :
    TypeOfSound (.hasAttr x₁ a) c ⟨ets, acts, reqty⟩ (.bool .ff) [] :=
  typeOfSound_hasAttr ih (.enum _ _ _ _ _ _ _ _ hme)

theorem sound_hasAttrActionFf {x₁ a c ets acts reqty ety eid entry oc₁}
    (hnc : MapNotContainsKey ety ets) (hpk : MapContainsPairKey ety eid entry acts)
    (ih : TypeOfSound x₁ c ⟨ets, acts, reqty⟩ (.entity ety) oc₁) :
    TypeOfSound (.hasAttr x₁ a) c ⟨ets, acts, reqty⟩ (.bool .ff) [] :=
  typeOfSound_hasAttr ih (.action _ _ _ _ _ _ _ _ _ hnc hpk)

theorem sound_getAttrRecordReq {x₁ a c env rty ty oc₁}
    (ih : TypeOfSound x₁ c env (.record rty) oc₁) (hmc : MapContains a (.required ty) rty) :
    TypeOfSound (.getAttr x₁ a) c env ty [] :=
  typeOfSound_getAttr ih (.record _ _ _ _ _ _ (.required _ _ _ _ _ hmc))

theorem sound_getAttrRecordOpt {x₁ a c env rty ty oc₁} (hcap : CapAttrMem x₁ a c)
    (ih : TypeOfSound x₁ c env (.record rty) oc₁) (hmc : MapContains a (.optional ty) rty) :
    TypeOfSound (.getAttr x₁ a) c env ty [] :=
  typeOfSound_getAttr ih (.record _ _ _ _ _ _ (.optional _ _ _ _ _ hcap hmc))

theorem sound_getAttrEntityReq {x₁ a c ets acts reqty ety ty rty oc₁}
    (hma : MapContainsAttrs ety rty ets) (ih : TypeOfSound x₁ c ⟨ets, acts, reqty⟩ (.entity ety) oc₁)
    (hmc : MapContains a (.required ty) rty) :
    TypeOfSound (.getAttr x₁ a) c ⟨ets, acts, reqty⟩ ty [] :=
  typeOfSound_getAttr ih (.entity _ _ _ _ _ _ _ _ _ hma (.required _ _ _ _ _ hmc))

theorem sound_getAttrEntityOpt {x₁ a c ets acts reqty ety ty rty oc₁} (hcap : CapAttrMem x₁ a c)
    (ih : TypeOfSound x₁ c ⟨ets, acts, reqty⟩ (.entity ety) oc₁)
    (hma : MapContainsAttrs ety rty ets) (hmc : MapContains a (.optional ty) rty) :
    TypeOfSound (.getAttr x₁ a) c ⟨ets, acts, reqty⟩ ty [] :=
  typeOfSound_getAttr ih (.entity _ _ _ _ _ _ _ _ _ hma (.optional _ _ _ _ _ hcap hmc))

/-- `x has a.as`, once the receiver's typing is known. -/
theorem sound_extHasAttr {syn b₀ x₁ a as c env ty₁ b cout}
    (hx : ∃ tx c', typeOf x₁ (eraseCaps c) env = .ok (tx, c') ∧ tx.typeOf = ty₁)
    (hch : ExtHasAttrChain syn b₀ env ty₁ x₁ a as c b cout) :
    TypeOfSound (.extHasAttr x₁ a as) c env (.bool b) cout := by
  obtain ⟨t1, _, h1, ht1⟩ := hx
  obtain ⟨c', hc, hce⟩ := extHasAttrChain_sound hch ht1
  exact ⟨.extHasAttr t1 a as (.bool b), c', by simp only [typeOf, h1, Except.bind_ok, hc, ok],
    rfl, hce⟩

/-! ### Literals of sets, records and calls -/

/-- The element pass of a typed list. -/
abbrev ListSound (xs : List Expr) (c : TCaps) (env : TypeEnv) (tys : List CedarType) : Prop :=
  ∃ txs, xs.mapM (fun x => justType (typeOf x (eraseCaps c) env)) = .ok txs ∧
    txs.map TypedExpr.typeOf = tys

/-- The element pass of a record literal's attributes, with their types. -/
abbrev FieldsSound (axs : List (Attr × Expr)) (c : TCaps) (env : TypeEnv)
    (atys : List (Attr × QualifiedType)) : Prop :=
  ∃ txs, axs.mapM (fun ax => (typeOf ax.2 (eraseCaps c) env).map (fun r => (ax.1, r.1))) = .ok txs ∧
    txs.map (fun p => (p.1, Qualified.required p.2.typeOf)) = atys

theorem sound_set {x xs c env ty tyList lubTy oc₁} (hlub : AllLub ty tyList lubTy)
    (ih_x : TypeOfSound x c env ty oc₁) (ih_xs : ListSound xs c env tyList) :
    TypeOfSound (.set (x :: xs)) c env (.set lubTy) [] := by
  obtain ⟨tx, cx, hx, htx, _⟩ := ih_x
  obtain ⟨txs, hxs, htxs⟩ := ih_xs
  have hjx : justType (typeOf x (eraseCaps c) env) = .ok tx := by rw [hx]; rfl
  refine ⟨.set (tx :: txs) (.set lubTy), ∅, ?_, rfl, .refl _⟩
  simp only [typeOf, List.mapM₁_eq_mapM (fun x => justType (typeOf x (eraseCaps c) env)),
    List.mapM_cons, hjx, hxs, bind, Except.bind, pure, Except.pure, typeOfSet, htx, htxs,
    allLub_foldlM hlub, ok]

theorem sound_listNil {c env} : ListSound [] c env [] := ⟨[], rfl, rfl⟩

theorem sound_listCons {x xs c env ty tys oc₁} (ih_x : TypeOfSound x c env ty oc₁)
    (ih_xs : ListSound xs c env tys) : ListSound (x :: xs) c env (ty :: tys) := by
  obtain ⟨tx, cx, hx, htx, _⟩ := ih_x
  obtain ⟨txs, hxs, htxs⟩ := ih_xs
  have hjx : justType (typeOf x (eraseCaps c) env) = .ok tx := by rw [hx]; rfl
  exact ⟨tx :: txs, by simp only [List.mapM_cons, hjx, hxs, Except.bind_ok]; rfl,
    by simp only [List.map_cons, htx, htxs]⟩

theorem sound_fieldsNil {c env} : FieldsSound [] c env [] := ⟨[], rfl, rfl⟩

theorem sound_fieldsCons {a x axs c env ty atys oc₁} (ih_x : TypeOfSound x c env ty oc₁)
    (ih_xs : FieldsSound axs c env atys) :
    FieldsSound ((a, x) :: axs) c env ((a, .required ty) :: atys) := by
  obtain ⟨tx, cx, hx, htx, _⟩ := ih_x
  obtain ⟨txs, hmapM, hmap⟩ := ih_xs
  refine ⟨(a, tx) :: txs, ?_, ?_⟩
  · simp only [List.mapM_cons, hx, hmapM, Except.bind_ok]; rfl
  · simp only [List.map_cons, htx, hmap]

/-- A record literal whose attributes are typed in source order. -/
theorem sound_record {axs c env rty}
    (ih : ∃ txs, axs.mapM (fun ax => (typeOf ax.2 (eraseCaps c) env).map (fun r => (ax.1, r.1))) =
        .ok txs ∧ Map.make (txs.map (fun p => (p.1, Qualified.required p.2.typeOf))) = rty) :
    TypeOfSound (.record axs) c env (.record rty) [] := by
  obtain ⟨txs, hmapM, hrty⟩ := ih
  refine ⟨.record txs (.record rty), ∅, ?_, rfl, .refl _⟩
  simp only [typeOf,
    List.mapM₂_eq_mapM (fun p : Attr × Expr => (typeOf p.2 (eraseCaps c) env).map (fun r => (p.1, r.1))),
    hmapM, Except.bind_ok, ok, hrty]

/-- Typing the attributes of a record literal in key order types them in source order. -/
theorem sound_recordSorted {axs axs' c env atyList} (hsort : SortsTo axs axs')
    (ih : FieldsSound axs' c env atyList) :
    ∃ txs, axs.mapM (fun ax => (typeOf ax.2 (eraseCaps c) env).map (fun r => (ax.1, r.1))) =
        .ok txs ∧ Map.make (txs.map (fun p => (p.1, Qualified.required p.2.typeOf))) = Map.mk atyList := by
  obtain ⟨txs', hmapM', hmap⟩ := ih
  obtain ⟨txs, hmapM, hcan⟩ :=
    sortsTo_forall₂ typeOfAttr_key hsort (List.mapM_ok_iff_forall₂.mp hmapM')
  refine ⟨txs, List.mapM_ok_iff_forall₂.mpr hmapM, ?_⟩
  show Map.make (txs.map (Prod.map id (fun t => Qualified.required t.typeOf))) = Map.mk atyList
  rw [Map.make, List.canonicalize_of_map_fst, hcan, ← hmap]
  rfl

/-- Typing a record literal's attributes in source order, `Map.make`'s type. -/
theorem sound_recordLax {axs c env atys} (ih : FieldsSound axs c env atys) :
    ∃ txs, axs.mapM (fun ax => (typeOf ax.2 (eraseCaps c) env).map (fun r => (ax.1, r.1))) =
        .ok txs ∧ Map.make (txs.map (fun p => (p.1, Qualified.required p.2.typeOf))) = Map.make atys := by
  obtain ⟨txs, hmapM, hmap⟩ := ih
  exact ⟨txs, hmapM, by rw [hmap]⟩

/-! ### Extension function calls -/

/-- A call of a constructor on a string literal. -/
theorem sound_callConstructor {xfn : ExtFun} {s c env ty}
    (h : typeOfCall xfn [.lit (.string s) .string] [.lit (.string s)] =
      .ok (.call xfn [.lit (.string s) .string] ty, ∅)) :
    TypeOfSound (.call xfn [.lit (.string s)]) c env ty [] :=
  ⟨_, ∅, by
    simp only [typeOf, List.mapM₁_eq_mapM (fun x => justType (typeOf x (eraseCaps c) env)),
      List.mapM_cons, List.mapM_nil]
    simp only [justType, typeOfLit, ok, Function.comp_apply, Except.map, bind, Except.bind, pure,
      Except.pure, h]
    rfl, rfl, fun _ => Iff.rfl⟩

/-- A call of a unary method. -/
theorem sound_call1 {xfn : ExtFun} {a c env ta oa ty} (ih : TypeOfSound a c env ta oa)
    (h : ∀ {t : TypedExpr}, t.typeOf = ta →
      typeOfCall xfn [t] [a] = .ok (.call xfn [t] ty, ∅)) :
    TypeOfSound (.call xfn [a]) c env ty [] := by
  obtain ⟨t, _, hta, ht, _⟩ := ih
  exact ⟨_, ∅, by
    simp only [typeOf, List.mapM₁_eq_mapM (fun x => justType (typeOf x (eraseCaps c) env)),
      List.mapM_cons, List.mapM_nil]
    simp only [justType, hta, Except.map, bind, Except.bind, pure, Except.pure, h ht]
    rfl, rfl, fun _ => Iff.rfl⟩

/-- A call of a binary method. -/
theorem sound_call2 {xfn : ExtFun} {a b c env ta tb oa ob ty} (iha : TypeOfSound a c env ta oa)
    (ihb : TypeOfSound b c env tb ob)
    (h : ∀ {t₁ t₂ : TypedExpr}, t₁.typeOf = ta → t₂.typeOf = tb →
      typeOfCall xfn [t₁, t₂] [a, b] = .ok (.call xfn [t₁, t₂] ty, ∅)) :
    TypeOfSound (.call xfn [a, b]) c env ty [] := by
  obtain ⟨t₁, _, h₁, ht₁, _⟩ := iha
  obtain ⟨t₂, _, h₂, ht₂, _⟩ := ihb
  exact ⟨_, ∅, by
    simp only [typeOf, List.mapM₁_eq_mapM (fun x => justType (typeOf x (eraseCaps c) env)),
      List.mapM_cons, List.mapM_nil]
    simp only [justType, h₁, h₂, Except.map, bind, Except.bind, pure, Except.pure, h ht₁ ht₂]
    rfl, rfl, fun _ => Iff.rfl⟩

theorem sound_callDecimal {s c env} (hd : ValidDecimal s) :
    TypeOfSound (.call .decimal [.lit (.string s)]) c env (.ext .decimal) [] := by
  obtain ⟨_, hd⟩ := hd
  exact sound_callConstructor (by simp only [typeOfCall, typeOfConstructor, hd, ok]; rfl)

theorem sound_callIp {s c env} (hd : ValidIP s) :
    TypeOfSound (.call .ip [.lit (.string s)]) c env (.ext .ipAddr) [] := by
  obtain ⟨_, hd⟩ := hd
  exact sound_callConstructor (by simp only [typeOfCall, typeOfConstructor, hd, ok]; rfl)

theorem sound_callDatetime {s c env} (hd : ValidDatetime s) :
    TypeOfSound (.call .datetime [.lit (.string s)]) c env (.ext .datetime) [] := by
  obtain ⟨_, hd⟩ := hd
  exact sound_callConstructor (by simp only [typeOfCall, typeOfConstructor, hd, ok]; rfl)

theorem sound_callDuration {s c env} (hd : ValidDuration s) :
    TypeOfSound (.call .duration [.lit (.string s)]) c env (.ext .duration) [] := by
  obtain ⟨_, hd⟩ := hd
  exact sound_callConstructor (by simp only [typeOfCall, typeOfConstructor, hd, ok]; rfl)

theorem sound_callLessThan {a b c env oa ob} (iha : TypeOfSound a c env (.ext .decimal) oa)
    (ihb : TypeOfSound b c env (.ext .decimal) ob) :
    TypeOfSound (.call .lessThan [a, b]) c env (.bool .anyBool) [] :=
  sound_call2 iha ihb fun ht₁ ht₂ => by simp only [typeOfCall, List.map_cons, List.map_nil, ht₁, ht₂, ok]

theorem sound_callLessThanOrEqual {a b c env oa ob} (iha : TypeOfSound a c env (.ext .decimal) oa)
    (ihb : TypeOfSound b c env (.ext .decimal) ob) :
    TypeOfSound (.call .lessThanOrEqual [a, b]) c env (.bool .anyBool) [] :=
  sound_call2 iha ihb fun ht₁ ht₂ => by simp only [typeOfCall, List.map_cons, List.map_nil, ht₁, ht₂, ok]

theorem sound_callGreaterThan {a b c env oa ob} (iha : TypeOfSound a c env (.ext .decimal) oa)
    (ihb : TypeOfSound b c env (.ext .decimal) ob) :
    TypeOfSound (.call .greaterThan [a, b]) c env (.bool .anyBool) [] :=
  sound_call2 iha ihb fun ht₁ ht₂ => by simp only [typeOfCall, List.map_cons, List.map_nil, ht₁, ht₂, ok]

theorem sound_callGreaterThanOrEqual {a b c env oa ob} (iha : TypeOfSound a c env (.ext .decimal) oa)
    (ihb : TypeOfSound b c env (.ext .decimal) ob) :
    TypeOfSound (.call .greaterThanOrEqual [a, b]) c env (.bool .anyBool) [] :=
  sound_call2 iha ihb fun ht₁ ht₂ => by simp only [typeOfCall, List.map_cons, List.map_nil, ht₁, ht₂, ok]

theorem sound_callOffset {a b c env oa ob} (iha : TypeOfSound a c env (.ext .datetime) oa)
    (ihb : TypeOfSound b c env (.ext .duration) ob) :
    TypeOfSound (.call .offset [a, b]) c env (.ext .datetime) [] :=
  sound_call2 iha ihb fun ht₁ ht₂ => by simp only [typeOfCall, List.map_cons, List.map_nil, ht₁, ht₂, ok]

theorem sound_callDurationSince {a b c env oa ob} (iha : TypeOfSound a c env (.ext .datetime) oa)
    (ihb : TypeOfSound b c env (.ext .datetime) ob) :
    TypeOfSound (.call .durationSince [a, b]) c env (.ext .duration) [] :=
  sound_call2 iha ihb fun ht₁ ht₂ => by simp only [typeOfCall, List.map_cons, List.map_nil, ht₁, ht₂, ok]

theorem sound_callIsIpv4 {a c env oa} (ih : TypeOfSound a c env (.ext .ipAddr) oa) :
    TypeOfSound (.call .isIpv4 [a]) c env (.bool .anyBool) [] :=
  sound_call1 ih fun ht => by simp only [typeOfCall, List.map_cons, List.map_nil, ht, ok]

theorem sound_callIsIpv6 {a c env oa} (ih : TypeOfSound a c env (.ext .ipAddr) oa) :
    TypeOfSound (.call .isIpv6 [a]) c env (.bool .anyBool) [] :=
  sound_call1 ih fun ht => by simp only [typeOfCall, List.map_cons, List.map_nil, ht, ok]

theorem sound_callIsLoopback {a c env oa} (ih : TypeOfSound a c env (.ext .ipAddr) oa) :
    TypeOfSound (.call .isLoopback [a]) c env (.bool .anyBool) [] :=
  sound_call1 ih fun ht => by simp only [typeOfCall, List.map_cons, List.map_nil, ht, ok]

theorem sound_callIsMulticast {a c env oa} (ih : TypeOfSound a c env (.ext .ipAddr) oa) :
    TypeOfSound (.call .isMulticast [a]) c env (.bool .anyBool) [] :=
  sound_call1 ih fun ht => by simp only [typeOfCall, List.map_cons, List.map_nil, ht, ok]

theorem sound_callToDate {a c env oa} (ih : TypeOfSound a c env (.ext .datetime) oa) :
    TypeOfSound (.call .toDate [a]) c env (.ext .datetime) [] :=
  sound_call1 ih fun ht => by simp only [typeOfCall, List.map_cons, List.map_nil, ht, ok]

theorem sound_callToTime {a c env oa} (ih : TypeOfSound a c env (.ext .datetime) oa) :
    TypeOfSound (.call .toTime [a]) c env (.ext .duration) [] :=
  sound_call1 ih fun ht => by simp only [typeOfCall, List.map_cons, List.map_nil, ht, ok]

theorem sound_callToMilliseconds {a c env oa} (ih : TypeOfSound a c env (.ext .duration) oa) :
    TypeOfSound (.call .toMilliseconds [a]) c env (.int) [] :=
  sound_call1 ih fun ht => by simp only [typeOfCall, List.map_cons, List.map_nil, ht, ok]

theorem sound_callToSeconds {a c env oa} (ih : TypeOfSound a c env (.ext .duration) oa) :
    TypeOfSound (.call .toSeconds [a]) c env (.int) [] :=
  sound_call1 ih fun ht => by simp only [typeOfCall, List.map_cons, List.map_nil, ht, ok]

theorem sound_callToMinutes {a c env oa} (ih : TypeOfSound a c env (.ext .duration) oa) :
    TypeOfSound (.call .toMinutes [a]) c env (.int) [] :=
  sound_call1 ih fun ht => by simp only [typeOfCall, List.map_cons, List.map_nil, ht, ok]

theorem sound_callToHours {a c env oa} (ih : TypeOfSound a c env (.ext .duration) oa) :
    TypeOfSound (.call .toHours [a]) c env (.int) [] :=
  sound_call1 ih fun ht => by simp only [typeOfCall, List.map_cons, List.map_nil, ht, ok]

theorem sound_callToDays {a c env oa} (ih : TypeOfSound a c env (.ext .duration) oa) :
    TypeOfSound (.call .toDays [a]) c env (.int) [] :=
  sound_call1 ih fun ht => by simp only [typeOfCall, List.map_cons, List.map_nil, ht, ok]

theorem sound_callIsInRange {a xs c env tys oa} (ih_a : TypeOfSound a c env (.ext .ipAddr) oa)
    (hip : IpAddrTypes tys) (ih_xs : ListSound xs c env tys) :
    TypeOfSound (.call .isInRange (a :: xs)) c env (.bool .anyBool) [] := by
  obtain ⟨ta, ca, hta, htta, _⟩ := ih_a
  obtain ⟨txs, hjxs, htxs⟩ := ih_xs
  have hja : justType (typeOf a (eraseCaps c) env) = .ok ta := by rw [hta]; rfl
  obtain ⟨t, ts, rfl, hall⟩ := hip.cons_all
  refine ⟨.call .isInRange (ta :: txs) (.bool .anyBool), ∅, ?_, rfl, .refl _⟩
  simp only [typeOf, List.mapM₁_eq_mapM (fun x => justType (typeOf x (eraseCaps c) env)),
    List.mapM_cons, hja, hjxs, bind, Except.bind, pure, Except.pure, typeOfCall, typeOfIsInRange,
    List.map_cons, htta, htxs, hall, ite_true, ok]

/-! ### Attribute paths -/

/-- The record field a path goes through, required when `b` and optional otherwise. -/
def pathField (b : Bool) (fs : List (Attr × QualifiedType)) : QualifiedType :=
  if b then .required (.record (.mk fs)) else .optional (.record (.mk fs))

/-- `FieldReach` finds the field, as `MapContains`. -/
theorem fieldReach_mapContains {fs a b ty fs'} (h : FieldReach fs a b ty fs') :
    MapContains a (pathField b fs') (.mk fs) := by
  induction h with
  | req => exact .here _ _ _
  | opt => exact .here _ _ _
  | there =>
    rename_i hne _ ih
    exact .there _ _ _ _ _ (Ne.symm hne) ih

/-- A required field of a record with a path to `ty` is a record. -/
theorem fieldReach_required {fs a ty fs'} (h : FieldReach fs a true ty fs') :
    MapContains a (.required (.record (.mk fs'))) (.mk fs) :=
  fieldReach_mapContains h

/-- An optional field of a record with a path to `ty` is a record. -/
theorem fieldReach_optional {fs a ty fs'} (h : FieldReach fs a false ty fs') :
    MapContains a (.optional (.record (.mk fs'))) (.mk fs) :=
  fieldReach_mapContains h

/-- `GetRecordAttr` is an access `GetAttrInRecord` of the record type of the field. -/
theorem getRecordAttr_get {fs x a c ty fs'} (h : GetRecordAttr fs x a c ty fs') :
    GetAttrInRecord (.mk fs) x a c (.record (.mk fs')) := by
  cases h with
  | required hf => exact .required _ _ _ _ _ (fieldReach_required hf)
  | optional hcap hf => exact .optional _ _ _ _ _ hcap (fieldReach_optional hf)

/-- An attribute of an entity type with a path to `ty` is a record. -/
theorem attrsReach_mapContains {ets ety a b ty fs} (h : AttrsReach ets ety a b ty fs) :
    ∃ rty, MapContainsAttrs ety rty ets ∧ MapContains a (pathField b fs) rty := by
  induction h with
  | here =>
    rename_i afs _ _ _ _ _ _ hf
    exact ⟨.mk afs, .here _ _ _ _ _, fieldReach_mapContains hf⟩
  | there =>
    rename_i hne _ ih
    obtain ⟨rty, hma, hmc⟩ := ih
    exact ⟨rty, .there _ _ _ _ _ hne hma, hmc⟩

/-- `LubReach` is a `LubRecord`. -/
theorem lubReach_lubRecord {r₂ ty₂ ty₃ r₃ r} (h : LubReach r₂ ty₂ ty₃ r₃ r) : LubRecord r₂ r₃ r := by
  induction h with
  | leafReq => rename_i hl hr; exact .cons _ _ _ _ _ _ _ (.required _ _ _ hl) hr
  | leafOpt => rename_i hl hr; exact .cons _ _ _ _ _ _ _ (.optional _ _ _ hl) hr
  | nestReq => rename_i _ hr ih; exact .cons _ _ _ _ _ _ _ (.required _ _ _ (.record _ _ _ ih)) hr
  | nestOpt => rename_i _ hr ih; exact .cons _ _ _ _ _ _ _ (.optional _ _ _ (.record _ _ _ ih)) hr
  | there => rename_i hq _ ih; exact .cons _ _ _ _ _ _ _ hq ih

/-- The record types of two branches of a path join. -/
theorem lubReach_lub {r₂ ty₂ ty₃ r₃ r} (h : LubReach r₂ ty₂ ty₃ r₃ r) :
    Lub (.record (.mk r₂)) (.record (.mk r₃)) (.record (.mk r)) :=
  .record _ _ _ (lubReach_lubRecord h)

/-- A request variable's type is the type `typeOf` gives it. -/
theorem requestVarType_sound {env v ty c} (h : RequestVarType env v ty) :
    TypeOfSound (.var v) c env ty [] := by
  cases h
  · exact sound_varPrincipal
  · exact sound_varAction
  · exact sound_varResource
  · exact sound_varContext

/-- `getAttr` on an access chain typed by `ReachExpr`. -/
theorem sound_getAttrPath {x a c env ty fs ob} (ih : TypeOfSound x c env (.record (.mk fs)) ob)
    (hg : GetAttrInRecord (.mk fs) x a c ty) : TypeOfSound (.getAttr x a) c env ty [] :=
  typeOfSound_getAttr ih (.record _ _ _ _ _ _ hg)

/-- The `context` base of an access chain. -/
theorem sound_pathBaseContext {c ets acts princ action resource cfs} :
    TypeOfSound (.var .context) c ⟨ets, acts, ⟨princ, action, resource, .mk cfs⟩⟩
      (.record (.mk cfs)) [] :=
  sound_varContext

/-- A required entity attribute that is a record, as the base of an access chain. -/
theorem sound_pathBaseEntityAttrReq {x₁ b c ets acts reqty ety fs ty oc₁}
    (hr : AttrsReach ets ety b true ty fs)
    (ih : TypeOfSound x₁ c ⟨ets, acts, reqty⟩ (.entity ety) oc₁) :
    TypeOfSound (.getAttr x₁ b) c ⟨ets, acts, reqty⟩ (.record (.mk fs)) [] := by
  obtain ⟨rty, hma, hmc⟩ := attrsReach_mapContains hr
  exact sound_getAttrEntityReq hma ih hmc

/-- An optional entity attribute that is a record, as the base of an access chain. -/
theorem sound_pathBaseEntityAttrOpt {x₁ b c ets acts reqty ety fs ty oc₁}
    (hcap : CapAttrMem x₁ b c) (ih : TypeOfSound x₁ c ⟨ets, acts, reqty⟩ (.entity ety) oc₁)
    (hr : AttrsReach ets ety b false ty fs) :
    TypeOfSound (.getAttr x₁ b) c ⟨ets, acts, reqty⟩ (.record (.mk fs)) [] := by
  obtain ⟨rty, hma, hmc⟩ := attrsReach_mapContains hr
  exact sound_getAttrEntityOpt hcap ih hma hmc

/-- A tag that is a record, as the base of an access chain. -/
theorem sound_pathBaseTag {x₁ x₂ c ets acts reqty ety fs oc₁ oc₂} (hcap : CapTagMem x₁ x₂ c)
    (ih₁ : TypeOfSound x₁ c ⟨ets, acts, reqty⟩ (.entity ety) oc₁)
    (htags : HasTagSchema ets ety (.record (.mk fs)))
    (ih₂ : TypeOfSound x₂ c ⟨ets, acts, reqty⟩ .string oc₂) :
    TypeOfSound (.binaryApp .getTag x₁ x₂) c ⟨ets, acts, reqty⟩ (.record (.mk fs)) [] :=
  sound_getTag hcap htags ih₁ ih₂

/-- A record literal typed in key order, as the base of an access chain. -/
theorem sound_pathBaseRecord {axs axs' c env fs} (hsort : SortsTo axs axs')
    (ih : FieldsSound axs' c env fs) :
    TypeOfSound (.record axs) c env (.record (.mk fs)) [] :=
  sound_record (sound_recordSorted hsort ih)

/-- An access `x.a` that goes on through the record fields reached. -/
theorem sound_reachExprStep {x a c env ty fs₁ fs ob} (ih : TypeOfSound x c env (.record (.mk fs₁)) ob)
    (hg : GetRecordAttr fs₁ x a c ty fs) :
    TypeOfSound (.getAttr x a) c env (.record (.mk fs)) [] :=
  sound_getAttrPath ih (getRecordAttr_get hg)

/-- A reached record field that is itself an access chain, typed as a record. -/
theorem sound_reachFieldsNest {a x axs c env fs atys oc₁}
    (ih_x : TypeOfSound x c env (.record (.mk fs)) oc₁) (ih : FieldsSound axs c env atys) :
    FieldsSound ((a, x) :: axs) c env ((a, .required (.record (.mk fs))) :: atys) :=
  sound_fieldsCons ih_x ih

/-- The request variable that starts an extended `has` path. -/
theorem sound_hasPathStartRequestVar {v c env ty syn a ty'}
    (h : RequestVarStep syn env v ty a ty') :
    ∃ tx c', typeOf (.var v) (eraseCaps c) env = .ok (tx, c') ∧ tx.typeOf = ty := by
  cases h with
  | mk _ hv _ _ _ =>
    obtain ⟨tx, c', hx, ht, _⟩ := requestVarType_sound (c := c) hv
    exact ⟨tx, c', hx, ht⟩

/-- The expression that starts an extended `has` path, typed. -/
theorem sound_hasPathStartExpr {x c env ty oc} (ih : TypeOfSound x c env ty oc) :
    ∃ tx c', typeOf x (eraseCaps c) env = .ok (tx, c') ∧ tx.typeOf = ty :=
  have ⟨tx, c', hx, ht, _⟩ := ih
  ⟨tx, c', hx, ht⟩

/-! ### Reading a tag in a hole -/

/-- A comparison of two operands of an ordered type. -/
theorem sound_cmp {op x₁ x₂ c env t oc₁ oc₂} (hop : CmpOp op) (hot : OrderedType t)
    (ih₁ : TypeOfSound x₁ c env t oc₁) (ih₂ : TypeOfSound x₂ c env t oc₂) :
    TypeOfSound (.binaryApp op x₁ x₂) c env (.bool .anyBool) [] := by
  cases hop <;> cases hot
  · exact sound_binaryAppLessInt ih₁ ih₂
  · exact sound_binaryAppLessDatetime ih₁ ih₂
  · exact sound_binaryAppLessDuration ih₁ ih₂
  · exact sound_binaryAppLessEqInt ih₁ ih₂
  · exact sound_binaryAppLessEqDatetime ih₁ ih₂
  · exact sound_binaryAppLessEqDuration ih₁ ih₂

/-- An arithmetic operation on two integers. -/
theorem sound_arith {op x₁ x₂ c env oc₁ oc₂} (hop : ArithOp op)
    (ih₁ : TypeOfSound x₁ c env .int oc₁) (ih₂ : TypeOfSound x₂ c env .int oc₂) :
    TypeOfSound (.binaryApp op x₁ x₂) c env .int [] := by
  cases hop
  · exact sound_binaryAppAdd ih₁ ih₂
  · exact sound_binaryAppSub ih₁ ih₂
  · exact sound_binaryAppMul ih₁ ih₂

/-- Two operands of the same entity type are comparable by `in`. -/
theorem sound_memSame {x₁ x₂ c ets acts reqty ety oc₁ oc₂}
    (hnal : ¬ IsActionLitMem x₁ x₂ acts)
    (ih₁ : TypeOfSound x₁ c ⟨ets, acts, reqty⟩ (.entity ety) oc₁)
    (ih₂ : TypeOfSound x₂ c ⟨ets, acts, reqty⟩ (.entity ety) oc₂) :
    TypeOfSound (.binaryApp .mem x₁ x₂) c ⟨ets, acts, reqty⟩ (.bool .anyBool) [] :=
  sound_binaryAppMemEntityEntity (.refl _ _ _) hnal ih₁ ih₂

/-- A tag hole: `x₁.hasTag(x₂)` followed by a use of the tag it grants, as an `and`. -/
theorem sound_andHasTagUse {x₁ x₂ x₃ c ets acts reqty ety ty S c' b oc₁ oc₂}
    (htags : HasTagSchema ets ety ty) (hcap : ¬ CapTagMem x₁ x₂ c)
    (ih₁ : TypeOfSound x₁ c ⟨ets, acts, reqty⟩ (.entity ety) oc₁)
    (ih₂ : TypeOfSound x₂ c ⟨ets, acts, reqty⟩ .string oc₂)
    (hm : CapMerge c [(x₁, .tag x₂ ety S)] c') (hnf : NotFf b)
    (ih₃ : TypeOfSound x₃ c' ⟨ets, acts, reqty⟩ (.bool b) []) :
    TypeOfSound (.and (.binaryApp .hasTag x₁ x₂) x₃) c ⟨ets, acts, reqty⟩ (.bool .anyBool)
      [(x₁, .tag x₂ ety S)] := by
  have ih₀ := sound_hasTagAnyBool (S := S) htags hcap ih₁ ih₂
  have hout := capMerge_append [(x₁, .tag x₂ ety S)] []
  have hend : CapsEquiv (eraseCaps [(x₁, .tag x₂ ety S)]) (eraseCaps ([(x₁, .tag x₂ ety S)] ++ [])) :=
    fun _ => by simp only [List.append_nil]
  cases hnf
  · exact (sound_andAnyTt ih₀ hm ih₃ hout).of_equiv hend.symm
  · exact (sound_andAnyAny ih₀ hm ih₃ hout).of_equiv hend.symm

/-- A tag hole: `x₁.hasTag(x₂)` followed by a branch that uses the tag it grants, as an `ite`. -/
theorem sound_iteHasTagUse {x₁ x₂ x₃ x₄ c ets acts reqty ety ty S c' t₃ t₄ lubTy c₄ oc₁ oc₂}
    (htags : HasTagSchema ets ety ty) (hcap : ¬ CapTagMem x₁ x₂ c)
    (ih₁ : TypeOfSound x₁ c ⟨ets, acts, reqty⟩ (.entity ety) oc₁)
    (ih₂ : TypeOfSound x₂ c ⟨ets, acts, reqty⟩ .string oc₂)
    (hm : CapMerge c [(x₁, .tag x₂ ety S)] c')
    (ih₃ : TypeOfSound x₃ c' ⟨ets, acts, reqty⟩ t₃ [])
    (ih₄ : TypeOfSound x₄ c ⟨ets, acts, reqty⟩ t₄ c₄) (hlub : Lub t₃ t₄ lubTy) :
    TypeOfSound (.ite (.binaryApp .hasTag x₁ x₂) x₃ x₄) c ⟨ets, acts, reqty⟩ lubTy
      (capIntersect [(x₁, .tag x₂ ety S)] c₄) := by
  have ih₀ := sound_hasTagAnyBool (S := S) htags hcap ih₁ ih₂
  have hout := capMerge_append [(x₁, .tag x₂ ety S)] []
  have hint := sound_iteAnyBool ih₀ hm ih₃ ih₄ hlub hout
  refine hint.of_equiv ?_
  intro k
  simp only [capIntersect_mem, List.append_nil]

/-! ### The induction -/

/-- Soundness of `HasType`, by mutual induction on the derivation: every rule is one of the lemmas
    above. Every derivation is a successful run of `typeOf` on the erased capabilities, with
    capabilities set-equal to the erased output. -/
theorem hasType_sound {decl : EntityCheck} {syn : SyntaxCheck} {x : Expr} {c : TCaps}
    {env : TypeEnv} {ty : CedarType} {cout : TCaps} (hwf : EnvAssumptions env)
    (h : HasType decl syn x c env ty cout) : TypeOfSound x c env ty cout := by
  revert hwf
  refine HasType.rec
    (motive_1 := fun x c env ty cout _ => EnvAssumptions env → TypeOfSound x c env ty cout)
    (motive_2 := fun xs c env tys _ => EnvAssumptions env → ListSound xs c env tys)
    (motive_3 := fun _ axs c env atys _ => EnvAssumptions env → FieldsSound axs c env atys)
    (motive_4 := fun f args c env ty _ => EnvAssumptions env → TypeOfSound (.call f args) c env ty [])
    (motive_5 := fun _ axs c env rty _ => EnvAssumptions env → ∃ txs,
      axs.mapM (fun ax => (typeOf ax.2 (eraseCaps c) env).map (fun r => (ax.1, r.1))) = .ok txs ∧
      Map.make (txs.map (fun p => (p.1, Qualified.required p.2.typeOf))) = rty)
    (motive_6 := fun axs c env atys _ => EnvAssumptions env → FieldsSound axs c env atys)
    (motive_7 := fun x c env _ fs cout _ => EnvAssumptions env →
      TypeOfSound x c env (.record (.mk fs)) cout)
    (motive_8 := fun x c env _ fs cout _ => EnvAssumptions env →
      TypeOfSound x c env (.record (.mk fs)) cout)
    (motive_9 := fun _ axs c env _ atys _ => EnvAssumptions env → FieldsSound axs c env atys)
    (motive_10 := fun x c env ty _ _ _ _ => EnvAssumptions env →
      ∃ tx c', typeOf x (eraseCaps c) env = .ok (tx, c') ∧ tx.typeOf = ty)
    (motive_11 := fun h hty x c env ty _ => EnvAssumptions env →
      TypeOfSound h c env hty [] → TypeOfSound x c env ty [])
    ?litBoolTrue ?litBoolFalse ?litInt ?litString ?litEntity ?varPrincipal ?varAction ?varResource
    ?varContext ?unaryAppNotTt ?unaryAppNotFf ?unaryAppNotAny ?unaryAppNeg ?unaryAppIsEmpty
    ?unaryAppLike ?unaryAppIsTrue ?unaryAppIsFalse ?binaryAppEqLitSame ?binaryAppEqLitDiff
    ?binaryAppEqNonLitLub ?binaryAppEqEntityDiff ?binaryAppLessInt ?binaryAppLessDatetime
    ?binaryAppLessDuration ?binaryAppLessEqInt ?binaryAppLessEqDatetime ?binaryAppLessEqDuration
    ?binaryAppAdd ?binaryAppSub ?binaryAppMul ?binaryAppContains ?binaryAppContainsAll
    ?binaryAppContainsAny ?binaryAppMemEntityEntity ?binaryAppMemEntitySet
    ?binaryAppMemEntityEntityFf ?binaryAppMemEntitySetFf ?binaryAppMemActionEntityFf
    ?binaryAppMemActionSetFf ?binaryAppMemActionLitTt ?binaryAppMemActionLitFf
    ?binaryAppMemActionLitSetTt ?binaryAppMemActionLitSetFf ?hasAttrRecord ?hasAttrRecordNotFound
    ?hasAttrEntity ?hasAttrEntityNotFound ?hasAttrEnum ?hasAttrActionFf ?extHasAttr
    ?getAttrRecordReq ?getAttrRecordOpt ?getAttrPath ?getAttrEntityReq ?getAttrEntityOpt
    ?hasTagAnyBool ?hasTagTt ?hasTagFf ?hasTagActionFf ?getTag ?andHasTagUse ?iteHasTagUse ?iteTt
    ?iteFf ?iteAnyBool ?andShort ?andTtFf ?andTtTt ?andTtAny ?andAnyFf ?andAnyTt ?andAnyAny
    ?orShort ?orFfThen ?orAnyTt ?orAnyFf ?orAnyAny ?set ?record ?callExt ?listNil ?listCons
    ?recNil ?recCons ?decimal ?ip ?datetime ?duration ?lessThan ?lessThanOrEqual ?greaterThan
    ?greaterThanOrEqual ?isIpv4 ?isIpv6 ?isLoopback ?isMulticast ?isInRange ?offset
    ?durationSince ?toDate ?toTime ?toMilliseconds ?toSeconds ?toMinutes ?toHours ?toDays
    ?sorted ?lax ?fldNil ?fldCons ?pbContext ?pbEntityAttrReq ?pbEntityAttrOpt ?pbTag ?pbRecord
    ?pbIteTt ?pbIteFf ?pbIteAnyBool ?reBase ?reStep ?rfLeaf ?rfNest ?rfSkip ?hpsRequestVar
    ?hpsEntityType ?hpsAnyExpr ?uhHere ?uhEqL ?uhEqR ?uhCmpL ?uhCmpR ?uhArithL ?uhArithR ?uhNeg
    ?uhNotTt ?uhNotFf ?uhNotAny ?uhLike ?uhIsEmpty ?uhContainsL ?uhContainsR ?uhMemSameL
    ?uhMemSameR ?uhGetAttrRecord h
  case litBoolTrue => intros; exact sound_litBoolTrue
  case litBoolFalse => intros; exact sound_litBoolFalse
  case litInt => intros; exact sound_litInt
  case litString => intros; exact sound_litString
  case litEntity => intros; rename_i hv _; exact sound_litEntity hv
  case varPrincipal => intros; rename_i _; exact sound_varPrincipal
  case varAction => intros; rename_i _; exact sound_varAction
  case varResource => intros; rename_i _; exact sound_varResource
  case varContext => intros; rename_i _; exact sound_varContext
  case unaryAppNotTt => intros; rename_i _ ih hwf; exact sound_unaryAppNotTt (ih hwf)
  case unaryAppNotFf => intros; rename_i _ ih hwf; exact sound_unaryAppNotFf (ih hwf)
  case unaryAppNotAny => intros; rename_i _ ih hwf; exact sound_unaryAppNotAny (ih hwf)
  case unaryAppNeg => intros; rename_i _ ih hwf; exact sound_unaryAppNeg (ih hwf)
  case unaryAppIsEmpty => intros; rename_i _ ih hwf; exact sound_unaryAppIsEmpty (ih hwf)
  case unaryAppLike => intros; rename_i _ ih hwf; exact sound_unaryAppLike (ih hwf)
  case unaryAppIsTrue => intros; rename_i _ _ ih hwf; exact sound_unaryAppIsTrue (ih hwf)
  case unaryAppIsFalse => intros; rename_i _ _ hne _ ih hwf; exact sound_unaryAppIsFalse hne (ih hwf)
  case binaryAppEqLitSame => intros; rename_i _ ih hwf; exact sound_binaryAppEqLitSame (ih hwf)
  case binaryAppEqLitDiff => intros; rename_i hne _ _ ih₁ ih₂ hwf; exact sound_binaryAppEqLitDiff hne (ih₁ hwf) (ih₂ hwf)
  case binaryAppEqNonLitLub => intros; rename_i hlub _ _ hnl ih₁ ih₂ hwf; exact sound_binaryAppEqNonLitLub hlub (ih₁ hwf) (ih₂ hwf) hnl
  case binaryAppEqEntityDiff => intros; rename_i _ _ hne _ _ hnl ih₁ ih₂ hwf; exact sound_binaryAppEqEntityDiff hne (ih₁ hwf) (ih₂ hwf) hnl
  case binaryAppLessInt => intros; rename_i _ _ ih₁ ih₂ hwf; exact sound_binaryAppLessInt (ih₁ hwf) (ih₂ hwf)
  case binaryAppLessDatetime => intros; rename_i _ _ ih₁ ih₂ hwf; exact sound_binaryAppLessDatetime (ih₁ hwf) (ih₂ hwf)
  case binaryAppLessDuration => intros; rename_i _ _ ih₁ ih₂ hwf; exact sound_binaryAppLessDuration (ih₁ hwf) (ih₂ hwf)
  case binaryAppLessEqInt => intros; rename_i _ _ ih₁ ih₂ hwf; exact sound_binaryAppLessEqInt (ih₁ hwf) (ih₂ hwf)
  case binaryAppLessEqDatetime => intros; rename_i _ _ ih₁ ih₂ hwf; exact sound_binaryAppLessEqDatetime (ih₁ hwf) (ih₂ hwf)
  case binaryAppLessEqDuration => intros; rename_i _ _ ih₁ ih₂ hwf; exact sound_binaryAppLessEqDuration (ih₁ hwf) (ih₂ hwf)
  case binaryAppAdd => intros; rename_i _ _ ih₁ ih₂ hwf; exact sound_binaryAppAdd (ih₁ hwf) (ih₂ hwf)
  case binaryAppSub => intros; rename_i _ _ ih₁ ih₂ hwf; exact sound_binaryAppSub (ih₁ hwf) (ih₂ hwf)
  case binaryAppMul => intros; rename_i _ _ ih₁ ih₂ hwf; exact sound_binaryAppMul (ih₁ hwf) (ih₂ hwf)
  case binaryAppContains => intros; rename_i hlub _ _ ih₁ ih₂ hwf; exact sound_binaryAppContains hlub (ih₁ hwf) (ih₂ hwf)
  case binaryAppContainsAll => intros; rename_i hlub _ _ ih₁ ih₂ hwf; exact sound_binaryAppContainsAll hlub (ih₁ hwf) (ih₂ hwf)
  case binaryAppContainsAny => intros; rename_i hlub _ _ ih₁ ih₂ hwf; exact sound_binaryAppContainsAny hlub (ih₁ hwf) (ih₂ hwf)
  case binaryAppMemEntityEntity => intros; rename_i _ hd hnal _ _ ih₁ ih₂ hwf; exact sound_binaryAppMemEntityEntity hd hnal (ih₁ hwf) (ih₂ hwf)
  case binaryAppMemEntitySet => intros; rename_i _ hd hnal _ _ ih₁ ih₂ hwf; exact sound_binaryAppMemEntitySet hd hnal (ih₁ hwf) (ih₂ hwf)
  case binaryAppMemEntityEntityFf => intros; rename_i _ _ hnd hnal _ _ ih₁ ih₂ hwf; exact sound_binaryAppMemEntityEntityFf hnd hnal (ih₁ hwf) (ih₂ hwf)
  case binaryAppMemEntitySetFf => intros; rename_i _ _ hnd hnal _ _ ih₁ ih₂ hwf; exact sound_binaryAppMemEntitySetFf hnd hnal (ih₁ hwf) (ih₂ hwf)
  case binaryAppMemActionEntityFf => intros; rename_i hnc hne hnmd hnal _ _ ih₁ ih₂ hwf; exact sound_binaryAppMemActionEntityFf hwf hnc hne hnmd hnal (ih₁ hwf) (ih₂ hwf)
  case binaryAppMemActionSetFf => intros; rename_i hnc hne hnmd hnal _ _ ih₁ ih₂ hwf; exact sound_binaryAppMemActionSetFf hwf hnc hne hnmd hnal (ih₁ hwf) (ih₂ hwf)
  case binaryAppMemActionLitTt => intros; rename_i hdesc _ _ ih₁ ih₂ hwf; exact sound_binaryAppMemActionLitTt hdesc (ih₁ hwf) (ih₂ hwf)
  case binaryAppMemActionLitFf => intros; rename_i hdesc _ _ ih₁ ih₂ hwf; exact sound_binaryAppMemActionLitFf hdesc (ih₁ hwf) (ih₂ hwf)
  case binaryAppMemActionLitSetTt => intros; rename_i hmem hin _ _ ih₁ ih₂ hwf; exact sound_binaryAppMemActionLitSetTt hmem hin (ih₁ hwf) (ih₂ hwf)
  case binaryAppMemActionLitSetFf => intros; rename_i hmem hnin _ _ ih₁ ih₂ hwf; exact sound_binaryAppMemActionLitSetFf hmem hnin (ih₁ hwf) (ih₂ hwf)
  case hasAttrRecord => intros; rename_i _ hin ih hwf; exact sound_hasAttrRecord (ih hwf) hin
  case hasAttrRecordNotFound => intros; rename_i _ hnk ih hwf; exact sound_hasAttrRecordNotFound (ih hwf) hnk
  case hasAttrEntity => intros; rename_i hma _ hin ih hwf; exact sound_hasAttrEntity hma (ih hwf) hin
  case hasAttrEntityNotFound => intros; rename_i hma _ hnk ih hwf; exact sound_hasAttrEntityNotFound hma (ih hwf) hnk
  case hasAttrEnum => intros; rename_i hme _ ih hwf; exact sound_hasAttrEnum hme (ih hwf)
  case hasAttrActionFf => intros; rename_i hnc hpk _ ih hwf; exact sound_hasAttrActionFf hnc hpk (ih hwf)
  case extHasAttr => intros; rename_i _ _ hch ih hwf; exact sound_extHasAttr (ih hwf) hch
  case getAttrRecordReq => intros; rename_i _ hmc ih hwf; exact sound_getAttrRecordReq (ih hwf) hmc
  case getAttrRecordOpt => intros; rename_i hcap _ hmc ih hwf; exact sound_getAttrRecordOpt hcap (ih hwf) hmc
  case getAttrPath => intros; rename_i _ hg ih hwf; exact sound_getAttrPath (ih hwf) hg
  case getAttrEntityReq => intros; rename_i hma _ hmc ih hwf; exact sound_getAttrEntityReq hma (ih hwf) hmc
  case getAttrEntityOpt => intros; rename_i hcap _ hma hmc ih hwf; exact sound_getAttrEntityOpt hcap (ih hwf) hma hmc
  case hasTagAnyBool => intros; rename_i htags hcap _ _ _ ih₁ ih₂ hwf; exact sound_hasTagAnyBool htags hcap (ih₁ hwf) (ih₂ hwf)
  case hasTagTt => intros; rename_i hcap htags _ _ ih₁ ih₂ hwf; exact sound_hasTagTt hcap htags (ih₁ hwf) (ih₂ hwf)
  case hasTagFf => intros; rename_i hnt _ _ ih₁ ih₂ hwf; exact sound_hasTagFf hnt (ih₁ hwf) (ih₂ hwf)
  case hasTagActionFf => intros; rename_i hnc hpk _ _ ih₁ ih₂ hwf; exact sound_hasTagActionFf hnc hpk (ih₁ hwf) (ih₂ hwf)
  case getTag => intros; rename_i hcap htags _ _ ih₁ ih₂ hwf; exact sound_getTag hcap htags (ih₁ hwf) (ih₂ hwf)
  case andHasTagUse => intros; rename_i htags hcap _ _ _ hm _ hnf _ ih₁ ih₂ ihh ihu hwf; exact sound_andHasTagUse htags hcap (ih₁ hwf) (ih₂ hwf) hm hnf (ihu hwf (ihh hwf))
  case iteHasTagUse => intros; rename_i htags hcap _ _ _ hm _ _ _ hlub ih₁ ih₂ ihh ihu ih₄ hwf; exact sound_iteHasTagUse htags hcap (ih₁ hwf) (ih₂ hwf) hm (ihu hwf (ihh hwf)) (ih₄ hwf) hlub
  case iteTt => intros; rename_i _ hm _ hout _ ih₁ ih₂ hwf; exact sound_iteTt (ih₁ hwf) hm (ih₂ hwf) hout
  case iteFf => intros; rename_i _ _ _ ih₁ ih₃ hwf; exact sound_iteFf (ih₁ hwf) (ih₃ hwf)
  case iteAnyBool => intros; rename_i _ hm _ _ hlub hout ih₁ ih₂ ih₃ hwf; exact sound_iteAnyBool (ih₁ hwf) hm (ih₂ hwf) (ih₃ hwf) hlub hout
  case andShort => intros; rename_i _ _ ih hwf; exact sound_andShort (ih hwf)
  case andTtFf => intros; rename_i _ hm _ ih₁ ih₂ hwf; exact sound_andTtFf (ih₁ hwf) hm (ih₂ hwf)
  case andTtTt => intros; rename_i _ hm _ hout ih₁ ih₂ hwf; exact sound_andTtTt (ih₁ hwf) hm (ih₂ hwf) hout
  case andTtAny => intros; rename_i _ hm _ hout ih₁ ih₂ hwf; exact sound_andTtAny (ih₁ hwf) hm (ih₂ hwf) hout
  case andAnyFf => intros; rename_i _ hm _ ih₁ ih₂ hwf; exact sound_andAnyFf (ih₁ hwf) hm (ih₂ hwf)
  case andAnyTt => intros; rename_i _ hm _ hout ih₁ ih₂ hwf; exact sound_andAnyTt (ih₁ hwf) hm (ih₂ hwf) hout
  case andAnyAny => intros; rename_i _ hm _ hout ih₁ ih₂ hwf; exact sound_andAnyAny (ih₁ hwf) hm (ih₂ hwf) hout
  case orShort => intros; rename_i _ _ ih hwf; exact sound_orShort (ih hwf)
  case orFfThen => intros; rename_i _ _ ih₁ ih₂ hwf; exact sound_orFfThen (ih₁ hwf) (ih₂ hwf)
  case orAnyTt => intros; rename_i _ _ ih₁ ih₂ hwf; exact sound_orAnyTt (ih₁ hwf) (ih₂ hwf)
  case orAnyFf => intros; rename_i _ _ ih₁ ih₂ hwf; exact sound_orAnyFf (ih₁ hwf) (ih₂ hwf)
  case orAnyAny => intros; rename_i _ _ ih₁ ih₂ hwf; exact sound_orAnyAny (ih₁ hwf) (ih₂ hwf)
  case set => intros; rename_i _ _ hlub ih_x ih_xs hwf; exact sound_set hlub (ih_x hwf) (ih_xs hwf)
  case record => intros; rename_i _ ih hwf; exact sound_record (ih hwf)
  case callExt => intros; rename_i _ ih hwf; exact ih hwf
  case listNil => intros; rename_i hwf; exact sound_listNil
  case listCons => intros; rename_i _ _ ih_x ih_xs hwf; exact sound_listCons (ih_x hwf) (ih_xs hwf)
  case recNil => intros; rename_i hwf; exact sound_fieldsNil
  case recCons => intros; rename_i _ _ _ ih_x ih_xs hwf; exact sound_fieldsCons (ih_x hwf) (ih_xs hwf)
  case decimal => intros; rename_i hd hwf; exact sound_callDecimal hd
  case ip => intros; rename_i hd hwf; exact sound_callIp hd
  case datetime => intros; rename_i hd hwf; exact sound_callDatetime hd
  case duration => intros; rename_i hd hwf; exact sound_callDuration hd
  case lessThan => intros; rename_i _ _ iha ihb hwf; exact sound_callLessThan (iha hwf) (ihb hwf)
  case lessThanOrEqual => intros; rename_i _ _ iha ihb hwf; exact sound_callLessThanOrEqual (iha hwf) (ihb hwf)
  case greaterThan => intros; rename_i _ _ iha ihb hwf; exact sound_callGreaterThan (iha hwf) (ihb hwf)
  case greaterThanOrEqual => intros; rename_i _ _ iha ihb hwf; exact sound_callGreaterThanOrEqual (iha hwf) (ihb hwf)
  case offset => intros; rename_i _ _ iha ihb hwf; exact sound_callOffset (iha hwf) (ihb hwf)
  case durationSince => intros; rename_i _ _ iha ihb hwf; exact sound_callDurationSince (iha hwf) (ihb hwf)
  case isIpv4 => intros; rename_i _ ih hwf; exact sound_callIsIpv4 (ih hwf)
  case isIpv6 => intros; rename_i _ ih hwf; exact sound_callIsIpv6 (ih hwf)
  case isLoopback => intros; rename_i _ ih hwf; exact sound_callIsLoopback (ih hwf)
  case isMulticast => intros; rename_i _ ih hwf; exact sound_callIsMulticast (ih hwf)
  case toDate => intros; rename_i _ ih hwf; exact sound_callToDate (ih hwf)
  case toTime => intros; rename_i _ ih hwf; exact sound_callToTime (ih hwf)
  case toMilliseconds => intros; rename_i _ ih hwf; exact sound_callToMilliseconds (ih hwf)
  case toSeconds => intros; rename_i _ ih hwf; exact sound_callToSeconds (ih hwf)
  case toMinutes => intros; rename_i _ ih hwf; exact sound_callToMinutes (ih hwf)
  case toHours => intros; rename_i _ ih hwf; exact sound_callToHours (ih hwf)
  case toDays => intros; rename_i _ ih hwf; exact sound_callToDays (ih hwf)
  case isInRange => intros; rename_i _ hip _ ih_a ih_xs hwf; exact sound_callIsInRange (ih_a hwf) hip (ih_xs hwf)
  case sorted => intros; rename_i hsort _ ih hwf; exact sound_recordSorted hsort (ih hwf)
  case lax => intros; rename_i _ ih hwf; exact sound_recordLax (ih hwf)
  case fldNil => intros; rename_i hwf; exact sound_fieldsNil
  case fldCons => intros; rename_i _ _ ih_x ih_xs hwf; exact sound_fieldsCons (ih_x hwf) (ih_xs hwf)
  case pbContext => intros; rename_i _ hwf; exact sound_pathBaseContext
  case pbEntityAttrReq => intros; rename_i hr _ ih hwf; exact sound_pathBaseEntityAttrReq hr (ih hwf)
  case pbEntityAttrOpt => intros; rename_i hcap _ hr ih hwf; exact sound_pathBaseEntityAttrOpt hcap (ih hwf) hr
  case pbTag => intros; rename_i hcap _ htags _ _ ih₁ ih₂ hwf; exact sound_pathBaseTag hcap (ih₁ hwf) htags (ih₂ hwf)
  case pbRecord => intros; rename_i hsort _ ih hwf; exact sound_pathBaseRecord hsort (ih hwf)
  case pbIteTt => intros; rename_i _ hm _ hout _ ih₁ ih₂ hwf; exact sound_iteTt (ih₁ hwf) hm (ih₂ hwf) hout
  case pbIteFf => intros; rename_i _ _ _ ih₁ ih₃ hwf; exact sound_iteFf (ih₁ hwf) (ih₃ hwf)
  case pbIteAnyBool => intros; rename_i _ hm _ _ hlr _ hout ih₁ ih₂ ih₃ hwf; exact sound_iteAnyBool (ih₁ hwf) hm (ih₂ hwf) (ih₃ hwf) (lubReach_lub hlr) hout
  case reBase => intros; rename_i _ ih hwf; exact ih hwf
  case reStep => intros; rename_i _ hg ih hwf; exact sound_reachExprStep (ih hwf) hg
  case rfLeaf => intros; rename_i _ _ _ ih_x ih hwf; exact sound_fieldsCons (ih_x hwf) (ih hwf)
  case rfNest => intros; rename_i _ _ _ ih_x ih hwf; exact sound_fieldsCons (ih_x hwf) (ih hwf)
  case rfSkip => intros; rename_i _ _ _ ih_x ih hwf; exact sound_fieldsCons (ih_x hwf) (ih hwf)
  case hpsRequestVar => intros; rename_i hstep _ hwf; exact sound_hasPathStartRequestVar hstep
  case hpsEntityType => intros; rename_i _ _ ih hwf; exact sound_hasPathStartExpr (ih hwf)
  case hpsAnyExpr => intros; rename_i _ _ ih hwf; exact sound_hasPathStartExpr (ih hwf)
  case uhHere => intros; rename_i hwf hole; exact hole
  case uhEqL => intros; rename_i _ _ hlub hnl ih₁ ih₂ hwf hole; exact sound_binaryAppEqNonLitLub hlub (ih₁ hwf hole) (ih₂ hwf) hnl
  case uhEqR => intros; rename_i _ _ hlub hnl ih₁ ih₂ hwf hole; exact sound_binaryAppEqNonLitLub hlub (ih₁ hwf) (ih₂ hwf hole) hnl
  case uhCmpL => intros; rename_i hop _ hot _ ih₁ ih₂ hwf hole; exact sound_cmp hop hot (ih₁ hwf hole) (ih₂ hwf)
  case uhCmpR => intros; rename_i hop _ hot _ ih₁ ih₂ hwf hole; exact sound_cmp hop hot (ih₂ hwf) (ih₁ hwf hole)
  case uhArithL => intros; rename_i hop _ _ ih₁ ih₂ hwf hole; exact sound_arith hop (ih₁ hwf hole) (ih₂ hwf)
  case uhArithR => intros; rename_i hop _ _ ih₁ ih₂ hwf hole; exact sound_arith hop (ih₁ hwf) (ih₂ hwf hole)
  case uhNeg => intros; rename_i _ ih hwf hole; exact sound_unaryAppNeg (ih hwf hole)
  case uhNotTt => intros; rename_i _ ih hwf hole; exact sound_unaryAppNotTt (ih hwf hole)
  case uhNotFf => intros; rename_i _ ih hwf hole; exact sound_unaryAppNotFf (ih hwf hole)
  case uhNotAny => intros; rename_i _ ih hwf hole; exact sound_unaryAppNotAny (ih hwf hole)
  case uhLike => intros; rename_i _ ih hwf hole; exact sound_unaryAppLike (ih hwf hole)
  case uhIsEmpty => intros; rename_i _ ih hwf hole; exact sound_unaryAppIsEmpty (ih hwf hole)
  case uhContainsL => intros; rename_i _ _ hlub ih₁ ih₂ hwf hole; exact sound_binaryAppContains hlub (ih₁ hwf hole) (ih₂ hwf)
  case uhContainsR => intros; rename_i _ _ hlub ih₁ ih₂ hwf hole; exact sound_binaryAppContains hlub (ih₂ hwf) (ih₁ hwf hole)
  case uhMemSameL => intros; rename_i _ _ _ hnal ih₁ ih₂ hwf hole; exact sound_memSame hnal (ih₁ hwf hole) (ih₂ hwf)
  case uhMemSameR => intros; rename_i _ _ _ hnal ih₁ ih₂ hwf hole; exact sound_memSame hnal (ih₂ hwf) (ih₁ hwf hole)
  case uhGetAttrRecord => intros; rename_i _ hg ih hwf hole; exact typeOfSound_getAttr (ih hwf hole) (.record _ _ _ _ _ _ hg)
