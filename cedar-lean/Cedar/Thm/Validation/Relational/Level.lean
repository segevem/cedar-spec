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

public import Cedar.Thm.Validation.Relational.Policy
public import Cedar.Validation.Relational.Level
import Batteries.Data.List.Lemmas
import all Cedar.Data.List
import all Cedar.Data.Map
import all Cedar.Data.Set
import all Cedar.Spec.Policy
import all Cedar.Spec.Value
import all Cedar.Validation.EnvironmentValidator
import all Cedar.Validation.Levels
import all Cedar.Validation.Typechecker
import all Cedar.Validation.TypedExpr
import all Cedar.Validation.Types
import all Cedar.Validation.Validator

/-! # `ValidPolicyAtLevel` characterizes `validateWithLevel` -/

@[expose] public section

namespace Cedar.Validation.Relational

open Cedar.Spec
open Cedar.Data
open Cedar.Validation

/-! ## `HasType` premises and `typeOf` -/

/-- A `HasType` derivation under capabilities equivalent to `c` determines the type `typeOf`
    gives under `c`, and the capabilities it earns up to equivalence. -/
theorem hasType_det {decl : EntityCheck} {syn : SyntaxCheck} {env : TypeEnv}
    (hwf : EnvAssumptions env) {x : Expr}
    {c₀ c : Capabilities} {ty : CedarType} {ca : Capabilities} {tx : TypedExpr} {c₁ : Capabilities}
    (hHT : HasType decl syn x c₀ env ty ca) (hc : CapsEquiv c₀ c) (h : typeOf x c env = .ok (tx, c₁)) :
    tx.typeOf = ty ∧ CapsEquiv ca c₁ := by
  obtain ⟨tx', c₁', h', hty, hca⟩ := hasType_sound hwf hHT
  obtain ⟨o, ho, hco⟩ := typeOf_capsEquiv hc h'
  cases h.symm.trans ho
  exact ⟨hty, hca.trans hco⟩

/-- A typed subexpression has a `HasType` derivation under any equivalent capabilities. -/
theorem hasType_of_typeOf {env : TypeEnv} (hwf : EnvAssumptions env) {x : Expr}
    {c₀ c : Capabilities} {tx : TypedExpr} {c₁ : Capabilities}
    (h : typeOf x c env = .ok (tx, c₁)) (hc : CapsEquiv c₀ c) :
    ∃ ca, HasType .unchecked .any x c₀ env tx.typeOf ca ∧ CapsEquiv ca c₁ := by
  obtain ⟨o, ho, hco⟩ := typeOf_capsEquiv hc.symm h
  obtain ⟨cout, hHT, hce⟩ := typeOf_complete hwf ho
  exact ⟨cout, hHT, hce.trans hco.symm⟩

/-! ## Shapes of typed expressions -/

private theorem typeOfLit_shape {p : Prim} {env : TypeEnv} {tx : TypedExpr} {c' : Capabilities}
    (h : typeOfLit p env = .ok (tx, c')) : ∃ ty, tx = .lit p ty := by
  simp only [typeOfLit] at h
  split at h <;> (try split at h) <;>
    simp only [ok, err, Function.comp, Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    exact ⟨_, h.1.symm⟩

private theorem typeOfVar_shape {v : Var} {env : TypeEnv} {tx : TypedExpr} {c' : Capabilities}
    (h : typeOfVar v env = .ok (tx, c')) : ∃ ty, tx = .var v ty := by
  simp only [typeOfVar] at h
  split at h <;> simp only [ok, Function.comp, Except.ok.injEq, Prod.mk.injEq] at h <;>
    exact ⟨_, h.1.symm⟩

private theorem typeOfIf_shape {tx₁ : TypedExpr} {c₁ : Capabilities} {r₂ r₃ : ResultType}
    {tx : TypedExpr} {c' : Capabilities} (h : typeOfIf (tx₁, c₁) r₂ r₃ = .ok (tx, c')) :
    (tx₁.typeOf = .bool .tt ∧ ∃ tx₂ c₂, r₂ = .ok (tx₂, c₂) ∧ tx = .ite tx₁ tx₂ tx₂ tx₂.typeOf) ∨
    (tx₁.typeOf = .bool .ff ∧ ∃ tx₃ c₃, r₃ = .ok (tx₃, c₃) ∧ tx = .ite tx₁ tx₃ tx₃ tx₃.typeOf) ∨
    (tx₁.typeOf = .bool .anyBool ∧ ∃ tx₂ c₂ tx₃ c₃ ty, r₂ = .ok (tx₂, c₂) ∧ r₃ = .ok (tx₃, c₃) ∧
      tx = .ite tx₁ tx₂ tx₃ ty) := by
  simp only [typeOfIf] at h
  split at h
  next heq =>
    obtain ⟨⟨tx₂, c₂⟩, h2, h⟩ := do_eq_ok.mp h
    exact .inl ⟨heq, tx₂, c₂, h2, (ok_inj h).1.symm⟩
  next heq =>
    obtain ⟨⟨tx₃, c₃⟩, h3, h⟩ := do_eq_ok.mp h
    exact .inr (.inl ⟨heq, tx₃, c₃, h3, (ok_inj h).1.symm⟩)
  next heq =>
    obtain ⟨⟨tx₂, c₂⟩, h2, h⟩ := do_eq_ok.mp h
    obtain ⟨⟨tx₃, c₃⟩, h3, h⟩ := do_eq_ok.mp h
    split at h
    next ty _ =>
      exact .inr (.inr ⟨heq, tx₂, c₂, tx₃, c₃, ty, h2, h3, (ok_inj h).1.symm⟩)
    next => simp [err] at h
  next => simp [err] at h

private theorem typeOfAnd_shape {tx₁ : TypedExpr} {c₁ : Capabilities} {r₂ : ResultType}
    {tx : TypedExpr} {c' : Capabilities} (h : typeOfAnd (tx₁, c₁) r₂ = .ok (tx, c')) :
    (tx₁.typeOf = .bool .ff ∧ tx = tx₁) ∨
    (∃ b₁, tx₁.typeOf = .bool b₁ ∧ b₁ ≠ .ff ∧
      ∃ tx₂ c₂ ty, r₂ = .ok (tx₂, c₂) ∧ tx = .and tx₁ tx₂ ty) := by
  simp only [typeOfAnd] at h
  split at h
  next heq =>
    exact .inl ⟨heq, (ok_inj h).1.symm⟩
  next b₁ hne heq =>
    obtain ⟨⟨tx₂, c₂⟩, h2, h⟩ := do_eq_ok.mp h
    refine .inr ⟨b₁, heq, hne, tx₂, c₂, ?_⟩
    split at h <;> simp only [ok, err, Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
      exact ⟨_, h2, h.1.symm⟩
  next => simp [err] at h

private theorem typeOfOr_shape {tx₁ : TypedExpr} {c₁ : Capabilities} {r₂ : ResultType}
    {tx : TypedExpr} {c' : Capabilities} (h : typeOfOr (tx₁, c₁) r₂ = .ok (tx, c')) :
    (tx₁.typeOf = .bool .tt ∧ tx = tx₁) ∨
    (∃ b₁, tx₁.typeOf = .bool b₁ ∧ b₁ ≠ .tt ∧
      ∃ tx₂ c₂ ty, r₂ = .ok (tx₂, c₂) ∧ tx = .or tx₁ tx₂ ty) := by
  simp only [typeOfOr] at h
  split at h
  next heq =>
    exact .inl ⟨heq, (ok_inj h).1.symm⟩
  next heq =>
    obtain ⟨⟨tx₂, c₂⟩, h2, h⟩ := do_eq_ok.mp h
    refine .inr ⟨.ff, heq, nofun, tx₂, c₂, ?_⟩
    split at h <;> simp only [ok, err, Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at h
    exact ⟨_, h2, h.1.symm⟩
  next b₁ hne _ heq =>
    obtain ⟨⟨tx₂, c₂⟩, h2, h⟩ := do_eq_ok.mp h
    refine .inr ⟨b₁, heq, hne, tx₂, c₂, ?_⟩
    split at h <;> simp only [ok, err, Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
      exact ⟨_, h2, h.1.symm⟩
  next => simp [err] at h

private theorem typeOfUnaryApp_shape {op : UnaryOp} {tx₁ tx : TypedExpr} {c' : Capabilities}
    (h : typeOfUnaryApp op tx₁ = .ok (tx, c')) : ∃ ty, tx = .unaryApp op tx₁ ty := by
  simp only [typeOfUnaryApp] at h
  split at h <;> simp only [ok, err, Function.comp, Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    exact ⟨_, h.1.symm⟩

private theorem typeOfBinaryApp_shape {op : BinaryOp} {tx₁ tx₂ : TypedExpr} {x₁ x₂ : Expr}
    {c : Capabilities} {env : TypeEnv} {tx : TypedExpr} {c' : Capabilities}
    (h : typeOfBinaryApp op tx₁ tx₂ x₁ x₂ c env = .ok (tx, c')) :
    ∃ ty, tx = .binaryApp op tx₁ tx₂ ty := by
  simp only [typeOfBinaryApp] at h
  split at h <;>
    simp only [typeOfEq, ifLubThenBool, typeOfHasTag, typeOfGetTag, ok, err, Function.comp,
      bind, Except.bind] at h <;>
    (repeat' split at h) <;>
    simp only [Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    exact ⟨_, h.1.symm⟩

private theorem typeOfHasAttr_shape {tx₁ : TypedExpr} {x : Expr} {a : Attr} {c : Capabilities}
    {env : TypeEnv} {tx : TypedExpr} {c' : Capabilities}
    (h : typeOfHasAttr tx₁ x a c env = .ok (tx, c')) :
    ∃ ty, tx = .hasAttr tx₁ a ty ∧
      ((∃ ety, tx₁.typeOf = .entity ety) ∨ (∃ rty, tx₁.typeOf = .record rty)) := by
  simp only [typeOfHasAttr] at h
  split at h
  next rty heq =>
    obtain ⟨⟨_, _⟩, -, h⟩ := do_eq_ok.mp h
    exact ⟨_, (ok_inj h).1.symm, .inr ⟨rty, heq⟩⟩
  next ety heq =>
    split at h
    next =>
      obtain ⟨⟨_, _⟩, -, h⟩ := do_eq_ok.mp h
      exact ⟨_, (ok_inj h).1.symm, .inl ⟨ety, heq⟩⟩
    next =>
      split at h <;> simp only [ok, err, Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at h
      exact ⟨_, h.1.symm, .inl ⟨ety, heq⟩⟩
  next => simp [err] at h

private theorem typeOfGetAttr_shape {tx₁ : TypedExpr} {x : Expr} {a : Attr} {c : Capabilities}
    {env : TypeEnv} {tx : TypedExpr} {c' : Capabilities}
    (h : typeOfGetAttr tx₁ x a c env = .ok (tx, c')) :
    ∃ ty, tx = .getAttr tx₁ a ty ∧
      ((∃ ety, tx₁.typeOf = .entity ety) ∨ (∃ rty, tx₁.typeOf = .record rty)) := by
  simp only [typeOfGetAttr] at h
  split at h
  next rty heq =>
    obtain ⟨⟨_, _⟩, -, h⟩ := do_eq_ok.mp h
    exact ⟨_, (ok_inj h).1.symm, .inr ⟨rty, heq⟩⟩
  next ety heq =>
    split at h
    next =>
      obtain ⟨⟨_, _⟩, -, h⟩ := do_eq_ok.mp h
      exact ⟨_, (ok_inj h).1.symm, .inl ⟨ety, heq⟩⟩
    next => simp [err] at h
  next => simp [err] at h

private theorem typeOfExtHasAttr_receiver {tx₁ : TypedExpr} {x : Expr} {a : Attr} {as' : List Attr}
    {c : Capabilities} {env : TypeEnv} {r : BoolType × Capabilities}
    (h : typeOfExtHasAttr tx₁ x (a :: as') c env = .ok r) :
    (∃ ety, tx₁.typeOf = .entity ety) ∨ (∃ rty, tx₁.typeOf = .record rty) := by
  obtain ⟨⟨tx', c'⟩, hh⟩ : ∃ r', typeOfHasAttr tx₁ x a c env = .ok r' := by
    cases as' <;> simp only [typeOfExtHasAttr] at h <;> exact (do_eq_ok.mp h).imp fun _ => And.left
  obtain ⟨_, _, hr⟩ := typeOfHasAttr_shape hh
  exact hr

private theorem typeOfSet_shape {tys : List TypedExpr} {tx : TypedExpr} {c' : Capabilities}
    (h : typeOfSet tys = .ok (tx, c')) : ∃ ty, tx = .set tys ty := by
  simp only [typeOfSet] at h
  split at h
  · simp [err] at h
  · split at h <;> simp only [ok, err, Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at h
    exact ⟨_, h.1.symm⟩

private theorem typeOfCall_shape {xfn : ExtFun} {tys : List TypedExpr} {xs : List Expr}
    {tx : TypedExpr} {c' : Capabilities} (h : typeOfCall xfn tys xs = .ok (tx, c')) :
    ∃ ty, tx = .call xfn tys ty := by
  simp only [typeOfCall] at h
  split at h <;>
    simp only [typeOfConstructor, typeOfIsInRange, ok, err, bind, Except.bind] at h <;>
    (repeat' split at h) <;>
    simp only [Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    exact ⟨_, h.1.symm⟩

/-! ## Lists and records -/

private theorem mapM_justType_forall₂ {c : Capabilities} {env : TypeEnv} {P : Expr → TypedExpr → Prop} :
    ∀ {xs : List Expr} {tys : List TypedExpr},
      xs.mapM (fun x => justType (typeOf x c env)) = .ok tys →
      (∀ x ∈ xs, ∀ {tx c'}, typeOf x c env = .ok (tx, c') → P x tx) → List.Forall₂ P xs tys :=
  fun h hP => List.mapM_implies_forall₂ (fun x _ hx hj => (justType_ok hj).elim fun _ => hP x hx) h

private theorem mapM_record_forall₂ {c : Capabilities} {env : TypeEnv} {P : Expr → TypedExpr → Prop} :
    ∀ {axs : List (Attr × Expr)} {atys : List (Attr × TypedExpr)},
      axs.mapM (fun ax => (typeOf ax.2 c env).map (fun r => (ax.1, r.1))) = .ok atys →
      (∀ ax ∈ axs, ∀ {tx c'}, typeOf ax.2 c env = .ok (tx, c') → P ax.2 tx) →
      List.Forall₂ (fun ax atx => atx.1 = ax.1 ∧ P ax.2 atx.2) axs atys :=
  fun h hP => List.mapM_implies_forall₂ (fun ax _ hax hx => by
    obtain ⟨_, ht, rfl⟩ := except_map_eq_ok.mp hx
    exact ⟨rfl, hP ax hax ht⟩) h

private theorem attach_all_val {α : Type} (l : List α) (f : α → Bool) :
    (l.attach.all fun e => f e.val) = l.all f := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  simp only [List.mem_attach, true_implies, Subtype.forall]

private theorem attach₂_all_val {α β : Type} [SizeOf α] [SizeOf β] (l : List (α × β))
    (f : α × β → Bool) : (l.attach₂.all fun e => f e.val) = l.all f := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro h p hp
    exact h _ (by simp only [List.attach₂, List.mem_pmap]; exact ⟨p, hp, rfl⟩)
  · intro h x hx
    exact h x.val (List.mem_attach₂ hx)

/-! ## Level checks of typed lists and records -/

/-- `LevelOk` and `EntityAccessOk` on `x` agree with the level checks on the typed
    expression `tx`. -/
def LevelIff (x : Expr) (c : Capabilities) (env : TypeEnv) (tx : TypedExpr) : Prop :=
  (∀ n, LevelOk x c env n ↔ tx.checkLevel env n = true) ∧
  ∀ n nmax path, EntityAccessOk x c env n nmax path ↔
    tx.checkEntityAccessLevel env n nmax path = true

theorem levelOkList_iff {c : Capabilities} {env : TypeEnv} {n : Nat} :
    ∀ {xs : List Expr} {tys : List TypedExpr}, List.Forall₂ (fun x tx => LevelIff x c env tx) xs tys →
      (LevelOkList xs c env n ↔ ∀ tx ∈ tys, tx.checkLevel env n = true)
  | [], [], .nil => ⟨fun _ => by simp, fun _ => .nil _ _ _⟩
  | x :: xs, tx :: tys, .cons hx hxs => by
    rw [List.forall_mem_cons, ← levelOkList_iff hxs, ← hx.1 n]
    exact ⟨fun (.cons _ _ _ _ _ h hs) => ⟨h, hs⟩, fun ⟨h, hs⟩ => .cons _ _ _ _ _ h hs⟩

theorem levelOkRecord_iff {c : Capabilities} {env : TypeEnv} {n : Nat} :
    ∀ {axs : List (Attr × Expr)} {atys : List (Attr × TypedExpr)},
      List.Forall₂ (fun ax atx => atx.1 = ax.1 ∧ LevelIff ax.2 c env atx.2) axs atys →
      (LevelOkRecord axs c env n ↔ ∀ p ∈ atys, p.2.checkLevel env n = true)
  | [], [], .nil => ⟨fun _ => by simp, fun _ => .nil _ _ _⟩
  | (a, x) :: axs, (a', tx) :: atys, .cons hx hxs => by
    rw [List.forall_mem_cons, ← levelOkRecord_iff hxs, ← hx.2.1 n]
    exact ⟨fun (.cons _ _ _ _ _ _ h hs) => ⟨h, hs⟩, fun ⟨h, hs⟩ => .cons _ _ _ _ _ _ h hs⟩

/-- `Map.make` keeps the first of duplicate keys, so its lookups are those of the unsorted
    list. -/
private theorem make_find?_eq_mk_find? {l : List (Attr × TypedExpr)} {k : Attr} :
    (Map.make l).find? k = (Map.mk l).find? k := by
  rw [Map.make_find?_eq_list_find?]
  simp only [Map.find?, Map.toList_mk_id]
  cases List.find? (fun x => x.fst == k) l with
  | none => rfl
  | some p => rfl

theorem recordFieldFind_find? {S : Expr → TypedExpr → Prop} {k : Attr} {x : Expr}
    {axs : List (Attr × Expr)} {atys : List (Attr × TypedExpr)}
    (h : List.Forall₂ (fun ax atx => atx.1 = ax.1 ∧ S ax.2 atx.2) axs atys)
    (hr : RecordFieldFind k x axs) : ∃ tx, (Map.mk atys).find? k = some tx ∧ S x tx := by
  induction hr generalizing atys with
  | here axs =>
    cases h with
    | @cons _ atx _ _ hx _ =>
      obtain ⟨a', tx⟩ := atx
      obtain ⟨ha, hS⟩ := hx
      simp only at ha; subst ha
      exact ⟨tx, by simp [Map.find?, Map.toList], hS⟩
  | there a' x' axs hne _ ih =>
    cases h with
    | @cons _ atx _ _ hx hxs =>
      obtain ⟨a'', tx⟩ := atx
      obtain ⟨ha, _⟩ := hx
      simp only at ha; subst ha
      obtain ⟨tx', hfind, hS⟩ := ih hxs
      refine ⟨tx', ?_, hS⟩
      have : (a'' == k) = false := beq_false_of_ne (Ne.symm hne)
      simp only [Map.find?, Map.toList, List.find?_cons, this] at hfind ⊢
      exact hfind

theorem find?_recordFieldFind {S : Expr → TypedExpr → Prop} {k : Attr} {tx : TypedExpr} :
    ∀ {axs : List (Attr × Expr)} {atys : List (Attr × TypedExpr)},
      List.Forall₂ (fun ax atx => atx.1 = ax.1 ∧ S ax.2 atx.2) axs atys →
      (Map.mk atys).find? k = some tx → ∃ x, RecordFieldFind k x axs ∧ S x tx
  | [], [], .nil, h => by simp [Map.find?, Map.toList] at h
  | (a, x) :: axs, (a', tx') :: atys, .cons ⟨ha, hS⟩ hxs, h => by
    simp only at ha; subst ha
    by_cases hk : a' = k
    · subst hk
      simp only [Map.find?, Map.toList, List.find?_cons, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact ⟨x, .here _ _ _, hS⟩
    · have : (a' == k) = false := beq_false_of_ne hk
      have h' : (Map.mk atys).find? k = some tx := by
        simp only [Map.find?, Map.toList, List.find?_cons, this] at h ⊢; exact h
      obtain ⟨x', hf, hS'⟩ := find?_recordFieldFind hxs h'
      exact ⟨x', .there _ _ _ _ _ (fun h => hk h.symm) hf, hS'⟩

theorem notTt_iff {b : BoolType} : NotTt b ↔ b ≠ .tt := by
  constructor
  · intro h; cases h <;> simp
  · intro h
    cases b with
    | tt => exact absurd rfl h
    | ff => exact .ff
    | anyBool => exact .anyBool

/-! ## The level checks of a typed expression -/

/-- Two `HasType` derivations of one subexpression under equivalent capabilities agree with
    the `typeOf` result on its Boolean type. -/
theorem hasType_bool_eq {decl : EntityCheck} {syn : SyntaxCheck} {env : TypeEnv}
    (hwf : EnvAssumptions env) {x : Expr}
    {c₀ c : Capabilities} {b : BoolType} {ca : Capabilities} {tx : TypedExpr} {c₁ : Capabilities}
    (hHT : HasType decl syn x c₀ env (.bool b) ca) (hc : CapsEquiv c₀ c)
    (h : typeOf x c env = .ok (tx, c₁)) : tx.typeOf = .bool b :=
  (hasType_det hwf hHT hc h).1

/-- **Level checking.** For an expression `x` that `typeOf` types as `tx` under capabilities
    `c`, `LevelOk` and `EntityAccessOk` (under any capabilities equivalent to `c`) agree with
    `tx.checkLevel` and `tx.checkEntityAccessLevel`. -/
theorem levelIff_of_typeOf {env : TypeEnv} (hwf : EnvAssumptions env) :
    ∀ (x : Expr) {c c₀ : Capabilities} {tx : TypedExpr} {c' : Capabilities},
      typeOf x c env = .ok (tx, c') → CapsEquiv c₀ c → LevelIff x c₀ env tx
  | .lit p, c, c₀, tx, c', h, _ => by
    simp only [typeOf] at h
    obtain ⟨ty, rfl⟩ := typeOfLit_shape h
    refine ⟨fun n => ⟨fun _ => by simp [TypedExpr.checkLevel], fun _ => .lit _ _ _ _⟩,
      fun n nmax path => ?_⟩
    obtain ⟨ets, acts, ⟨pr, act, r, ctx⟩⟩ := env
    cases p
    case entityUID uid =>
      simp only [TypedExpr.checkEntityAccessLevel, beq_iff_eq]
      exact ⟨fun (.action ..) => rfl, by rintro rfl; exact .action ..⟩
    all_goals exact iff_of_false nofun (by simp [TypedExpr.checkEntityAccessLevel])
  | .var v, c, c₀, tx, c', h, _ => by
    simp only [typeOf] at h
    obtain ⟨ty, rfl⟩ := typeOfVar_shape h
    exact ⟨fun n => ⟨fun _ => by simp [TypedExpr.checkLevel], fun _ => .var _ _ _ _⟩,
      fun n nmax path => ⟨fun _ => by simp [TypedExpr.checkEntityAccessLevel],
        fun _ => .var _ _ _ _ _ _⟩⟩
  | .ite a b e, c, c₀, tx, c', h, hc => by
    simp only [typeOf] at h
    obtain ⟨⟨tx₁, c₁⟩, h1, h⟩ := do_eq_ok.mp h
    have ih1 := levelIff_of_typeOf hwf a h1 hc
    have hdet {d s ty ca} (hHT : HasType d s a c₀ env ty ca) := (hasType_det hwf hHT hc h1).1
    obtain ⟨ca, hHTa, -⟩ := hasType_of_typeOf hwf h1 hc
    have hm₀ := capMerge_append c₀ ca
    have ihb {tx₂ c₂ d s ty ca' cca'} (h2 : typeOf b (c ∪ c₁) env = .ok (tx₂, c₂))
        (hHT : HasType d s a c₀ env ty ca') (hm : CapMerge c₀ ca' cca') :=
      levelIff_of_typeOf hwf b h2 (capMerge_capsEquiv hm hc (hasType_det hwf hHT hc h1).2)
    -- In each case below, a rule for a different guard type contradicts `hdet`.
    rcases typeOfIf_shape h with ⟨hty, tx₂, c₂, h2, rfl⟩ | ⟨hty, tx₃, c₃, h3, rfl⟩ |
      ⟨hty, tx₂, c₂, tx₃, c₃, ty, h2, h3, rfl⟩
    · rw [hty] at hHTa hdet
      refine ⟨fun n => ?_, fun n nmax path => ?_⟩
      · simp only [TypedExpr.checkLevel, Bool.and_eq_true, and_assoc, and_self]
        refine ⟨fun hl => ?_, fun ⟨hla, hlb⟩ => .iteTt _ _ _ _ _ _ _ _ hHTa hm₀
          ((ih1.1 n).mpr hla) (((ihb h2 hHTa hm₀).1 n).mpr hlb)⟩
        cases hl with
        | iteTt _ _ _ _ _ _ _ _ hHT hm hla hlb =>
          exact ⟨(ih1.1 n).mp hla, ((ihb h2 hHT hm).1 n).mp hlb⟩
        | _ => cases hdet ‹_›
      · simp only [TypedExpr.checkEntityAccessLevel, Bool.and_eq_true, and_assoc, and_self]
        refine ⟨fun he => ?_, fun ⟨hla, heb⟩ => .iteTt _ _ _ _ _ _ _ _ _ _ hHTa hm₀
          ((ih1.1 nmax).mpr hla) (((ihb h2 hHTa hm₀).2 n nmax path).mpr heb)⟩
        cases he with
        | iteTt _ _ _ _ _ _ _ _ _ _ hHT hm hla heb =>
          exact ⟨(ih1.1 nmax).mp hla, ((ihb h2 hHT hm).2 n nmax path).mp heb⟩
        | _ => cases hdet ‹_›
    · rw [hty] at hHTa hdet
      have ihe := levelIff_of_typeOf hwf e h3 hc
      refine ⟨fun n => ?_, fun n nmax path => ?_⟩
      · simp only [TypedExpr.checkLevel, Bool.and_eq_true, and_assoc, and_self]
        refine ⟨fun hl => ?_, fun ⟨hla, hle⟩ =>
          .iteFf _ _ _ _ _ _ _ hHTa ((ih1.1 n).mpr hla) ((ihe.1 n).mpr hle)⟩
        cases hl with
        | iteFf _ _ _ _ _ _ _ _ hla hle => exact ⟨(ih1.1 n).mp hla, (ihe.1 n).mp hle⟩
        | _ => cases hdet ‹_›
      · simp only [TypedExpr.checkEntityAccessLevel, Bool.and_eq_true, and_assoc, and_self]
        refine ⟨fun he => ?_, fun ⟨hla, hee⟩ =>
          .iteFf _ _ _ _ _ _ _ _ _ hHTa ((ih1.1 nmax).mpr hla) ((ihe.2 n nmax path).mpr hee)⟩
        cases he with
        | iteFf _ _ _ _ _ _ _ _ _ _ hla hee =>
          exact ⟨(ih1.1 nmax).mp hla, (ihe.2 n nmax path).mp hee⟩
        | _ => cases hdet ‹_›
    · rw [hty] at hHTa hdet
      have ihe := levelIff_of_typeOf hwf e h3 hc
      refine ⟨fun n => ?_, fun n nmax path => ?_⟩
      · simp only [TypedExpr.checkLevel, Bool.and_eq_true, and_assoc]
        refine ⟨fun hl => ?_, fun ⟨hla, hlb, hle⟩ => .iteAnyBool _ _ _ _ _ _ _ _ hHTa hm₀
          ((ih1.1 n).mpr hla) (((ihb h2 hHTa hm₀).1 n).mpr hlb) ((ihe.1 n).mpr hle)⟩
        cases hl with
        | iteAnyBool _ _ _ _ _ _ _ _ hHT hm hla hlb hle =>
          exact ⟨(ih1.1 n).mp hla, ((ihb h2 hHT hm).1 n).mp hlb, (ihe.1 n).mp hle⟩
        | _ => cases hdet ‹_›
      · simp only [TypedExpr.checkEntityAccessLevel, Bool.and_eq_true, and_assoc]
        refine ⟨fun he => ?_, fun ⟨hla, heb, hee⟩ => .iteAnyBool _ _ _ _ _ _ _ _ _ _ hHTa hm₀
          ((ih1.1 nmax).mpr hla) (((ihb h2 hHTa hm₀).2 n nmax path).mpr heb)
          ((ihe.2 n nmax path).mpr hee)⟩
        cases he with
        | iteAnyBool _ _ _ _ _ _ _ _ _ _ hHT hm hla heb hee =>
          exact ⟨(ih1.1 nmax).mp hla, ((ihb h2 hHT hm).2 n nmax path).mp heb,
            (ihe.2 n nmax path).mp hee⟩
        | _ => cases hdet ‹_›
  | .and a b, c, c₀, tx, c', h, hc => by
    simp only [typeOf] at h
    obtain ⟨⟨tx₁, c₁⟩, h1, h⟩ := do_eq_ok.mp h
    have ih1 := levelIff_of_typeOf hwf a h1 hc
    have hdet {d s ty ca} (hHT : HasType d s a c₀ env ty ca) := (hasType_det hwf hHT hc h1).1
    obtain ⟨ca, hHTa, -⟩ := hasType_of_typeOf hwf h1 hc
    rcases typeOfAnd_shape h with ⟨hty, rfl⟩ | ⟨b₁, hty, hne, tx₂, c₂, ty, h2, rfl⟩
    · rw [hty] at hHTa hdet
      refine ⟨fun n => ?_, fun n nmax path => ?_⟩
      · rw [← ih1.1 n]
        refine ⟨fun hl => ?_, .andFf _ _ _ _ _ _ hHTa⟩
        cases hl with
        | andFf _ _ _ _ _ _ _ hla => exact hla
        | and _ _ _ _ _ _ _ _ hHT hnf => nomatch hdet hHT, hnf
      · rw [← ih1.2 n nmax path]
        exact ⟨fun (.andFf _ _ _ _ _ _ _ _ _ hea) => hea, .andFf _ _ _ _ _ _ _ _ hHTa⟩
    · rw [hty] at hHTa hdet
      have hnf : NotFf b₁ := notFf_iff.mpr hne
      have hm₀ := capMerge_append c₀ ca
      have ihb {d s ty ca' cca'} (hHT : HasType d s a c₀ env ty ca') (hm : CapMerge c₀ ca' cca') :=
        levelIff_of_typeOf hwf b h2 (capMerge_capsEquiv hm hc (hasType_det hwf hHT hc h1).2)
      refine ⟨fun n => ?_, fun _ _ _ => iff_of_false
        (fun (.andFf _ _ _ _ _ _ _ _ hHT _) => nomatch hdet hHT, hnf)
        (by simp [TypedExpr.checkEntityAccessLevel])⟩
      simp only [TypedExpr.checkLevel, Bool.and_eq_true]
      refine ⟨fun hl => ?_, fun ⟨hla, hlb⟩ => .and _ _ _ _ _ _ _ _ hHTa hnf hm₀
        ((ih1.1 n).mpr hla) (((ihb hHTa hm₀).1 n).mpr hlb)⟩
      cases hl with
      | andFf _ _ _ _ _ _ hHT => nomatch hdet hHT, hnf
      | and _ _ _ _ _ _ _ _ hHT _ hm hla hlb =>
        exact ⟨(ih1.1 n).mp hla, ((ihb hHT hm).1 n).mp hlb⟩
  | .or a b, c, c₀, tx, c', h, hc => by
    simp only [typeOf] at h
    obtain ⟨⟨tx₁, c₁⟩, h1, h⟩ := do_eq_ok.mp h
    have ih1 := levelIff_of_typeOf hwf a h1 hc
    have hdet {d s ty ca} (hHT : HasType d s a c₀ env ty ca) := (hasType_det hwf hHT hc h1).1
    obtain ⟨ca, hHTa, -⟩ := hasType_of_typeOf hwf h1 hc
    rcases typeOfOr_shape h with ⟨hty, rfl⟩ | ⟨b₁, hty, hne, tx₂, c₂, ty, h2, rfl⟩
    · rw [hty] at hHTa hdet
      refine ⟨fun n => ?_, fun n nmax path => ?_⟩
      · rw [← ih1.1 n]
        refine ⟨fun hl => ?_, .orTt _ _ _ _ _ _ hHTa⟩
        cases hl with
        | orTt _ _ _ _ _ _ _ hla => exact hla
        | or _ _ _ _ _ _ _ hHT hnt => nomatch hdet hHT, hnt
      · rw [← ih1.2 n nmax path]
        exact ⟨fun (.orTt _ _ _ _ _ _ _ _ _ hea) => hea, .orTt _ _ _ _ _ _ _ _ hHTa⟩
    · rw [hty] at hHTa hdet
      have hnt : NotTt b₁ := notTt_iff.mpr hne
      have ihb := levelIff_of_typeOf hwf b h2 hc
      refine ⟨fun n => ?_, fun _ _ _ => iff_of_false
        (fun (.orTt _ _ _ _ _ _ _ _ hHT _) => nomatch hdet hHT, hnt)
        (by simp [TypedExpr.checkEntityAccessLevel])⟩
      simp only [TypedExpr.checkLevel, Bool.and_eq_true]
      refine ⟨fun hl => ?_, fun ⟨hla, hlb⟩ =>
        .or _ _ _ _ _ _ _ hHTa hnt ((ih1.1 n).mpr hla) ((ihb.1 n).mpr hlb)⟩
      cases hl with
      | orTt _ _ _ _ _ _ hHT => nomatch hdet hHT, hnt
      | or _ _ _ _ _ _ _ _ _ hla hlb => exact ⟨(ih1.1 n).mp hla, (ihb.1 n).mp hlb⟩
  | .unaryApp op a, c, c₀, tx, c', h, hc => by
    simp only [typeOf] at h
    obtain ⟨⟨tx₁, c₁⟩, h1, h⟩ := do_eq_ok.mp h
    obtain ⟨ty, rfl⟩ := typeOfUnaryApp_shape h
    have ih1 := levelIff_of_typeOf hwf a h1 hc
    refine ⟨fun n => ?_, fun _ _ _ =>
      iff_of_false nofun (by simp [TypedExpr.checkEntityAccessLevel])⟩
    rw [TypedExpr.checkLevel, ← ih1.1 n]
    exact ⟨fun (.unaryApp _ _ _ _ _ hla) => hla, .unaryApp _ _ _ _ _⟩
  | .binaryApp op a b, c, c₀, tx, c', h, hc => by
    simp only [typeOf] at h
    obtain ⟨⟨tx₁, c₁⟩, h1, h⟩ := do_eq_ok.mp h
    obtain ⟨⟨tx₂, c₂⟩, h2, h⟩ := do_eq_ok.mp h
    obtain ⟨ty, rfl⟩ := typeOfBinaryApp_shape h
    have ih1 := levelIff_of_typeOf hwf a h1 hc
    have ih2 := levelIff_of_typeOf hwf b h2 hc
    refine ⟨fun n => ?_, fun n nmax path => ?_⟩
    · have hderef (hop : DerefOp op) : LevelOk (.binaryApp op a b) c₀ env n ↔
          (decide (n > 0) && tx₁.checkEntityAccessLevel env (n - 1) n [] &&
            tx₂.checkLevel env n) = true := by
        cases n with
        | zero =>
          exact iff_of_false (fun (.binaryApp _ _ _ _ _ _ hop' _ _) => nomatch hop, hop') (by simp)
        | succ m =>
          simp only [Nat.zero_lt_succ, decide_true, Bool.true_and, Bool.and_eq_true,
            Nat.add_one_sub_one]
          rw [← ih1.2 m (m + 1) [], ← ih2.1 (m + 1)]
          refine ⟨fun hl => ?_, fun ⟨hea, hlb⟩ => .binaryAppDeref _ _ _ _ _ _ hop hea hlb⟩
          cases hl with
          | binaryAppDeref _ _ _ _ _ _ _ hea hlb => exact ⟨hea, hlb⟩
          | binaryApp _ _ _ _ _ _ hop' => nomatch hop, hop'
      have hplain (hop : NotDerefOp op) : LevelOk (.binaryApp op a b) c₀ env n ↔
          (tx₁.checkLevel env n && tx₂.checkLevel env n) = true := by
        rw [Bool.and_eq_true, ← ih1.1 n, ← ih2.1 n]
        refine ⟨fun hl => ?_, fun ⟨hla, hlb⟩ => .binaryApp _ _ _ _ _ _ hop hla hlb⟩
        cases hl with
        | binaryAppDeref _ _ _ _ _ _ hop' => nomatch hop, hop'
        | binaryApp _ _ _ _ _ _ _ hla hlb => exact ⟨hla, hlb⟩
      cases op <;> simp only [TypedExpr.checkLevel]
      case mem | getTag | hasTag => exact hderef (by constructor)
      all_goals exact hplain (by constructor)
    · cases op
      case getTag =>
        cases n with
        | zero => exact iff_of_false nofun (by simp [TypedExpr.checkEntityAccessLevel])
        | succ m =>
          simp only [TypedExpr.checkEntityAccessLevel, Nat.zero_lt_succ, decide_true,
            Bool.true_and, Bool.and_eq_true, Nat.add_one_sub_one]
          rw [← ih1.2 m nmax [], ← ih2.1 nmax]
          exact ⟨fun (.getTag _ _ _ _ _ _ _ hea hlb) => ⟨hea, hlb⟩,
            fun ⟨hea, hlb⟩ => .getTag _ _ _ _ _ _ _ hea hlb⟩
      all_goals exact iff_of_false nofun (by simp [TypedExpr.checkEntityAccessLevel])
  | .getAttr a k, c, c₀, tx, c', h, hc => by
    simp only [typeOf] at h
    obtain ⟨⟨tx₁, c₁⟩, h1, h⟩ := do_eq_ok.mp h
    obtain ⟨ty, rfl, hrecv⟩ := typeOfGetAttr_shape h
    have ih1 := levelIff_of_typeOf hwf a h1 hc
    have hdet {d s ty ca} (hHT : HasType d s a c₀ env ty ca) := (hasType_det hwf hHT hc h1).1
    obtain ⟨ca, hHTa, -⟩ := hasType_of_typeOf hwf h1 hc
    rcases hrecv with ⟨ety, hety⟩ | ⟨rty, hrty⟩
    · rw [hety] at hHTa hdet
      refine ⟨fun n => ?_, fun n nmax path => ?_⟩
      · simp only [TypedExpr.checkLevel, hety]
        cases n with
        | zero =>
          exact iff_of_false (fun (.getAttrRecord _ _ _ _ _ _ _ hHT _) => nomatch hdet hHT)
            (by simp)
        | succ m =>
          simp only [Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.add_one_sub_one,
            ← ih1.2 m (m + 1) []]
          refine ⟨fun hl => ?_, .getAttrEntity _ _ _ _ _ _ _ hHTa⟩
          cases hl with
          | getAttrEntity _ _ _ _ _ _ _ _ hea => exact hea
          | getAttrRecord _ _ _ _ _ _ _ hHT => nomatch hdet hHT
      · simp only [TypedExpr.checkEntityAccessLevel, hety]
        cases n with
        | zero =>
          exact iff_of_false (fun (.getAttrRecord _ _ _ _ _ _ _ _ _ hHT _) => nomatch hdet hHT)
            (by simp)
        | succ m =>
          simp only [Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.add_one_sub_one,
            ← ih1.2 m nmax []]
          refine ⟨fun he => ?_, .getAttrEntity _ _ _ _ _ _ _ _ _ hHTa⟩
          cases he with
          | getAttrEntity _ _ _ _ _ _ _ _ _ _ hea => exact hea
          | getAttrRecord _ _ _ _ _ _ _ _ _ hHT => nomatch hdet hHT
    · rw [hrty] at hHTa hdet
      refine ⟨fun n => ?_, fun n nmax path => ?_⟩
      · simp only [TypedExpr.checkLevel, hrty, ← ih1.1 n]
        refine ⟨fun hl => ?_, .getAttrRecord _ _ _ _ _ _ _ hHTa⟩
        cases hl with
        | getAttrEntity _ _ _ _ _ _ _ hHT => nomatch hdet hHT
        | getAttrRecord _ _ _ _ _ _ _ _ hla => exact hla
      · simp only [TypedExpr.checkEntityAccessLevel, hrty, ← ih1.2 n nmax (k :: path)]
        refine ⟨fun he => ?_, .getAttrRecord _ _ _ _ _ _ _ _ _ hHTa⟩
        cases he with
        | getAttrEntity _ _ _ _ _ _ _ _ _ hHT => nomatch hdet hHT
        | getAttrRecord _ _ _ _ _ _ _ _ _ _ hea => exact hea
  | .hasAttr a k, c, c₀, tx, c', h, hc => by
    simp only [typeOf] at h
    obtain ⟨⟨tx₁, c₁⟩, h1, h⟩ := do_eq_ok.mp h
    obtain ⟨ty, rfl, hrecv⟩ := typeOfHasAttr_shape h
    have ih1 := levelIff_of_typeOf hwf a h1 hc
    have hdet {d s ty ca} (hHT : HasType d s a c₀ env ty ca) := (hasType_det hwf hHT hc h1).1
    obtain ⟨ca, hHTa, -⟩ := hasType_of_typeOf hwf h1 hc
    refine ⟨fun n => ?_, fun _ _ _ =>
      iff_of_false nofun (by simp [TypedExpr.checkEntityAccessLevel])⟩
    rcases hrecv with ⟨ety, hety⟩ | ⟨rty, hrty⟩
    · rw [hety] at hHTa hdet
      simp only [TypedExpr.checkLevel, hety]
      cases n with
      | zero =>
        exact iff_of_false (fun (.hasAttrRecord _ _ _ _ _ _ _ hHT _) => nomatch hdet hHT) (by simp)
      | succ m =>
        simp only [Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.add_one_sub_one,
          ← ih1.2 m (m + 1) []]
        refine ⟨fun hl => ?_, .hasAttrEntity _ _ _ _ _ _ _ hHTa⟩
        cases hl with
        | hasAttrEntity _ _ _ _ _ _ _ _ hea => exact hea
        | hasAttrRecord _ _ _ _ _ _ _ hHT => nomatch hdet hHT
    · rw [hrty] at hHTa hdet
      simp only [TypedExpr.checkLevel, hrty, ← ih1.1 n]
      refine ⟨fun hl => ?_, .hasAttrRecord _ _ _ _ _ _ _ hHTa⟩
      cases hl with
      | hasAttrEntity _ _ _ _ _ _ _ hHT => nomatch hdet hHT
      | hasAttrRecord _ _ _ _ _ _ _ _ hla => exact hla
  | .extHasAttr a k ks, c, c₀, tx, c', h, hc => by
    simp only [typeOf] at h
    obtain ⟨⟨tx₁, c₁⟩, h1, h⟩ := do_eq_ok.mp h
    obtain ⟨⟨bty, c₂⟩, h2, h⟩ := do_eq_ok.mp h
    cases h
    have ih1 := levelIff_of_typeOf hwf a h1 hc
    have hdet {d s ty ca} (hHT : HasType d s a c₀ env ty ca) := (hasType_det hwf hHT hc h1).1
    obtain ⟨ca, hHTa, -⟩ := hasType_of_typeOf hwf h1 hc
    refine ⟨fun n => ?_, fun _ _ _ =>
      iff_of_false nofun (by simp [TypedExpr.checkEntityAccessLevel])⟩
    rcases typeOfExtHasAttr_receiver h2 with ⟨ety, hety⟩ | ⟨rty, hrty⟩
    · rw [hety] at hHTa hdet
      simp only [TypedExpr.checkLevel, hety, Bool.and_eq_true, decide_eq_true_eq]
      rw [← ih1.2]
      refine ⟨fun hl => ?_, fun ⟨hlt, hea⟩ => .extHasAttrEntity _ _ _ _ _ _ _ _ hHTa hlt hea⟩
      cases hl with
      | extHasAttrEntity _ _ _ _ _ _ _ _ hHT hlt hea =>
        cases hdet hHT
        exact ⟨hlt, hea⟩
      | _ => cases hdet ‹_›
    · rw [hrty] at hHTa hdet
      simp only [TypedExpr.checkLevel, hrty, Bool.and_eq_true, decide_eq_true_eq, and_assoc,
        ← ih1.1 n]
      cases hp : extHasAttrFirstEntityPath? env (.record rty) (k :: ks) with
      | none =>
        simp only [true_and]
        refine ⟨fun hl => ?_, fun ⟨hle, hla⟩ =>
          .extHasAttrRecordNoPath _ _ _ _ _ _ _ _ hHTa hp hle hla⟩
        cases hl with
        | extHasAttrEntity _ _ _ _ _ _ _ _ hHT => nomatch hdet hHT
        | extHasAttrRecordPath _ _ _ _ _ _ _ _ _ hHT hp' =>
          cases hdet hHT
          nomatch hp.symm.trans hp'
        | extHasAttrRecordNoPath _ _ _ _ _ _ _ _ hHT _ hle hla =>
          cases hdet hHT
          exact ⟨hle, hla⟩
      | some path =>
        simp only [← ih1.2]
        refine ⟨fun hl => ?_, fun ⟨hea, hle, hla⟩ =>
          .extHasAttrRecordPath _ _ _ _ _ _ _ _ _ hHTa hp hea hle hla⟩
        cases hl with
        | extHasAttrEntity _ _ _ _ _ _ _ _ hHT => nomatch hdet hHT
        | extHasAttrRecordPath _ _ _ _ _ _ _ _ _ hHT hp' hea hle hla =>
          cases hdet hHT
          cases hp.symm.trans hp'
          exact ⟨hea, hle, hla⟩
        | extHasAttrRecordNoPath _ _ _ _ _ _ _ _ hHT hp' =>
          cases hdet hHT
          nomatch hp.symm.trans hp'
  | .set xs, c, c₀, tx, c', h, hc => by
    simp only [typeOf, List.mapM₁_eq_mapM (fun x => justType (typeOf x c env))] at h
    obtain ⟨tys, hm, h⟩ := do_eq_ok.mp h
    obtain ⟨ty, rfl⟩ := typeOfSet_shape h
    have hf : List.Forall₂ (fun x tx => LevelIff x c₀ env tx) xs tys :=
      mapM_justType_forall₂ hm fun x hx _ _ htx =>
        have : sizeOf x < 1 + sizeOf xs := by have := List.sizeOf_lt_of_mem hx; omega
        levelIff_of_typeOf hwf x htx hc
    refine ⟨fun n => ?_, fun _ _ _ =>
      iff_of_false nofun (by simp [TypedExpr.checkEntityAccessLevel])⟩
    rw [TypedExpr.checkLevel, attach_all_val tys (TypedExpr.checkLevel · env n), List.all_eq_true,
      ← levelOkList_iff hf]
    exact ⟨fun (.set _ _ _ _ hl) => hl, .set _ _ _ _⟩
  | .call f xs, c, c₀, tx, c', h, hc => by
    simp only [typeOf, List.mapM₁_eq_mapM (fun x => justType (typeOf x c env))] at h
    obtain ⟨tys, hm, h⟩ := do_eq_ok.mp h
    obtain ⟨ty, rfl⟩ := typeOfCall_shape h
    have hf : List.Forall₂ (fun x tx => LevelIff x c₀ env tx) xs tys :=
      mapM_justType_forall₂ hm fun x hx _ _ htx =>
        have : sizeOf x < 1 + sizeOf f + sizeOf xs := by
          have := List.sizeOf_lt_of_mem hx; omega
        levelIff_of_typeOf hwf x htx hc
    refine ⟨fun n => ?_, fun _ _ _ =>
      iff_of_false nofun (by simp [TypedExpr.checkEntityAccessLevel])⟩
    rw [TypedExpr.checkLevel, attach_all_val tys (TypedExpr.checkLevel · env n), List.all_eq_true,
      ← levelOkList_iff hf]
    exact ⟨fun (.call _ _ _ _ _ hl) => hl, .call _ _ _ _ _⟩
  | .record axs, c, c₀, tx, c', h, hc => by
    simp only [typeOf,
      List.mapM₂_eq_mapM (fun p : Attr × Expr => (typeOf p.2 c env).map (fun r => (p.1, r.1)))] at h
    obtain ⟨atys, hm, h⟩ := do_eq_ok.mp h
    cases h
    have hf : List.Forall₂ (fun ax atx => atx.1 = ax.1 ∧ LevelIff ax.2 c₀ env atx.2) axs atys :=
      mapM_record_forall₂ (P := fun x tx => LevelIff x c₀ env tx) hm fun ax hax _ _ htx =>
        have := List.sizeOf_snd_lt_sizeOf_list hax
        levelIff_of_typeOf hwf ax.2 htx hc
    have hall : ∀ n, LevelOkRecord axs c₀ env n ↔
        (atys.attach₂.all fun e => e.val.snd.checkLevel env n) = true := by
      intro n
      rw [attach₂_all_val atys (fun p => p.2.checkLevel env n), List.all_eq_true]
      exact levelOkRecord_iff hf
    refine ⟨fun n => ?_, fun n nmax path => ?_⟩
    · rw [TypedExpr.checkLevel, ← hall n]
      exact ⟨fun (.record _ _ _ _ hl) => hl, .record _ _ _ _⟩
    · cases path with
      | nil => exact iff_of_false nofun (by simp [TypedExpr.checkEntityAccessLevel])
      | cons k path =>
        simp only [TypedExpr.checkEntityAccessLevel]
        have hfind {x} (hff : RecordFieldFind k x axs) :=
          recordFieldFind_find? (S := fun x tx => LevelIff x c₀ env tx) hf hff
        split
        next tx' hsome =>
          rw [make_find?_eq_mk_find?] at hsome
          rw [Bool.and_eq_true, ← hall nmax]
          refine ⟨fun (.record _ _ _ _ _ _ _ _ hff hex hl) => ?_, fun ⟨hex, hl⟩ => ?_⟩
          · obtain ⟨_, hsome', hS⟩ := hfind hff
            cases hsome.symm.trans hsome'
            exact ⟨(hS.2 n nmax path).mp hex, hl⟩
          · obtain ⟨x, hff, hS⟩ :=
              find?_recordFieldFind (S := fun x tx => LevelIff x c₀ env tx) hf hsome
            exact .record _ _ _ _ _ _ _ _ hff ((hS.2 n nmax path).mpr hex) hl
        next hnone =>
          rw [make_find?_eq_mk_find?] at hnone
          refine iff_of_false (fun (.record _ _ _ _ _ _ _ _ hff _ _) => ?_) (by simp)
          obtain ⟨_, hsome, _⟩ := hfind hff
          nomatch hnone.symm.trans hsome
termination_by x => sizeOf x

/-! ## Validation at a level -/

theorem typecheckPolicyWithLevel_eq {p : Policy} {n : Nat} {env : TypeEnv} {tx : TypedExpr} :
    typecheckPolicyWithLevel p n env = .ok tx ↔
      typecheckPolicy p env = .ok tx ∧ tx.checkLevel env n = true := by
  simp only [typecheckPolicyWithLevel, bind, Except.bind]
  cases typecheckPolicy p env with
  | error e => simp
  | ok tx' =>
    simp only [Except.ok.injEq]
    cases hcl : tx'.checkLevel env n
    · simp only [Bool.false_eq_true, ite_false, reduceCtorEq, false_iff, not_and]
      rintro rfl; simp [hcl]
    · simp only [ite_true, Except.ok.injEq]
      constructor
      · rintro rfl; exact ⟨rfl, hcl⟩
      · rintro ⟨rfl, _⟩; rfl

/-- `typecheckPolicyWithLevel` gives type `.bool b` exactly when `HasType` derives it for the
    policy expression with `action` replaced by the environment's action, and `LevelOk` holds
    for that expression at the level. -/
theorem typecheckPolicyWithLevel_ok_iff {p : Policy} {n : Nat} {env : TypeEnv}
    (hwf : EnvAssumptions env)
    {b : BoolType} :
    (∃ tx, typecheckPolicyWithLevel p n env = .ok tx ∧ tx.typeOf = .bool b) ↔
      ∃ cout, HasType .unchecked .any (substituteAction env.reqty.action p.toExpr) [] env (.bool b)
        cout ∧
        LevelOk (substituteAction env.reqty.action p.toExpr) [] env n := by
  have hlevel : ∀ tx, typecheckPolicy p env = .ok tx →
      (LevelOk (substituteAction env.reqty.action p.toExpr) [] env n ↔
        tx.checkLevel env n = true) := by
    intro tx htc
    simp only [typecheckPolicy, List.empty_eq] at htc
    split at htc
    next tx' c' hto =>
      split at htc
      · simp only [Except.ok.injEq] at htc; subst htc
        exact (levelIff_of_typeOf hwf _ hto (CapsEquiv.refl [])).1 n
      · simp at htc
    next => simp at htc
  constructor
  · rintro ⟨tx, h, hty⟩
    obtain ⟨htc, hcl⟩ := typecheckPolicyWithLevel_eq.mp h
    obtain ⟨cout, hHT⟩ := (typecheckPolicy_ok_iff hwf).mp ⟨tx, htc, hty⟩
    exact ⟨cout, hHT, (hlevel tx htc).mpr hcl⟩
  · rintro ⟨cout, hHT, hl⟩
    obtain ⟨tx, htc, hty⟩ := (typecheckPolicy_ok_iff hwf).mpr ⟨cout, hHT⟩
    exact ⟨tx, typecheckPolicyWithLevel_eq.mpr ⟨htc, (hlevel tx htc).mp hl⟩, hty⟩

/-- Every environment's level-checked typed policy has a Boolean type. -/
theorem mapM_typecheckPolicyWithLevel_bool {p : Policy} {n : Nat} {envs : List TypeEnv}
    {txs : List TypedExpr} (h : envs.mapM (typecheckPolicyWithLevel p n) = .ok txs) :
    ∃ bs : List BoolType, txs.map TypedExpr.typeOf = bs.map .bool := by
  induction envs generalizing txs with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨[], rfl⟩
  | cons env envs ih =>
    simp only [List.mapM_cons] at h
    obtain ⟨tx, htc, h⟩ := do_eq_ok.mp h
    obtain ⟨txs', hrest, h⟩ := do_eq_ok.mp h
    cases h
    obtain ⟨bs, hbs⟩ := ih hrest
    have htc' := (typecheckPolicyWithLevel_eq.mp htc).1
    simp only [typecheckPolicy] at htc'
    split at htc'
    · split at htc'
      next hsub =>
        simp only [Except.ok.injEq] at htc'; subst htc'
        obtain ⟨b, hb⟩ := subty_bool_anyBool.mp hsub
        exact ⟨b :: bs, by simp [hb, hbs]⟩
      next => simp at htc'
    · simp at htc'

/-- `TypedAtLevelInEnvs` is `typecheckPolicyWithLevel` succeeding in every environment. -/
theorem typedAtLevelInEnvs_iff {p : Policy} {n : Nat} :
    ∀ {envs : List TypeEnv}, (∀ env ∈ envs, EnvAssumptions env) →
      ∀ {bs : List BoolType},
        TypedAtLevelInEnvs envs n p.toExpr bs ↔
          ∃ txs, envs.mapM (typecheckPolicyWithLevel p n) = .ok txs ∧
            txs.map TypedExpr.typeOf = bs.map .bool
  | [], _, bs => by
    constructor
    · intro h; cases h; exact ⟨[], rfl, rfl⟩
    · rintro ⟨txs, h, hbs⟩
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h
      cases bs with
      | nil => exact .nil _ _
      | cons _ _ => simp at hbs
  | env :: envs, hwf, bs => by
    obtain ⟨ets, acts, ⟨pr, act, r, ctx⟩⟩ := env
    have hwf₀ := hwf _ (List.mem_cons_self ..)
    have hwf' : ∀ e ∈ envs, EnvAssumptions e := fun e he => hwf e (List.mem_cons_of_mem _ he)
    constructor
    · intro h
      cases h with
      | cons _ _ _ _ _ _ _ _ x' b cout _ bs' hs hht hl hrest =>
        rw [hs.eq_substituteAction] at hht hl
        obtain ⟨tx, htc, hty⟩ :=
          (typecheckPolicyWithLevel_ok_iff (n := n) (b := b) hwf₀).mpr ⟨cout, hht, hl⟩
        obtain ⟨txs, hm, hbs⟩ := (typedAtLevelInEnvs_iff (bs := bs') hwf').mp hrest
        exact ⟨tx :: txs, by simp [List.mapM_cons, htc, hm, bind, Except.bind, pure, Except.pure],
          by simp [hty, hbs]⟩
    · rintro ⟨txs, hm, hbs⟩
      simp only [List.mapM_cons] at hm
      obtain ⟨tx, htc, hm⟩ := do_eq_ok.mp hm
      obtain ⟨txs', hrest, hm⟩ := do_eq_ok.mp hm
      cases hm
      cases bs with
      | nil => simp at hbs
      | cons b bs' =>
        simp only [List.map_cons, List.cons.injEq] at hbs
        obtain ⟨hty, hbs'⟩ := hbs
        obtain ⟨cout, hht, hl⟩ :=
          (typecheckPolicyWithLevel_ok_iff (n := n) (b := b) hwf₀).mp ⟨tx, htc, hty⟩
        exact .cons _ _ _ _ _ _ _ _ _ _ _ _ _ (substAction_substituteAction act p.toExpr) hht hl
          ((typedAtLevelInEnvs_iff (bs := bs') hwf').mpr ⟨txs', hrest, hbs'⟩)

theorem typedAtLevelInEnvs_ne_nil {envs : List TypeEnv} {n : Nat} {x : Expr} {bs : List BoolType}
    (h : TypedAtLevelInEnvs envs n x bs) (hs : SomeNotFf bs) : ∃ env, env ∈ envs := by
  cases h with
  | nil => cases hs
  | cons ets acts pr act r ctx => exact ⟨_, List.mem_cons_self ..⟩

theorem typecheckPolicyWithEnvironments_level_ok_iff {p : Policy} {schema : Schema} {n : Nat} :
    typecheckPolicyWithEnvironments (typecheckPolicyWithLevel · n) p schema = .ok () ↔
      checkEntities schema p.toExpr = .ok () ∧
        ∃ txs, schema.environments.mapM (typecheckPolicyWithLevel p n) = .ok txs ∧
          allFalse txs = false := by
  simp only [typecheckPolicyWithEnvironments]
  cases hce : checkEntities schema p.toExpr with
  | error e => simp [Except.mapError, bind, Except.bind]
  | ok u =>
    cases u
    cases hm : schema.environments.mapM (typecheckPolicyWithLevel p n) with
    | error e => simp [Except.mapError, bind, Except.bind]
    | ok txs => cases haf : allFalse txs <;> simp [haf, Except.mapError, bind, Except.bind]

/-- **Level-based policy validation.** On a schema whose environments satisfy
    `EnvAssumptions`, `validateWithLevel` accepts a policy at level `n` exactly when
    `ValidPolicyAtLevel` holds for it. -/
theorem validateWithLevel_singleton_iff {schema : Schema} {p : Policy} {n : Nat}
    (hwf : ∀ env ∈ schema.environments, EnvAssumptions env) :
    validateWithLevel [p] schema n = .ok () ↔
      ValidPolicyAtLevel schema.ets schema.acts schema.environments n p := by
  rw [validateWithLevel, forM_singleton, typecheckPolicyWithEnvironments_level_ok_iff]
  constructor
  · rintro ⟨hce, txs, hm, hnf⟩
    have hent : ∀ env ∈ schema.environments, EntitiesDeclared schema.ets schema.acts p.toExpr := by
      intro env henv
      exact entitiesDeclared_of_checkEntities (keys_nodup_of_mem_environments hwf henv).1 _ hce
    obtain ⟨bs, hbs⟩ := mapM_typecheckPolicyWithLevel_bool hm
    have hsome := (allFalse_eq_false_iff hbs).mp hnf
    have htyped := (typedAtLevelInEnvs_iff hwf).mpr ⟨txs, hm, hbs⟩
    obtain ⟨env, henv⟩ := typedAtLevelInEnvs_ne_nil htyped hsome
    exact .mk _ _ _ _ _ _ bs (policyExpr_toExpr p) (hent env henv) htyped hsome
  · intro h
    cases h with
    | mk x bs hpe hent htyped hsome =>
      rw [hpe.eq_toExpr] at hent htyped
      obtain ⟨env, henv⟩ := typedAtLevelInEnvs_ne_nil htyped hsome
      have ⟨hndE, hndA⟩ := keys_nodup_of_mem_environments hwf henv
      obtain ⟨txs, hm, hbs⟩ := (typedAtLevelInEnvs_iff hwf).mp htyped
      exact ⟨hent.checkEntities_ok hndE hndA, txs, hm, (allFalse_eq_false_iff hbs).mpr hsome⟩

/-- **Level-based validation.** On a schema whose environments satisfy `EnvAssumptions`,
    `validateWithLevel` accepts a set of policies at level `n` exactly when
    `ValidPolicyAtLevel` holds for each of them. -/
theorem validateWithLevel_iff {schema : Schema} {ps : Policies} {n : Nat}
    (hwf : ∀ env ∈ schema.environments, EnvAssumptions env) :
    validateWithLevel ps schema n = .ok () ↔
      ∀ p ∈ ps, ValidPolicyAtLevel schema.ets schema.acts schema.environments n p := by
  have hone : ∀ p ∈ ps,
      (typecheckPolicyWithEnvironments (typecheckPolicyWithLevel · n) p schema = .ok () ↔
        ValidPolicyAtLevel schema.ets schema.acts schema.environments n p) := by
    intro p hp
    have := validateWithLevel_singleton_iff (p := p) (n := n) hwf
    rwa [validateWithLevel, forM_singleton] at this
  constructor
  · intro h p hp
    exact (hone p hp).mp (List.forM_ok_implies_all_ok _ _ h p hp)
  · intro h
    exact List.all_ok_implies_forM_ok _ _ (fun p hp => (hone p hp).mpr (h p hp))

/-- `validateWithLevel_iff` on a schema that passes Cedar's schema well-formedness check. -/
theorem validateWithLevel_iff_of_validateWellFormed {schema : Schema} {ps : Policies} {n : Nat}
    (hwf : schema.validateWellFormed = .ok ()) :
    validateWithLevel ps schema n = .ok () ↔
      ∀ p ∈ ps, ValidPolicyAtLevel schema.ets schema.acts schema.environments n p :=
  validateWithLevel_iff (envAssumptions_of_validateWellFormed hwf)

end Cedar.Validation.Relational
