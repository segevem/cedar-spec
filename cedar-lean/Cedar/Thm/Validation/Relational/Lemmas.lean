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

public import Cedar.Validation.Relational.Assumptions
import Batteries.Data.List.Lemmas
import all Cedar.Validation.Typechecker
import all Cedar.Validation.Validator

/-! # Helper lemmas shared by the relational validator proofs -/

@[expose] public section

namespace Cedar.Validation.Relational

open Cedar.Spec
open Cedar.Data
open Cedar.Validation

/-! ## `Except` -/

/-- Injectivity of the typechecker's `ok`. -/
theorem ok_inj {α} {a b : α} {c c' : Capabilities} (h : ok a c = .ok (b, c')) :
    a = b ∧ c = c' := by
  simpa only [ok, Except.ok.injEq, Prod.mk.injEq] using h

/-- A sequence of two unit computations succeeds exactly when both do. -/
theorem bind_unit_ok_iff {ε : Type} {x y : Except ε Unit} :
    (x >>= fun _ => y) = .ok () ↔ x = .ok () ∧ y = .ok () := by
  cases x <;> simp [bind, Except.bind]

/-- A guarded computation that fails when its guard is false succeeds exactly when the guard
    holds and the computation succeeds. -/
theorem ite_error_eq_ok_iff {ε α : Type} {c : Bool} {x : Except ε α} {e : ε} {v : α} :
    (if c = true then x else .error e) = .ok v ↔ c = true ∧ x = .ok v := by
  cases c <;> simp

/-- `Except.map f r` succeeds exactly when `r` does, with `f` applied to its value. -/
theorem except_map_eq_ok {ε α β} {f : α → β} {r : Except ε α} {b : β} :
    r.map f = .ok b ↔ ∃ a, r = .ok a ∧ f a = b := by
  cases r <;> simp [Except.map]

/-! ## List relations -/

/-- A list relation given by a `nil` rule and a `cons` rule that checks the head and recurses on
    the tail holds exactly when its head check holds for every element. -/
theorem list_rel_iff_forall {α} {R : List α → Prop} {P : α → Prop} (hnil : R [])
    (hcons : ∀ x l, R (x :: l) ↔ P x ∧ R l) : ∀ {l}, R l ↔ ∀ x ∈ l, P x
  | [] => iff_of_true hnil fun _ h => absurd h List.not_mem_nil
  | x :: _ => (hcons x _).trans (by rw [List.forall_mem_cons, list_rel_iff_forall hnil hcons])

/-! ## Schemas -/

/-- Every environment of `schema` shares its entity and action schemas. -/
theorem mem_environments {schema : Schema} {env : TypeEnv} (h : env ∈ schema.environments) :
    env.ets = schema.ets ∧ env.acts = schema.acts := by
  simp only [Schema.environments, List.mem_map] at h
  obtain ⟨_, _, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- The schemas of an environment of `schema` have distinct keys. -/
theorem keys_nodup_of_mem_environments {schema : Schema} {env : TypeEnv}
    (hwf : ∀ env ∈ schema.environments, EnvAssumptions env) (h : env ∈ schema.environments) :
    (schema.ets.toList.map Prod.fst).Nodup ∧ (schema.acts.toList.map Prod.fst).Nodup :=
  have ⟨hets, hacts⟩ := mem_environments h
  ⟨hets ▸ (hwf env h).ets_keys_nodup, hacts ▸ (hwf env h).acts_keys_nodup⟩

/-! ## Capability set-equality -/

/-- Two capability lists are equivalent when they have the same elements. -/
def CapsEquiv (c₁ c₂ : Capabilities) : Prop := ∀ k, k ∈ c₁ ↔ k ∈ c₂

/-- Every capability list is equivalent to itself. -/
theorem CapsEquiv.refl (c : Capabilities) : CapsEquiv c c := fun _ => Iff.rfl

/-- Capability equivalence is symmetric. -/
theorem CapsEquiv.symm {c₁ c₂ : Capabilities} (h : CapsEquiv c₁ c₂) : CapsEquiv c₂ c₁ :=
  fun k => (h k).symm

/-- Capability equivalence is transitive. -/
theorem CapsEquiv.trans {c₁ c₂ c₃ : Capabilities}
    (h₁ : CapsEquiv c₁ c₂) (h₂ : CapsEquiv c₂ c₃) : CapsEquiv c₁ c₃ :=
  fun k => (h₁ k).trans (h₂ k)

/-- `∪` respects capability set-equality. -/
theorem CapsEquiv.union {a a' b b' : Capabilities}
    (ha : CapsEquiv a a') (hb : CapsEquiv b b') : CapsEquiv (a ∪ b) (a' ∪ b') := by
  intro k; simp only [List.mem_union_iff, ha k, hb k]

/-- `∩` respects capability set-equality. -/
theorem CapsEquiv.inter {a a' b b' : Capabilities}
    (ha : CapsEquiv a a') (hb : CapsEquiv b b') : CapsEquiv (a ∩ b) (a' ∩ b') := by
  intro k; simp only [List.mem_inter_iff, ha k, hb k]

/-! ## Erasing the typing that capability keys carry -/

/-- The capabilities of `c` without the typing that its keys carry. -/
def eraseCaps (c : TCaps) : Capabilities := c.map fun (x, k) => (x, k.erase)

/-- `eraseCaps` of the empty capabilities. -/
@[simp] theorem eraseCaps_nil : eraseCaps [] = [] := rfl

/-- `eraseCaps` of a cons. -/
@[simp] theorem eraseCaps_cons (x : Expr) (k : TKey) (c : TCaps) :
    eraseCaps ((x, k) :: c) = (x, k.erase) :: eraseCaps c := rfl

/-- `eraseCaps` of a concatenation. -/
theorem eraseCaps_append (c₁ c₂ : TCaps) :
    eraseCaps (c₁ ++ c₂) = eraseCaps c₁ ++ eraseCaps c₂ := List.map_append

/-- `EraseCaps c S` says exactly that `S` is `eraseCaps c`. -/
theorem EraseCaps.eq {c : TCaps} {S : Capabilities} (h : EraseCaps c S) : eraseCaps c = S := by
  induction h with
  | nil => rfl
  | attr _ _ _ _ _ ih | tag _ _ _ _ _ _ _ ih | attrT _ _ _ _ _ _ _ ih =>
    simp only [eraseCaps_cons, ih, TKey.erase]

/-- Every `c` has an erasure. -/
theorem EraseCaps.of_eraseCaps (c : TCaps) : EraseCaps c (eraseCaps c) := by
  induction c with
  | nil => exact .nil
  | cons p c ih =>
    obtain ⟨x, k⟩ := p
    cases k with
    | attr a => exact .attr _ _ _ _ ih
    | tag e ety S => exact .tag _ _ _ _ _ _ ih
    | attrT a aty S => exact .attrT _ _ _ _ _ _ ih

/-- A tag capability is in `c` exactly when its erasure is in `eraseCaps c`. -/
theorem capTagMem_iff {x e : Expr} {c : TCaps} : CapTagMem x e c ↔ (x, Key.tag e) ∈ eraseCaps c := by
  induction c with
  | nil => exact ⟨nofun, nofun⟩
  | cons p c ih =>
    obtain ⟨x', k⟩ := p
    constructor
    · intro h
      cases h with
      | here => simp [TKey.erase]
      | there _ _ _ h => exact List.mem_cons_of_mem _ (ih.mp h)
    · intro h
      rcases List.mem_cons.mp h with h | h
      · cases k <;> simp_all [TKey.erase]
        exact .here _ _ _ _ _
      · exact .there _ _ _ _ _ (ih.mpr h)

/-- An attribute capability is in `c` exactly when its erasure is in `eraseCaps c`. -/
theorem capAttrMem_iff {x : Expr} {a : Attr} {c : TCaps} :
    CapAttrMem x a c ↔ (x, Key.attr a) ∈ eraseCaps c := by
  induction c with
  | nil => exact ⟨nofun, nofun⟩
  | cons p c ih =>
    obtain ⟨x', k⟩ := p
    constructor
    · intro h
      cases h with
      | here => simp [TKey.erase]
      | hereT => simp [TKey.erase]
      | there _ _ _ h => exact List.mem_cons_of_mem _ (ih.mp h)
    · intro h
      rcases List.mem_cons.mp h with h | h
      · cases k <;> simp_all [TKey.erase]
        · exact .here _ _ _
        · exact .hereT _ _ _ _ _
      · exact .there _ _ _ _ _ (ih.mpr h)

/-- A structural `CapMerge` is concatenation. -/
theorem capMerge_eq {c₁ c₂ c : TCaps} (h : CapMerge c₁ c₂ c) : c = c₁ ++ c₂ := by
  induction h with
  | nil => rfl
  | left _ _ _ _ _ _ ih => simp only [ih, List.cons_append]

/-- Membership through a structural `CapMerge` is exactly membership in either side. -/
theorem capMerge_mem {c₁ c₂ c : TCaps} (h : CapMerge c₁ c₂ c) (k : Expr × Key) :
    k ∈ eraseCaps c ↔ k ∈ eraseCaps c₁ ∨ k ∈ eraseCaps c₂ := by
  rw [capMerge_eq h, eraseCaps_append, List.mem_append]

/-- A structural `CapMerge` output is set-equivalent to the functional `∪`. -/
theorem capMerge_capsEquiv_union {c₁ c₂ c : TCaps} (h : CapMerge c₁ c₂ c) :
    CapsEquiv (eraseCaps c) (eraseCaps c₁ ∪ eraseCaps c₂) := by
  intro k
  rw [capMerge_mem h k, List.mem_union_iff]

/-- A `CapMerge` of caps equivalent to `c` and `c₁` is equivalent to `c ∪ c₁`. -/
theorem capMerge_capsEquiv {c₀ ca cca : TCaps} {c c₁ : Capabilities}
    (hm : CapMerge c₀ ca cca) (hc : CapsEquiv (eraseCaps c₀) c) (hca : CapsEquiv (eraseCaps ca) c₁) :
    CapsEquiv (eraseCaps cca) (c ∪ c₁) :=
  (capMerge_capsEquiv_union hm).trans (CapsEquiv.union hc hca)

/-- Concatenation is a `CapMerge`. -/
theorem capMerge_append (c₁ c₂ : TCaps) : CapMerge c₁ c₂ (c₁ ++ c₂) := by
  induction c₁ with
  | nil => exact .nil _
  | cons p c₁ ih => exact .left _ _ _ _ _ ih

end Cedar.Validation.Relational
