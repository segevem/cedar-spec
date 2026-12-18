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

import CedarGen.Relational.InstanceLaws
import CedarGen.Relational.InstanceTotal
import Specimen.Basalt
import Specimen.Correctness.CompleteOf
import Specimen.Correctness.Workers

/-! # The first steps of `has` paths

`RequestVarStep` and `EntityTypeStep` choose the start of a path and a first name it can go on
past together. Their checkers are derived here, before `ExprGen`, and their `TotalFor` instances
draw from the schema's attribute edges (`TotalFor.ofCandidates`), checked by those checkers: one
choice among all the edges, so a draw never lands on a start the path cannot leave. -/

namespace Cedar.Validation.Relational

open Cedar.Spec Cedar.Data Cedar.Validation Specimen Specimen.Correctness

set_option specimen.multiOutput true
set_option maxHeartbeats 4000000

set_option specimen.emitSound true in
set_option specimen.emitComplete false in
set_option specimen.plainBinds true in
derive_mutual
  checker (fun syn env ety a ty' => EntityTypeStep syn env ety a ty'),
  checker (fun syn env v ty a ty' => RequestVarStep syn env v ty a ty')

/-- The derived checks are sound, as the soundness proofs of the generators that draw from their
candidate lists read them (`@[specimen_check]`). -/
@[specimen_check] theorem entityTypeStep_of_decOpt {syn : SyntaxCheck} {env : TypeEnv}
    {ety : EntityType} {a : Attr} {ty' : CedarType} {s : Nat} :
    DecOpt.decOpt (P := EntityTypeStep syn env ety a ty') s = .ok true →
      EntityTypeStep syn env ety a ty' :=
  fun h => (worker% check EntityTypeStep [] checkSound) _ _ _ _ _ _ _ _ h

@[specimen_check] theorem requestVarStep_of_decOpt {syn : SyntaxCheck} {env : TypeEnv} {v : Var}
    {ty : CedarType} {a : Attr} {ty' : CedarType} {s : Nat} :
    DecOpt.decOpt (P := RequestVarStep syn env v ty a ty') s = .ok true →
      RequestVarStep syn env v ty a ty' :=
  fun h => (worker% check RequestVarStep [] checkSound) _ _ _ _ _ _ _ _ _ h

/-- The attributes of the entity type `ety` with their types, as edges from `ty`. -/
def entityEdges (env : TypeEnv) (ety : EntityType) : List (Attr × CedarType) :=
  (entityAttrs env.ets ety).flatMap fun rty => rty.toList.map fun (a, q) => (a, q.getType)

/-- Every attribute of every standard entity type of `env`, with its type. -/
def entityAttrEdges (env : TypeEnv) : List (EntityType × Attr × CedarType) :=
  env.ets.toList.flatMap fun (ety, _) => (entityEdges env ety).map fun (a, ty) => (ety, a, ty)

/-- Every attribute of the type of every request variable of `env`, with its type. -/
def requestVarEdges (env : TypeEnv) : List (Var × CedarType × Attr × CedarType) :=
  let ents : List (Var × EntityType) :=
    [(.principal, env.reqty.principal), (.action, env.reqty.action.ty), (.resource, env.reqty.resource)]
  ents.flatMap (fun (v, ety) => (entityEdges env ety).map fun (a, ty) => (v, .entity ety, a, ty)) ++
    env.reqty.context.toList.map fun (a, q) => (.context, .record env.reqty.context, a, q.getType)

theorem qualifiedTypeOf_getType {q : QualifiedType} {ty : CedarType} (h : QualifiedTypeOf q ty) :
    q.getType = ty := by cases h <;> rfl

theorem mem_entityEdges {env : TypeEnv} {ety : EntityType} {rty : RecordType} {a : Attr}
    {qty : QualifiedType} {ty : CedarType} (hm : ety ↦ᵃᵗᵗ rty ∈ env.ets) (hq : a ↦ qty ∈ rty)
    (hqt : QualifiedTypeOf qty ty) : (a, ty) ∈ entityEdges env ety := by
  simp only [entityEdges, List.mem_flatMap, List.mem_map, Prod.exists]
  exact ⟨rty, mem_entityAttrs.mpr hm, a, qty, mapContains_mem_toList hq, by rw [qualifiedTypeOf_getType hqt]⟩

theorem standard_mem_of_mapContainsAttrs {ety : EntityType} {rty : RecordType} {ets : EntitySchema}
    (h : ety ↦ᵃᵗᵗ rty ∈ ets) : ∃ e, (ety, e) ∈ ets.toList := by
  induction h with
  | here _ _ _ _ => exact ⟨_, List.mem_cons_self ..⟩
  | there _ _ _ _ _ _ ih => obtain ⟨e, he⟩ := ih; exact ⟨e, List.mem_cons_of_mem _ he⟩

theorem attrTypeIs_entity {env : TypeEnv} {ety : EntityType} {a : Attr} {ty' : CedarType}
    (h : AttrTypeIs env (.entity ety) a ty') :
    ∃ rty qty, ety ↦ᵃᵗᵗ rty ∈ env.ets ∧ a ↦ qty ∈ rty ∧ QualifiedTypeOf qty ty' := by
  cases h
  exact ⟨_, _, ‹_›, ‹_›, ‹_›⟩

theorem entityTypeStep_mem {syn : SyntaxCheck} {env : TypeEnv} {ety : EntityType} {a : Attr}
    {ty' : CedarType} (h : EntityTypeStep syn env ety a ty') :
    (ety, a, ty') ∈ entityAttrEdges env := by
  cases h
  obtain ⟨rty, qty, hm, hq, hqt⟩ := attrTypeIs_entity ‹AttrTypeIs _ _ _ _›
  obtain ⟨e, he⟩ := standard_mem_of_mapContainsAttrs hm
  simp only [entityAttrEdges, List.mem_flatMap, List.mem_map, Prod.exists]
  exact ⟨ety, e, he, a, ty', mem_entityEdges hm hq hqt, rfl⟩


theorem attrTypeIs_record {env : TypeEnv} {rty : RecordType} {a : Attr} {ty' : CedarType}
    (h : AttrTypeIs env (.record rty) a ty') : ∃ qty, a ↦ qty ∈ rty ∧ QualifiedTypeOf qty ty' := by
  cases h
  exact ⟨_, ‹_›, ‹_›⟩

theorem mem_entityVarEdges {env : TypeEnv} {v : Var} {ety : EntityType} {a : Attr} {ty' : CedarType}
    (hv : (v, ety) ∈ [(Var.principal, env.reqty.principal), (Var.action, env.reqty.action.ty),
      (Var.resource, env.reqty.resource)])
    (h : AttrTypeIs env (.entity ety) a ty') :
    (v, .entity ety, a, ty') ∈ requestVarEdges env := by
  obtain ⟨rty, qty, hm, hq, hqt⟩ := attrTypeIs_entity h
  simp only [requestVarEdges, List.mem_append, List.mem_flatMap, List.mem_map, Prod.exists]
  exact .inl ⟨v, ety, hv, a, ty', mem_entityEdges hm hq hqt, rfl⟩

theorem requestVarStep_mem {syn : SyntaxCheck} {env : TypeEnv} {v : Var} {ty : CedarType} {a : Attr}
    {ty' : CedarType} (h : RequestVarStep syn env v ty a ty') :
    (v, ty, a, ty') ∈ requestVarEdges env := by
  cases h
  obtain ⟨hrv, hat⟩ : RequestVarType env v ty ∧ AttrTypeIs env ty a ty' := ⟨‹_›, ‹_›⟩
  cases hrv with
  | principal => exact mem_entityVarEdges (by simp) hat
  | action => exact mem_entityVarEdges (by simp) hat
  | resource => exact mem_entityVarEdges (by simp) hat
  | context _ _ _ _ _ ctx =>
    obtain ⟨qty, hq, hqt⟩ := attrTypeIs_record hat
    simp only [requestVarEdges, List.mem_append, List.mem_map, Prod.exists]
    exact .inr ⟨a, qty, mapContains_mem_toList hq, by rw [qualifiedTypeOf_getType hqt]⟩

instance (priority := high) {syn : SyntaxCheck} {env : TypeEnv} :
    TotalFor (EntityType × Attr × CedarType) (fun p => EntityTypeStep syn env p.1 p.2.1 p.2.2) :=
  .ofCandidates (entityAttrEdges env) fun _ h => entityTypeStep_mem h

instance (priority := high) {syn : SyntaxCheck} {env : TypeEnv} :
    TotalFor (Var × CedarType × Attr × CedarType)
      (fun p => RequestVarStep syn env p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  .ofCandidates (requestVarEdges env) fun _ h => requestVarStep_mem h

end Cedar.Validation.Relational
