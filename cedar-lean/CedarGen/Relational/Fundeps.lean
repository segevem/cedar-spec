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

import Cedar.Thm.Data.List
import Cedar.Validation.Relational.Typing
import Lean
import Specimen.Fundep

/-!
Uniqueness (functional dependency) of the V1 typing relation: under a well-formed environment, an
expression has at most one type and one output capability list under given input capabilities,
whatever the flags.
-/

set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false


/-! ## Proof automation

`saturate [t₁, …]`: for each pair of hypotheses `h₁ h₂` with the same head whose types are not
defeq, try each `tᵢ h₁ h₂` (an equation, or a pair of them); on success `cases` it. Repeat until
nothing applies. `excl [t₁, …]`: close the goal by `tᵢ h₁ h₂ : False` or `tᵢ h : False` for some
hypotheses whose heads match the first explicit parameters of `tᵢ`. -/

section Automation
open Lean Meta Elab Tactic Term

def headKey (e : Expr) : MetaM (Option Name) := do
  let e ← instantiateMVars e
  return e.getAppFn.constName?

/-- Heads of the first `n` explicit parameters of the type of `fn`. -/
def paramKeys (fn : Expr) (n : Nat) : MetaM (Array (Option Name)) := do
  let ty ← inferType fn
  forallTelescopeReducing ty fun xs _ => do
    let mut ks := #[]
    for x in xs do
      if ks.size ≥ n then break
      let d ← x.fvarId!.getDecl
      if d.binderInfo.isExplicit then ks := ks.push (← headKey d.type)
    return ks

def hypList : TacticM (Array (FVarId × Expr × Option Name)) := withMainContext do
  let mut hs := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if (← isProp ty) then hs := hs.push (d.fvarId, ty, ← headKey ty)
  return hs

/-- Side goals of `saturate`/`excl` lemmas. Extended with `macro_rules` below. -/
syntax "fill_tac" : tactic

/-- An identifier: a local hypothesis or a constant. -/
def resolveFn (t : Syntax) : TacticM Expr := withMainContext do
  match t with
  | `($id:ident) =>
    match (← getLCtx).findFromUserName? id.getId with
    | some d => return .fvar d.fvarId
    | none => mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverloadWithInfo id)
  | _ => throwError "saturate/excl: identifiers only"

/-- `fn a₁ … aₙ`: each `aᵢ` fills the first explicit `Prop` parameter it fits; the other
    `Prop` parameters are closed by `fill_tac`; the rest by unification. -/
def applyTo (fn : Expr) (args : Array FVarId) : TacticM Expr := withMainContext do
  let (mvs, bis, _) ← forallMetaTelescopeReducing (← inferType fn)
  let mut used := Array.replicate mvs.size false
  for a in args do
    let aty ← inferType (.fvar a)
    let mut ok := false
    for i in [0:mvs.size] do
      if used[i]! || !bis[i]!.isExplicit then continue
      let mty ← instantiateMVars (← inferType mvs[i]!)
      if !(← isProp mty) then continue
      let s ← saveState
      if ← isDefEq mty aty then
        mvs[i]!.mvarId!.assign (.fvar a)
        used := used.set! i true; ok := true; break
      else s.restore
    unless ok do throwError "argument does not fit"
  for i in [0:mvs.size] do
    let mv := mvs[i]!.mvarId!
    if ← mv.isAssigned then continue
    let mut mty ← instantiateMVars (← mv.getType)
    if !(← isProp mty) then continue
    if mty.isAppOfArity ``autoParam 2 then mty := mty.appFn!.appArg!
    if mty.hasExprMVar then
      -- a side goal whose other arguments are only fixed by it: a hypothesis
      let g ← mkFreshExprMVar mty
      try g.mvarId!.assumption catch _ => throwError "side goal has metavariables"
      mv.assign g
      continue
    let g ← mkFreshExprMVar mty
    let gs ← Lean.Elab.Term.withoutErrToSorry
      (Lean.Elab.Tactic.run g.mvarId! (evalTactic (← `(tactic| fill_tac))))
    unless gs.isEmpty do throwError "side goal unsolved"
    if (← instantiateMVars g).hasSorry then throwError "side goal closed by sorry"
    mv.assign g
  let e ← instantiateMVars (mkAppN fn mvs)
  if e.hasExprMVar then throwError "metavariables remain"
  return e

def elabWith (t : Syntax) (args : Array FVarId) : TacticM Expr := do
  let fn ← resolveFn t
  applyTo fn args

/-- Heads of the explicit `Prop` parameters of `fn`. -/
def propHeads (fn : Expr) : MetaM (Array Name) := do
  forallTelescopeReducing (← inferType fn) fun xs _ => do
    let mut ks := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      if d.binderInfo.isExplicit && (← isProp d.type) then
        if let some k ← headKey d.type then ks := ks.push k
    return ks

def satOnce (ts : Array Syntax) (dbg : Bool := false) : TacticM Bool := do
  let hs ← hypList
  let keyed ← withMainContext <| ts.filterMapM fun t => do
    try return some (t, ← propHeads (← resolveFn t)) catch _ => return none
  for i in [0:hs.size] do
    for j in [i+1:hs.size] do
      let (f₁, t₁, k₁) := hs[i]!
      let (f₂, t₂, k₂) := hs[j]!
      if k₁.isNone || k₂.isNone then continue
      if k₁ == k₂ then
        if ← withMainContext (withNewMCtxDepth (isDefEq t₁ t₂)) then continue
      for (t, ks) in keyed do
        unless ks.contains k₁.get! && ks.contains k₂.get! do continue
        if k₁ != k₂ && ks.size < 2 then continue
        let s ← saveState
        try
          let e ← try elabWith t #[f₁, f₂] catch _ => elabWith t #[f₂]
          let g ← getMainGoal
          let ty ← g.withContext do instantiateMVars (← inferType e)
          if let some (_, l, r) := ty.eq? then
            if ← g.withContext (withNewMCtxDepth (isDefEq l r)) then throwError "trivial"
          let g ← g.assert `satEq ty e
          let (_, g) ← g.intro1P
          replaceMainGoal [g]
          evalTactic (← `(tactic| cases $(mkIdent `satEq):ident))
          return true
        catch ex =>
          s.restore
          if dbg then logInfo m!"sat {t}: {ex.toMessageData}"
  return false

elab "fd_saturate! " "[" ts:term,* "]" : tactic => do
  discard <| satOnce (ts.getElems.map (·.raw)) true

elab "fd_saturate " "[" ts:term,* "]" : tactic => do
  let ts := ts.getElems.map (·.raw)
  let mut fuel := 60
  while fuel > 0 do
    fuel := fuel - 1
    if (← getGoals).isEmpty then return
    if !(← satOnce ts) then return

/-- `derive [t]`: add `t h` for every hypothesis `h` it applies to. -/
elab "fd_derive " "[" ts:term,* "]" : tactic => do
  for t in ts.getElems do
    for (f, _, _) in ← hypList do
      let s ← saveState
      try
        let e ← elabWith t #[f]
        let g ← getMainGoal
        let ty ← g.withContext do instantiateMVars (← inferType e)
        let g ← g.assert `derived ty e
        let (_, g) ← g.intro1P
        replaceMainGoal [g]
      catch _ => s.restore

def exclOnce (ts : Array Syntax) : TacticM Bool := do
  let hs ← hypList
  for t in ts do
    let keys ← withMainContext do
      try
        paramKeys (← resolveFn t) 2
      catch _ => pure #[]
    if keys.isEmpty then continue
    let tryArgs (args : Array FVarId) : TacticM Bool := do
      let s ← saveState
      try
        let e ← elabWith t args
        let g ← getMainGoal
        let ty ← g.withContext do whnfR (← instantiateMVars (← inferType e))
        unless ty.isConstOf ``False do throwError "not False"
        g.withContext do g.assign (← mkFalseElim (← g.getType) e)
        replaceMainGoal []
        return true
      catch _ => s.restore; return false
    for i in [0:hs.size] do
      let (f₁, _, k₁) := hs[i]!
      if k₁ != keys[0]! then continue
      if keys.size == 1 then
        if ← tryArgs #[f₁] then return true
      else
        if ← tryArgs #[f₁] then return true
        for j in [0:hs.size] do
          let (f₂, _, k₂) := hs[j]!
          if i == j || k₂ != keys[1]! then continue
          if ← tryArgs #[f₁, f₂] then return true
  return false

elab "fd_excl " "[" ts:term,* "]" : tactic => do
  unless ← exclOnce (ts.getElems.map (·.raw)) do
    throwError "excl: no exclusion applies{indentD (MessageData.ofGoal (← getMainGoal))}"

end Automation

namespace Cedar.Validation.Relational.Fundep

open Cedar.Data Cedar.Spec Cedar.Validation Cedar.Validation.Relational

/-- Equality of capability lists as sets. -/
structure TCapsEquiv (a b : TCaps) : Prop where
  mem : ∀ k, k ∈ a ↔ k ∈ b


/-! ## Capabilities -/

theorem capMerge_eq {a b c c' : TCaps} (h : CapMerge a b c) (h' : CapMerge a b c') : c = c' := by
  induction h generalizing c' with
  | nil => cases h'; rfl
  | left x k c₁ c₂ c _ ih => cases h' with | left _ _ _ _ _ h' => rw [ih h']

theorem capMerge_append {a b c : TCaps} (h : CapMerge a b c) : c = a ++ b := by
  induction h with
  | nil => rfl
  | left x k c₁ c₂ c _ ih => rw [ih]; rfl

theorem capMerge_nil_right {a c : TCaps} (h : CapMerge a [] c) : c = a := by
  rw [capMerge_append h, List.append_nil]

@[specimen_fundep] theorem capMerge_unique {a b c c' : TCaps} (h : CapMerge a b c) (h' : CapMerge a b c') :
    TCapsEquiv c c' := by
  rw [capMerge_eq h h']; exact ⟨fun _ => Iff.rfl⟩

theorem eraseCaps_eq {c : TCaps} {S S' : Capabilities} (h : EraseCaps c S) (h' : EraseCaps c S') :
    S = S' := by
  induction h generalizing S' with
  | nil => cases h'; rfl
  | attr _ _ _ _ _ ih => cases h' with | attr _ _ _ _ h' => rw [ih h']
  | tag _ _ _ _ _ _ _ ih => cases h' with | tag _ _ _ _ _ _ h' => rw [ih h']
  | attrT _ _ _ _ _ _ _ ih => cases h' with | attrT _ _ _ _ _ _ h' => rw [ih h']

/-- Side conditions of the determinism lemmas, from the hypotheses in scope. Extended below. -/
syntax "side_tac" : tactic
macro_rules | `(tactic| side_tac) => `(tactic| assumption)
macro_rules | `(tactic| fill_tac) => `(tactic| side_tac)

/-! ## Lookups -/

theorem mapContains_mem {α β} [DecidableEq α] {k : α} {v : β} {m : Map α β} (h : MapContains k v m) :
    (k, v) ∈ m.toList := by
  induction h with
  | here => exact List.mem_cons_self
  | there => rename_i ih; exact List.mem_cons_of_mem _ ih

/-- `MapContains` reads the first binding, so the value is determined. -/
theorem mapContains_eq {α β} [DecidableEq α] {k : α} {v v' : β} {m : Map α β}
    (h : MapContains k v m) (h' : MapContains k v' m) : v = v' := by
  induction h with
  | here => cases h' with
    | here => rfl
    | there => rename_i hne _; exact absurd rfl hne
  | there => rename_i hne _ ih; cases h' with
    | here => exact absurd rfl hne
    | there => rename_i h'; exact ih h'

theorem notContains_mem {α β} [DecidableEq α] {k : α} {m : Map α β} (h : MapNotContainsKey k m) :
    ∀ v, (k, v) ∉ m.toList := by
  induction h with
  | empty => intro v h; cases h
  | skip _ _ _ hne _ ih =>
    intro v h
    simp only [Map.toList, List.mem_cons] at h ih
    rcases h with h | h
    · cases h; exact hne rfl
    · exact ih v h

theorem mapContains_notContains {α β} [DecidableEq α] {k : α} {v : β} {m : Map α β}
    (h : MapContains k v m) (h' : MapNotContainsKey k m) : False :=
  notContains_mem h' v (mapContains_mem h)

theorem lookup_cons_ne {k k' : EntityType} {v : EntitySchemaEntry} {l : List (EntityType × EntitySchemaEntry)}
    (h : k' ≠ k) : ((k', v) :: l).lookup k = l.lookup k := by
  simp only [List.lookup, beq_false_of_ne (Ne.symm h)]

theorem lookup_cons_self {k : EntityType} {v : EntitySchemaEntry} {l : List (EntityType × EntitySchemaEntry)} :
    ((k, v) :: l).lookup k = some v := by
  simp only [List.lookup, beq_self_eq_true]

theorem attrs_mem {ety : EntityType} {rty : RecordType} {ets : EntitySchema}
    (h : MapContainsAttrs ety rty ets) : ∃ a t, ets.toList.lookup ety = some (.standard ⟨a, rty, t⟩) := by
  induction h with
  | here => exact ⟨_, _, lookup_cons_self⟩
  | there => rename_i hne _ ih; have ⟨a, t, h⟩ := ih; exact ⟨a, t, (lookup_cons_ne hne).trans h⟩

theorem ancs_mem {ety : EntityType} {ancs : Set EntityType} {ets : EntitySchema}
    (h : MapContainsAncestors ety ancs ets) : ∃ a t, ets.toList.lookup ety = some (.standard ⟨ancs, a, t⟩) := by
  induction h with
  | here => exact ⟨_, _, lookup_cons_self⟩
  | there => rename_i hne _ ih; have ⟨a, t, h⟩ := ih; exact ⟨a, t, (lookup_cons_ne hne).trans h⟩

theorem tagType_mem {ety : EntityType} {ty : CedarType} {ets : EntitySchema}
    (h : MapContainsTagType ety ty ets) : ∃ a t, ets.toList.lookup ety = some (.standard ⟨a, t, some ty⟩) := by
  induction h with
  | here => exact ⟨_, _, lookup_cons_self⟩
  | there => rename_i hne _ ih; have ⟨a, t, h⟩ := ih; exact ⟨a, t, (lookup_cons_ne hne).trans h⟩

theorem noTags_mem {ety : EntityType} {ets : EntitySchema}
    (h : MapContainsNoTags ety ets) : ∃ a t, ets.toList.lookup ety = some (.standard ⟨a, t, none⟩) := by
  induction h with
  | here => exact ⟨_, _, lookup_cons_self⟩
  | there => rename_i hne _ ih; have ⟨a, t, h⟩ := ih; exact ⟨a, t, (lookup_cons_ne hne).trans h⟩

theorem enum_mem {ety : EntityType} {eids : Set String} {ets : EntitySchema}
    (h : MapContainsEnum ety eids ets) : ets.toList.lookup ety = some (.enum eids) := by
  induction h with
  | here => exact lookup_cons_self
  | there => rename_i hne _ ih; exact (lookup_cons_ne hne).trans ih

theorem notContains_lookup {ety : EntityType} {ets : EntitySchema} (h : MapNotContainsKey ety ets) :
    ets.toList.lookup ety = none := by
  induction h with
  | empty => rfl
  | skip => rename_i hne _ ih; exact (lookup_cons_ne (Ne.symm hne)).trans ih

/-- Two first bindings of one entity type are the same entry. -/
theorem ets_eq {ets : EntitySchema} {ety : EntityType} {e e' : EntitySchemaEntry}
    (h : ets.toList.lookup ety = some e) (h' : ets.toList.lookup ety = some e') : e = e' :=
  Option.some.inj (h.symm.trans h')

theorem ets_none {ets : EntitySchema} {ety : EntityType} {e : EntitySchemaEntry}
    (h : ets.toList.lookup ety = some e) (h' : MapNotContainsKey ety ets) : False := by
  rw [notContains_lookup h'] at h; cases h

theorem attrs_eq {ets : EntitySchema} {ety : EntityType} {r r' : RecordType}
    (h : MapContainsAttrs ety r ets) (h' : MapContainsAttrs ety r' ets) : r = r' := by
  have ⟨_, _, m⟩ := attrs_mem h; have ⟨_, _, m'⟩ := attrs_mem h'
  cases ets_eq m m'; rfl

theorem tagType_eq {ets : EntitySchema} {ety : EntityType} {t t' : CedarType}
    (h : MapContainsTagType ety t ets) (h' : MapContainsTagType ety t' ets) : t = t' := by
  have ⟨_, _, m⟩ := tagType_mem h; have ⟨_, _, m'⟩ := tagType_mem h'
  cases ets_eq m m'; rfl

theorem hasTagSchema_eq {ets : EntitySchema} {ety : EntityType} {t t' : CedarType}
    (h : HasTagSchema ets ety t) (h' : HasTagSchema ets ety t') : t = t' := by
  cases h with | mk h => cases h' with | mk h' => exact tagType_eq h h'

theorem ancs_eq {ets : EntitySchema} {ety : EntityType} {a a' : Set EntityType}
    (h : MapContainsAncestors ety a ets) (h' : MapContainsAncestors ety a' ets) : a = a' := by
  have ⟨_, _, m⟩ := ancs_mem h; have ⟨_, _, m'⟩ := ancs_mem h'
  cases ets_eq m m'; rfl

theorem attrs_enum {ets : EntitySchema} {ety : EntityType} {r : RecordType} {eids : Set String}
    (h : MapContainsAttrs ety r ets) (h' : MapContainsEnum ety eids ets) : False := by
  have ⟨_, _, m⟩ := attrs_mem h; cases ets_eq m (enum_mem h')

theorem ancs_enum {ets : EntitySchema} {ety : EntityType} {a : Set EntityType} {eids : Set String}
    (h : MapContainsAncestors ety a ets) (h' : MapContainsEnum ety eids ets) : False := by
  have ⟨_, _, m⟩ := ancs_mem h; cases ets_eq m (enum_mem h')

theorem tagType_enum {ets : EntitySchema} {ety : EntityType} {t : CedarType} {eids : Set String}
    (h : MapContainsTagType ety t ets) (h' : MapContainsEnum ety eids ets) : False := by
  have ⟨_, _, m⟩ := tagType_mem h; cases ets_eq m (enum_mem h')

theorem tagType_noTags {ets : EntitySchema} {ety : EntityType} {t : CedarType}
    (h : MapContainsTagType ety t ets) (h' : MapContainsNoTags ety ets) : False := by
  have ⟨_, _, m⟩ := tagType_mem h; have ⟨_, _, m'⟩ := noTags_mem h'; cases ets_eq m m'

theorem attrs_notContains {ets : EntitySchema} {ety : EntityType} {r : RecordType}
    (h : MapContainsAttrs ety r ets) (h' : MapNotContainsKey ety ets) : False := by
  have ⟨_, _, m⟩ := attrs_mem h; exact ets_none m h'

theorem ancs_notContains {ets : EntitySchema} {ety : EntityType} {a : Set EntityType}
    (h : MapContainsAncestors ety a ets) (h' : MapNotContainsKey ety ets) : False := by
  have ⟨_, _, m⟩ := ancs_mem h; exact ets_none m h'

theorem tagType_notContains {ets : EntitySchema} {ety : EntityType} {t : CedarType}
    (h : MapContainsTagType ety t ets) (h' : MapNotContainsKey ety ets) : False := by
  have ⟨_, _, m⟩ := tagType_mem h; exact ets_none m h'

theorem enum_notContains {ets : EntitySchema} {ety : EntityType} {eids : Set String}
    (h : MapContainsEnum ety eids ets) (h' : MapNotContainsKey ety ets) : False :=
  ets_none (enum_mem h) h'

theorem hasTagSchema_noTags {ets : EntitySchema} {ety : EntityType} {t : CedarType}
    (h : HasTagSchema ets ety t) (h' : NoTags ets ety) : False := by
  cases h with
  | mk h => cases h' with
    | none h' => exact tagType_noTags h h'
    | enum _ h' => exact tagType_enum h h'

theorem hasTagSchema_notContains {ets : EntitySchema} {ety : EntityType} {t : CedarType}
    (h : HasTagSchema ets ety t) (h' : MapNotContainsKey ety ets) : False := by
  cases h with | mk h => exact tagType_notContains h h'


/-! ## Small relations -/

theorem boolTypeNeq_irrefl {b : BoolType} (h : BoolTypeNeq b b) : False := nomatch h

theorem primNeq_irrefl {p : Prim} (h : PrimNeq p p) : False := by
  cases h <;> contradiction

theorem notBothLit {p₁ p₂ : Prim} (h : ¬ BothLit (.lit p₁) (.lit p₂)) : False := h (.mk _ _)

theorem notFf_ff (h : NotFf .ff) : False := nomatch h

theorem qualifiedTypeOf_eq {q : QualifiedType} {t t' : CedarType} (h : QualifiedTypeOf q t)
    (h' : QualifiedTypeOf q t') : t = t' := by
  cases h <;> cases h' <;> rfl

theorem qualifiedTypeOf_getType {q : QualifiedType} {t : CedarType} (h : QualifiedTypeOf q t) :
    q.getType = t := by
  cases h <;> rfl

/-! ## Lub -/

mutual
theorem lub_eq : ∀ {t₁ t₂ t t' : CedarType}, Lub t₁ t₂ t → Lub t₁ t₂ t' → t = t'
  | _, _, _, _, .boolSame _, .boolSame _ => rfl
  | _, _, _, _, .boolSame _, .boolDiff _ _ h => (boolTypeNeq_irrefl h).elim
  | _, _, _, _, .boolDiff _ _ h, .boolSame _ => (boolTypeNeq_irrefl h).elim
  | _, _, _, _, .boolDiff _ _ _, .boolDiff _ _ _ => rfl
  | _, _, _, _, .int, .int => rfl
  | _, _, _, _, .string, .string => rfl
  | _, _, _, _, .entity _, .entity _ => rfl
  | _, _, _, _, .ext _, .ext _ => rfl
  | _, _, _, _, .set _ _ _ h, .set _ _ _ h' => by rw [lub_eq h h']
  | _, _, _, _, .record _ _ _ h, .record _ _ _ h' => by rw [lubRecord_eq h h']
theorem lubQualified_eq : ∀ {q₁ q₂ q q' : QualifiedType}, LubQualified q₁ q₂ q →
    LubQualified q₁ q₂ q' → q = q'
  | _, _, _, _, .optional _ _ _ h, .optional _ _ _ h' => by rw [lub_eq h h']
  | _, _, _, _, .required _ _ _ h, .required _ _ _ h' => by rw [lub_eq h h']
theorem lubRecord_eq : ∀ {r₁ r₂ r r' : List (Attr × QualifiedType)}, LubRecord r₁ r₂ r →
    LubRecord r₁ r₂ r' → r = r'
  | _, _, _, _, .nil, .nil => rfl
  | _, _, _, _, .cons _ _ _ _ _ _ _ hq hr, .cons _ _ _ _ _ _ _ hq' hr' => by
    rw [lubQualified_eq hq hq', lubRecord_eq hr hr']
end

theorem lubRecord_keys : ∀ {r₁ r₂ r : List (Attr × QualifiedType)}, LubRecord r₁ r₂ r →
    r.map Prod.fst = r₁.map Prod.fst
  | [], _, _, h => by cases h; rfl
  | _ :: _, _, _, h => by
    cases h with | cons _ _ _ _ _ _ _ _ hr => simp only [List.map_cons, lubRecord_keys hr]


theorem lub_entity {a b : EntityType} {t : CedarType} (h : Lub (.entity a) (.entity b) t)
    (hne : a ≠ b) : False := by
  cases h; exact hne rfl

theorem allLub_eq {a t t' : CedarType} {ts : List CedarType} (h : AllLub a ts t)
    (h' : AllLub a ts t') : t = t' := by
  induction h generalizing t' with
  | nil => cases h'; rfl
  | cons _ _ _ _ _ hl _ ih =>
    cases h' with | cons _ _ _ _ _ hl' hr' => cases lub_eq hl hl'; exact ih hr'

/-! ## Hierarchy -/

theorem desc_notDesc {ets : EntitySchema} {acts : ActionSchema} {e₁ e₂ : EntityType}
    (h : DescendentOf ets acts e₁ e₂) (h' : NotDescendentOf ets acts e₁ e₂) : False := by
  cases h' with
  | diff ancs hne ha hnm => cases h with
    | refl => exact hne rfl
    | ancestor _ ancs' ha' hm => cases ancs_eq ha ha'; exact hnm hm
    | action _ hnc _ => exact ancs_notContains ha hnc
  | enum eids hne he => cases h with
    | refl => exact hne rfl
    | ancestor _ _ ha' _ => exact ancs_enum ha' he
    | action _ hnc _ => exact enum_notContains he hnc

theorem desc_actionFf {ets : EntitySchema} {acts : ActionSchema} {e₁ e₂ : EntityType}
    (h : DescendentOf ets acts e₁ e₂) (hnc : MapNotContainsKey e₁ ets) (hne : e₁ ≠ e₂ := by assumption)
    (hnm : ¬ MaybeActionDescendentOf acts e₁ e₂ := by assumption) : False := by
  cases h with
  | refl => exact hne rfl
  | ancestor _ _ ha _ => exact ancs_notContains ha hnc
  | action _ _ hm => exact hnm hm

theorem actDesc_notActDesc {acts : ActionSchema} {u₁ u₂ : EntityUID}
    (h : ActionDescendentOf acts u₁ u₂) (h' : NotActionDescendentOf acts u₁ u₂) : False := by
  cases h' with
  | diff entry hne he hnm => cases h with
    | refl => exact hne rfl
    | ancestor _ entry' he' hm => cases mapContains_eq he he'; exact hnm hm

theorem actDesc_litMem {acts : ActionSchema} {u₁ u₂ : EntityUID}
    (h : ActionDescendentOf acts u₁ u₂)
    (h' : ¬ IsActionLitMem (.lit (.entityUID u₁)) (.lit (.entityUID u₂)) acts) : False := by
  cases h with
  | refl _ he => exact h' (.mk _ _ _ _ he)
  | ancestor _ _ he _ => exact h' (.mk _ _ _ _ he)

theorem notActDesc_litMem {acts : ActionSchema} {u₁ u₂ : EntityUID}
    (h : NotActionDescendentOf acts u₁ u₂)
    (h' : ¬ IsActionLitMem (.lit (.entityUID u₁)) (.lit (.entityUID u₂)) acts) : False := by
  cases h with
  | diff _ _ he _ => exact h' (.mk _ _ _ _ he)

/-! ## Attribute steps -/

theorem hasAttrInRecord_mem {rty : RecordType} {x : Expr} {a : Attr} {c : TCaps} {k : Bool}
    {t : CedarType} {ci : TCaps} (h : HasAttrInRecord rty x a c k t ci) :
    ∃ q, MapContains a q rty := by
  cases h <;> exact ⟨_, ‹_›⟩

theorem hasAttrInRecord_bool {rty : RecordType} {x : Expr} {a : Attr} {c : TCaps} {k : Bool}
    {t : CedarType} {ci : TCaps} (h : HasAttrInRecord rty x a c k t ci) : ∃ b, t = .bool b := by
  cases h <;> exact ⟨_, rfl⟩

theorem hasAttrInRecord_notContains {rty : RecordType} {x : Expr} {a : Attr} {c : TCaps}
    {k : Bool} {t : CedarType} {ci : TCaps} (h : HasAttrInRecord rty x a c k t ci)
    (h' : MapNotContainsKey a rty) : False := by
  have ⟨_, hm⟩ := hasAttrInRecord_mem h; exact mapContains_notContains hm h'

theorem hasAttrInRecord_eq {rty : RecordType} {x : Expr} {a : Attr} {c : TCaps} {k : Bool}
    {t t' : CedarType} {ci ci' : TCaps} (h : HasAttrInRecord rty x a c k t ci)
    (h' : HasAttrInRecord rty x a c k t' ci') :
    (t, ci) = (t', ci') := by
  cases h <;> cases h' <;> (try contradiction) <;> (try rfl) <;>
    fd_saturate [mapContains_eq, qualifiedTypeOf_eq, eraseCaps_eq] <;> rfl

theorem getAttrInRecord_eq {rty : RecordType} {x : Expr} {a : Attr} {c : TCaps}
    {t t' : CedarType} (h : GetAttrInRecord rty x a c t) (h' : GetAttrInRecord rty x a c t') : t = t' := by
  cases h <;> cases h' <;> fd_saturate [mapContains_eq] <;> rfl

theorem getAttrInRecord_req {rty : RecordType} {x : Expr} {a : Attr} {c : TCaps}
    {t t' : CedarType} (h : GetAttrInRecord rty x a c t) (h' : MapContains a (.required t') rty) : t = t' := by
  cases h with
  | required hm => cases mapContains_eq hm h'; rfl
  | optional _ hm => cases mapContains_eq hm h'

theorem getAttrInRecord_opt {rty : RecordType} {x : Expr} {a : Attr} {c : TCaps}
    {t t' : CedarType} (h : GetAttrInRecord rty x a c t) (h' : MapContains a (.optional t') rty) : t = t' := by
  cases h with
  | required hm => cases mapContains_eq hm h'
  | optional _ hm => cases mapContains_eq hm h'; rfl


/-! ## Typing on an already-typed receiver -/

theorem hasAttrOn_eq {env : TypeEnv} {ty : CedarType} {x : Expr} {a : Attr} {c : TCaps}
    {b b' : BoolType} {ci ci' : TCaps} (h : HasAttrOn env ty x a c b ci)
    (h' : HasAttrOn env ty x a c b' ci') : (b, ci) = (b', ci') := by
  cases h <;> cases h' <;> (try rfl) <;>
    fd_saturate [attrs_eq, hasAttrInRecord_eq] <;>
    first
    | rfl
    | fd_excl [hasAttrInRecord_notContains, attrs_enum, attrs_notContains]

theorem getAttrOn_eq {env : TypeEnv} {ty : CedarType} {x : Expr} {a : Attr} {c : TCaps}
    {t t' : CedarType} (h : GetAttrOn env ty x a c t) (h' : GetAttrOn env ty x a c t') : t = t' := by
  cases h <;> cases h' <;> fd_saturate [attrs_eq, getAttrInRecord_eq] <;> rfl

theorem chain_eq_aux {env : TypeEnv} : ∀ (as : List Attr) {s₁ b₁ s₂ b₂ : SyntaxCheck}
    {ty : CedarType} {x : Expr} {a : Attr} {c : TCaps} {b b' : BoolType} {ci ci' : TCaps},
    ExtHasAttrChain s₁ b₁ env ty x a as c b ci → ExtHasAttrChain s₂ b₂ env ty x a as c b' ci' →
    (b, ci) = (b', ci') := by
  intro as
  induction as with
  | nil =>
    intro s₁ b₁ s₂ b₂ ty x a c b b' ci ci' h h'
    cases h <;> cases h' <;> fd_saturate [hasAttrOn_eq] <;> first | rfl | fd_excl [notFf_ff]
  | cons a' as ih =>
    intro s₁ b₁ s₂ b₂ ty x a c b b' ci ci' h h'
    cases h <;> cases h' <;> fd_saturate [hasAttrOn_eq, capMerge_eq, getAttrOn_eq] <;>
      (try rfl) <;> (try fd_excl [notFf_ff])
    all_goals fd_saturate [ih, capMerge_eq] <;> rfl

theorem chain_eq {s₁ b₁ s₂ b₂ : SyntaxCheck} {env : TypeEnv} {ty : CedarType} {x : Expr}
    {a : Attr} {as : List Attr} {c : TCaps} {b b' : BoolType} {ci ci' : TCaps}
    (h : ExtHasAttrChain s₁ b₁ env ty x a as c b ci)
    (h' : ExtHasAttrChain s₂ b₂ env ty x a as c b' ci') : (b, ci) = (b', ci') :=
  chain_eq_aux _ h h'

/-! ## Record literals -/

theorem insertSorted_canon {p : Attr × Expr} {axs axs' : List (Attr × Expr)}
    (h : InsertSortedField p axs axs') : List.insertCanonical Prod.fst p axs = axs' := by
  induction h with
  | nil => rfl
  | here a x a' x' axs hlt => simp only [List.insertCanonical, hlt, ite_true]
  | there a x a' x' axs axs' hlt _ ih =>
    have : ¬ a < a' := StrictLT.asymmetric _ _ hlt
    simp only [List.insertCanonical, this, ite_false, gt_iff_lt, hlt, ite_true, ih]

theorem sortsTo_canon {axs axs' : List (Attr × Expr)} (h : SortsTo axs axs') :
    List.canonicalize Prod.fst axs = axs' := by
  induction h with
  | nil => rfl
  | cons ax axs axs' axs'' _ hi ih =>
    obtain ⟨a, x⟩ := ax
    simp only [List.canonicalize, ih, insertSorted_canon hi]

theorem sortsTo_mem {axs axs' : List (Attr × Expr)} {p : Attr × Expr} (h : SortsTo axs axs')
    (hm : p ∈ axs') : p ∈ axs := by
  rw [← sortsTo_canon h] at hm; exact List.in_canonicalize_in_list hm

/-- A field typed by some typing. -/
def FieldTyped (c : TCaps) (env : TypeEnv) (x : Expr) (q : QualifiedType) : Prop :=
  ∃ d s ty o, q = .required ty ∧ HasType d s x c env ty o

/-- Fields related to their types. -/
abbrev FT (c : TCaps) (env : TypeEnv) (p : Attr × Expr) (q : Attr × QualifiedType) : Prop :=
  p.fst = q.fst ∧ FieldTyped c env p.snd q.snd

theorem record_forallᵥ {d : EntityCheck} {s : SyntaxCheck} {c : TCaps} {env : TypeEnv} :
    ∀ {lb : Option Attr} {axs : List (Attr × Expr)} {atys : List (Attr × QualifiedType)},
    HasTypeRecord d s lb axs c env atys → List.Forall₂ (FT c env) axs atys
  | _, [], _, h => by cases h; exact .nil
  | _, (a, x) :: axs, _, h => by
    cases h with
    | cons _ _ _ _ _ _ ty _ _ hx hr =>
      exact .cons ⟨rfl, _, _, _, _, rfl, hx⟩ (record_forallᵥ hr)

theorem fields_forallᵥ {d : EntityCheck} {s : SyntaxCheck} {c : TCaps} {env : TypeEnv} :
    ∀ {axs : List (Attr × Expr)} {atys : List (Attr × QualifiedType)},
    HasTypeFields d s axs c env atys → List.Forall₂ (FT c env) axs atys
  | [], _, h => by cases h; exact .nil
  | (a, x) :: axs, _, h => by
    cases h with
    | cons _ _ _ _ _ ty _ hx hr => exact .cons ⟨rfl, _, _, _, _, rfl, hx⟩ (fields_forallᵥ hr)

/-- The uniqueness statement for one expression. -/
abbrev Uniq (env : TypeEnv) (y : Expr) : Prop :=
  ∀ {d₁ d₂ : EntityCheck} {s₁ s₂ : SyntaxCheck} {c : TCaps} {t₁ t₂ : CedarType} {o₁ o₂ : TCaps},
    HasType d₁ s₁ y c env t₁ o₁ → HasType d₂ s₂ y c env t₂ o₂ → (t₁, o₁) = (t₂, o₂)

theorem forallᵥ_typed_eq {c : TCaps} {env : TypeEnv} :
    ∀ {axs : List (Attr × Expr)} {L₁ L₂ : List (Attr × QualifiedType)},
    (∀ a y, (a, y) ∈ axs → Uniq env y) →
    List.Forall₂ (FT c env) axs L₁ → List.Forall₂ (FT c env) axs L₂ → L₁ = L₂
  | [], [], [], _, _, _ => rfl
  | (a, y) :: axs, (a₁, q₁) :: L₁, (a₂, q₂) :: L₂, ih, .cons ⟨k₁, _, _, _, _, e₁, hx₁⟩ ht₁,
    .cons ⟨k₂, _, _, _, _, e₂, hx₂⟩ ht₂ => by
    simp only at k₁ k₂ e₁ e₂ hx₁ hx₂
    subst k₁ k₂ e₁ e₂
    cases ih _ y List.mem_cons_self hx₁ hx₂
    rw [forallᵥ_typed_eq (fun a y hm => ih a y (List.mem_cons_of_mem _ hm)) ht₁ ht₂]

theorem recordTypeOf_eq {d₁ d₂ : EntityCheck} {s₁ s₂ b₁ b₂ : SyntaxCheck} {axs : List (Attr × Expr)}
    {c : TCaps} {env : TypeEnv} {r₁ r₂ : RecordType} (ih : ∀ a y, (a, y) ∈ axs → Uniq env y)
    (h₁ : RecordTypeOf d₁ s₁ b₁ axs c env r₁) (h₂ : RecordTypeOf d₂ s₂ b₂ axs c env r₂) :
    r₁ = r₂ := by
  have ih' : ∀ {axs'}, SortsTo axs axs' → ∀ a y, (a, y) ∈ axs' → Uniq env y :=
    fun hs a y hm => ih a y (sortsTo_mem hs hm)
  cases h₁ with
  | sorted _ _ axs₁ _ _ L₁ hs₁ hr₁ => cases h₂ with
    | sorted _ _ axs₂ _ _ L₂ hs₂ hr₂ =>
      cases (sortsTo_canon hs₁).symm.trans (sortsTo_canon hs₂)
      rw [forallᵥ_typed_eq (ih' hs₁) (record_forallᵥ hr₁) (record_forallᵥ hr₂)]
    | lax _ _ _ L₂ hf₂ =>
      have hc := List.canonicalize_preserves_forallᵥ _ _ _ (fields_forallᵥ hf₂)
      rw [sortsTo_canon hs₁] at hc
      rw [Map.make, forallᵥ_typed_eq (ih' hs₁) (record_forallᵥ hr₁) hc]
  | lax _ _ _ L₁ hf₁ => cases h₂ with
    | sorted _ _ axs₂ _ _ L₂ hs₂ hr₂ =>
      have hc := List.canonicalize_preserves_forallᵥ _ _ _ (fields_forallᵥ hf₁)
      rw [sortsTo_canon hs₂] at hc
      rw [Map.make, forallᵥ_typed_eq (ih' hs₂) hc (record_forallᵥ hr₂)]
    | lax _ _ _ L₂ hf₂ =>
      rw [forallᵥ_typed_eq ih (fields_forallᵥ hf₁) (fields_forallᵥ hf₂)]


/-! ## Sizes -/

theorem sizeOf_mem_set {y : Expr} {xs : List Expr} (h : y ∈ xs) : sizeOf y < sizeOf xs :=
  List.sizeOf_lt_of_mem h

theorem sizeOf_mem_fields {a : Attr} {y : Expr} {axs : List (Attr × Expr)} (h : (a, y) ∈ axs) :
    sizeOf y < sizeOf axs := by
  have := List.sizeOf_lt_of_mem h; simp only [Prod.mk.sizeOf_spec] at this; omega

/-- `sizeOf y < sizeOf x` for an operand `y` of `x`. -/
syntax "size_tac" : tactic
macro_rules
  | `(tactic| size_tac) => `(tactic| (simp only [id, Expr.lit.sizeOf_spec, Expr.var.sizeOf_spec,
      Expr.ite.sizeOf_spec, Expr.and.sizeOf_spec, Expr.or.sizeOf_spec, Expr.unaryApp.sizeOf_spec,
      Expr.binaryApp.sizeOf_spec, Expr.getAttr.sizeOf_spec, Expr.hasAttr.sizeOf_spec,
      Expr.extHasAttr.sizeOf_spec, Expr.set.sizeOf_spec, Expr.record.sizeOf_spec,
      Expr.call.sizeOf_spec, List.cons.sizeOf_spec]; omega))
macro_rules
  | `(tactic| size_tac) => `(tactic| (have := sizeOf_mem_set ‹_›; simp only [Expr.set.sizeOf_spec,
      List.cons.sizeOf_spec, Expr.call.sizeOf_spec] at *; omega))
macro_rules
  | `(tactic| size_tac) => `(tactic| (have := sizeOf_mem_fields ‹_›; simp only [Expr.record.sizeOf_spec] at *; omega))

macro_rules | `(tactic| fill_tac) => `(tactic| size_tac)
-- the induction hypothesis of the main proofs, at an operand, a list or the fields of a record
macro_rules | `(tactic| fill_tac) => `(tactic|
  exact ‹∀ (y : Cedar.Spec.Expr), sizeOf y < _ → Uniq _ y› _ (by size_tac))
macro_rules | `(tactic| fill_tac) => `(tactic|
  exact fun y hy => ‹∀ (y : Cedar.Spec.Expr), sizeOf y < _ → Uniq _ y› y (by size_tac))
macro_rules | `(tactic| fill_tac) => `(tactic|
  exact fun _ y hy => ‹∀ (y : Cedar.Spec.Expr), sizeOf y < _ → Uniq _ y› y (by size_tac))

/-! ## Lists, calls and request variables -/

theorem list_eq {d₁ d₂ : EntityCheck} {s₁ s₂ : SyntaxCheck} {c : TCaps} {env : TypeEnv} :
    ∀ {xs : List Expr} {tys₁ tys₂ : List CedarType}, (∀ y ∈ xs, Uniq env y) →
    HasTypeList d₁ s₁ xs c env tys₁ → HasTypeList d₂ s₂ xs c env tys₂ → tys₁ = tys₂
  | [], _, _, _, h₁, h₂ => by cases h₁; cases h₂; rfl
  | x :: xs, _, _, ih, h₁, h₂ => by
    cases h₁ with
    | cons _ _ _ _ _ _ hx₁ hr₁ => cases h₂ with
      | cons _ _ _ _ _ _ hx₂ hr₂ =>
        cases ih x List.mem_cons_self hx₁ hx₂
        rw [list_eq (fun y hy => ih y (List.mem_cons_of_mem _ hy)) hr₁ hr₂]

theorem extCall_eq {d₁ d₂ : EntityCheck} {s₁ s₂ : SyntaxCheck} {f : ExtFun} {xs : List Expr}
    {c : TCaps} {env : TypeEnv} {t₁ t₂ : CedarType} (h₁ : HasTypeExtCall d₁ s₁ f xs c env t₁)
    (h₂ : HasTypeExtCall d₂ s₂ f xs c env t₂) : t₁ = t₂ := by
  cases h₁ <;> cases h₂ <;> rfl

theorem requestVarType_eq {env : TypeEnv} {v : Var} {t t' : CedarType}
    (h : RequestVarType env v t) (h' : RequestVarType env v t') : t = t' := by
  cases h <;> cases h' <;> rfl

theorem requestVarStep_type {syn : SyntaxCheck} {env : TypeEnv} {v : Var} {t : CedarType}
    {a : Attr} {t' : CedarType} (h : RequestVarStep syn env v t a t') : RequestVarType env v t := by
  cases h; assumption

theorem var_requestVarType {d : EntityCheck} {s : SyntaxCheck} {v : Var} {c : TCaps}
    {env : TypeEnv} {t t' : CedarType} {o : TCaps} (h : HasType d s (.var v) c env t o)
    (h' : RequestVarType env v t') : t = t' := by
  cases h <;> cases h' <;> rfl

/-! ## `getAttrPath` is admissible (from `Scratch/CanonInd.lean`) -/

theorem fieldReach_mc {fs : List (Attr × QualifiedType)} {a : Attr} {b : Bool} {ty : CedarType}
    {fs' : List (Attr × QualifiedType)} (h : FieldReach fs a b ty fs') :
    MapContains a (cond b (.required (.record (.mk fs'))) (.optional (.record (.mk fs')))) (Map.mk fs) := by
  induction h with
  | req => exact .here _ _ _
  | opt => exact .here _ _ _
  | there _ _ _ _ _ _ _ hne _ ih => exact .there _ _ _ _ _ (Ne.symm hne) ih

theorem getRecordAttr_get {fs : List (Attr × QualifiedType)} {x : Expr} {a : Attr} {c : TCaps}
    {ty : CedarType} {fs' : List (Attr × QualifiedType)} (h : GetRecordAttr fs x a c ty fs') :
    GetAttrInRecord (.mk fs) x a c (.record (.mk fs')) := by
  cases h with
  | required hf => exact .required _ _ _ _ _ (fieldReach_mc hf)
  | optional hc hf => exact .optional _ _ _ _ _ hc (fieldReach_mc hf)

theorem attrsReach_mc {ets : EntitySchema} {ety : EntityType} {a : Attr} {b : Bool}
    {ty : CedarType} {fs : List (Attr × QualifiedType)} (h : AttrsReach ets ety a b ty fs) :
    ∃ rty, MapContainsAttrs ety rty ets ∧
      MapContains a (cond b (.required (.record (.mk fs))) (.optional (.record (.mk fs)))) rty := by
  induction h with
  | here _ _ _ _ _ _ _ _ _ hf => exact ⟨_, .here _ _ _ _ _, fieldReach_mc hf⟩
  | there _ _ _ _ _ _ _ _ hne _ ih =>
    have ⟨rty, hm, hc⟩ := ih
    exact ⟨rty, .there _ _ _ _ _ hne hm, hc⟩

theorem lubReach_lubRecord {r₂ r₃ r : List (Attr × QualifiedType)} {ty₂ ty₃ : CedarType}
    (h : LubReach r₂ ty₂ ty₃ r₃ r) : LubRecord r₂ r₃ r := by
  induction h with
  | leafReq _ _ _ _ _ _ _ hl hr => exact .cons _ _ _ _ _ _ _ (.required _ _ _ hl) hr
  | leafOpt _ _ _ _ _ _ _ hl hr => exact .cons _ _ _ _ _ _ _ (.optional _ _ _ hl) hr
  | nestReq _ _ _ _ _ _ _ _ _ _ hr ih =>
    exact .cons _ _ _ _ _ _ _ (.required _ _ _ (.record _ _ _ ih)) hr
  | nestOpt _ _ _ _ _ _ _ _ _ _ hr ih =>
    exact .cons _ _ _ _ _ _ _ (.optional _ _ _ (.record _ _ _ ih)) hr
  | there _ _ _ _ _ _ _ _ _ hq _ ih => exact .cons _ _ _ _ _ _ _ hq ih

section Admissible
variable {decl : EntityCheck} {syn : SyntaxCheck}

theorem getAttrRecord_of {x₁ : Expr} {a : Attr} {c : TCaps} {env : TypeEnv} {rty : RecordType}
    {ty : CedarType} {oc₁ : TCaps} (hx : HasType decl syn x₁ c env (.record rty) oc₁)
    (hg : GetAttrInRecord rty x₁ a c ty) : HasType decl syn (.getAttr x₁ a) c env ty [] := by
  cases hg with
  | required hm => exact .getAttrRecordReq _ _ _ _ _ _ hx hm
  | optional hc hm => exact .getAttrRecordOpt _ _ _ _ _ _ hc hx hm

theorem getAttrEntity_of {x₁ : Expr} {a : Attr} {c : TCaps} {ets : EntitySchema}
    {acts : ActionSchema} {reqty : RequestType} {ety : EntityType} {rty : RecordType}
    {ty : CedarType} {oc₁ : TCaps} (hm : MapContainsAttrs ety rty ets)
    (hx : HasType decl syn x₁ c ⟨ets, acts, reqty⟩ (.entity ety) oc₁)
    (hg : GetAttrInRecord rty x₁ a c ty) :
    HasType decl syn (.getAttr x₁ a) c ⟨ets, acts, reqty⟩ ty [] := by
  cases hg with
  | required hc => exact .getAttrEntityReq _ _ _ _ _ _ _ _ _ hm hx hc
  | optional hc hc' => exact .getAttrEntityOpt _ _ _ _ _ _ _ _ _ hc hx hm hc'

mutual
theorem pathBase_hasType {x : Expr} {c : TCaps} {env : TypeEnv} {ty : CedarType}
    {fs : List (Attr × QualifiedType)} {cout : TCaps} :
    PathBase decl syn x c env ty fs cout → HasType decl syn x c env (.record (.mk fs)) cout
  | .context _ _ _ _ _ _ _ _ _ => .varContext _ _ _ _ _ _ _
  | .entityAttrReq _ _ _ _ _ _ _ _ _ hr hx =>
    have ⟨_, hm, hc⟩ := attrsReach_mc hr
    getAttrEntity_of hm hx (.required _ _ _ _ _ hc)
  | .entityAttrOpt _ _ _ _ _ _ _ _ _ hcap hx hr =>
    have ⟨_, hm, hc⟩ := attrsReach_mc hr
    getAttrEntity_of hm hx (.optional _ _ _ _ _ hcap hc)
  | .tag _ _ _ _ _ _ _ _ _ hcap hx ht _ hx₂ => .getTag _ _ _ _ _ _ _ _ hcap ht hx hx₂
  | .record _ _ _ _ _ _ hs hr =>
    .record _ _ _ _ (.sorted _ _ _ _ _ _ hs (reachFields_hasTypeRecord hr))
  | .iteTt _ _ _ _ _ _ _ _ _ _ _ h₁ hm hr hm' hd =>
    .iteTt _ _ _ _ _ _ _ _ _ _ h₁ hm (reachExpr_hasType hr) hm' hd
  | .iteFf _ _ _ _ _ _ _ _ _ h₁ hr hd => .iteFf _ _ _ _ _ _ _ _ h₁ (reachExpr_hasType hr) hd
  | .iteAnyBool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ hm _ hr hlr h₃ hm' =>
    .iteAnyBool _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ hm (reachExpr_hasType hr) h₃
      (.record _ _ _ (lubReach_lubRecord hlr)) hm'

theorem reachExpr_hasType {x : Expr} {c : TCaps} {env : TypeEnv} {ty : CedarType}
    {fs : List (Attr × QualifiedType)} {cout : TCaps} :
    ReachExpr decl syn x c env ty fs cout → HasType decl syn x c env (.record (.mk fs)) cout
  | .base _ _ _ _ _ _ h => pathBase_hasType h
  | .step _ _ _ _ _ _ _ h hg =>
    getAttrRecord_of (reachExpr_hasType h) (getRecordAttr_get hg)

theorem reachFields_hasTypeRecord {lb : Option Attr} {axs : List (Attr × Expr)} {c : TCaps}
    {env : TypeEnv} {ty : CedarType} {fs : List (Attr × QualifiedType)} :
    ReachFields decl syn lb axs c env ty fs → HasTypeRecord decl syn lb axs c env fs
  | .leaf _ _ _ _ _ _ _ _ hlt hx hr => .cons _ _ _ _ _ _ _ _ hlt hx hr
  | .nest _ _ _ _ _ _ _ _ _ hlt hx hr => .cons _ _ _ _ _ _ _ _ hlt (reachExpr_hasType hx) hr
  | .skip _ _ _ _ _ _ _ _ _ hlt hx hr =>
    .cons _ _ _ _ _ _ _ _ hlt hx (reachFields_hasTypeRecord hr)
end

/-- The granting `hasTag` of a pairing rule, as a typing on its own. -/
theorem hasTagAnyBool_of {x₁ x₂ : Expr} {c : TCaps} {ets : EntitySchema} {acts : ActionSchema}
    {reqty : RequestType} {ety : EntityType} {ty : CedarType} {S : Capabilities} {oc₁ oc₂ : TCaps}
    (ht : HasTagSchema ets ety ty) (hc : ¬ CapTagMem x₁ x₂ c)
    (h₁ : HasType decl syn x₁ c ⟨ets, acts, reqty⟩ (.entity ety) oc₁)
    (h₂ : HasType decl syn x₂ c ⟨ets, acts, reqty⟩ .string oc₂) (hS : EraseCaps c S) :
    HasType decl syn (.binaryApp .hasTag x₁ x₂) c ⟨ets, acts, reqty⟩ (.bool .anyBool)
      [(x₁, .tag x₂ ety S)] :=
  .hasTagAnyBool _ _ _ _ _ _ _ _ _ ht hc h₁ h₂ hS

/-- A `UsesHole` derivation, given a typing of the hole with no capabilities, is a typing. -/
theorem usesHole_hasType_aux {h : Expr} {hty : CedarType} {c : TCaps} {env : TypeEnv}
    (hh : HasType decl syn h c env hty []) : ∀ n x, sizeOf x < n → ∀ {ty},
    UsesHole decl syn h hty x c env ty → HasType decl syn x c env ty [] := by
  intro n
  induction n with
  | zero => intro x hx; omega
  | succ n ihn =>
  intro x hx ty hu
  have ihW : ∀ y, sizeOf y < sizeOf x → ∀ {ty},
      UsesHole decl syn h hty y c env ty → HasType decl syn y c env ty [] :=
    fun y hy => ihn y (by omega)
  clear ihn hx
  cases hu
  case here => exact hh
  all_goals
    have hu' := ‹UsesHole _ _ _ _ _ _ _ _›
    have := ihW _ (by size_tac) hu'
    all_goals try cases ‹CmpOp _›
    all_goals try cases ‹ArithOp _›
    all_goals try cases ‹OrderedType _›
    all_goals first
      | exact getAttrRecord_of this ‹_›
      | (apply HasType.binaryAppMemEntityEntity <;> first | assumption | exact .refl _ _ _)
      | (apply HasType.binaryAppEqNonLitLub <;> assumption)
      | (apply HasType.binaryAppLessInt <;> assumption)
      | (apply HasType.binaryAppLessDatetime <;> assumption)
      | (apply HasType.binaryAppLessDuration <;> assumption)
      | (apply HasType.binaryAppLessEqInt <;> assumption)
      | (apply HasType.binaryAppLessEqDatetime <;> assumption)
      | (apply HasType.binaryAppLessEqDuration <;> assumption)
      | (apply HasType.binaryAppAdd <;> assumption)
      | (apply HasType.binaryAppSub <;> assumption)
      | (apply HasType.binaryAppMul <;> assumption)
      | (apply HasType.unaryAppNeg <;> assumption)
      | (apply HasType.unaryAppNotTt <;> assumption)
      | (apply HasType.unaryAppNotFf <;> assumption)
      | (apply HasType.unaryAppNotAny <;> assumption)
      | (apply HasType.unaryAppLike <;> assumption)
      | (apply HasType.unaryAppIsEmpty <;> assumption)
      | (apply HasType.binaryAppContains <;> assumption)

/-- A `UsesHole` derivation, given a typing of the hole with no capabilities, is a typing. -/
theorem usesHole_hasType {h : Expr} {hty : CedarType} {x : Expr} {c : TCaps} {env : TypeEnv}
    {ty : CedarType} (hu : UsesHole decl syn h hty x c env ty)
    (hh : HasType decl syn h c env hty []) : HasType decl syn x c env ty [] :=
  usesHole_hasType_aux hh _ x (Nat.lt_succ_self _) hu


end Admissible

/-! ## Record types of literals are well formed -/

theorem sortedBy_nodup {β} {l : List (Attr × β)} (h : List.SortedBy Prod.fst l) :
    (l.map Prod.fst).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons p l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih (List.tail_sortedBy h)⟩
    rintro ⟨q, hq, he⟩
    have := List.sortedBy_implies_head_lt_tail h q hq
    rw [he] at this; exact StrictLT.irreflexive _ this

theorem forall₂_keys {c : TCaps} {env : TypeEnv} :
    ∀ {l₁ : List (Attr × Expr)} {l₂ : List (Attr × QualifiedType)},
    List.Forall₂ (FT c env) l₁ l₂ → l₂.map Prod.fst = l₁.map Prod.fst
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons ⟨k, _⟩ h => by simp only [List.map_cons, k, forall₂_keys h]

theorem forall₂_mem {c : TCaps} {env : TypeEnv} :
    ∀ {l₁ : List (Attr × Expr)} {l₂ : List (Attr × QualifiedType)} {q : Attr × QualifiedType},
    List.Forall₂ (FT c env) l₁ l₂ → q ∈ l₂ → ∃ p ∈ l₁, FT c env p q
  | [], [], _, .nil, hm => nomatch hm
  | _ :: _, _ :: _, _, .cons hh ht, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨_, List.mem_cons_self, hh⟩
    · have ⟨p, hp, hr⟩ := forall₂_mem ht hm; exact ⟨p, List.mem_cons_of_mem _ hp, hr⟩


/-! ## Produced types are well formed -/


/-! ## The start of an extended `has` -/

theorem pathStart_eq {d₁ d₂ : EntityCheck} {s₁ s₂ : SyntaxCheck} {x : Expr} {c : TCaps}
    {env : TypeEnv} {t₁ t₂ : CedarType} {a : Attr} {as₁ as₂ : List Attr} {f₁ f₂ : Bool}
    (hu : Uniq env x) (h₁ : HasPathStart d₁ s₁ x c env t₁ a as₁ f₁)
    (h₂ : HasPathStart d₂ s₂ x c env t₂ a as₂ f₂) : t₁ = t₂ := by
  cases h₁ <;> cases h₂
  all_goals first
    | exact requestVarType_eq (requestVarStep_type ‹_›) (requestVarStep_type ‹_›)
    | exact var_requestVarType ‹_› (requestVarStep_type ‹_›)
    | exact (var_requestVarType ‹_› (requestVarStep_type ‹_›)).symm
    | exact congrArg Prod.fst (hu ‹_› ‹_›)



/-! ## Uniqueness -/

set_option hygiene false in
/-- One step of the uniqueness proof: both derivations by cases, then saturation and exclusion. -/
macro "uniq_tac" : tactic => `(tactic|
  (intro d₁ d₂ s₁ s₂ c t₁ t₂ o₁ o₂ h₁ h₂
   cases h₁ <;> cases h₂ <;> fd_derive [reachExpr_hasType, usesHole_hasType, hasTagAnyBool_of] <;>
    fd_saturate [ihU, capMerge_eq, capMerge_nil_right, lub_eq, allLub_eq, list_eq, recordTypeOf_eq, extCall_eq,
      hasAttrInRecord_eq, getAttrInRecord_eq, getAttrInRecord_req, getAttrInRecord_opt,
      mapContains_eq, attrs_eq, hasTagSchema_eq, eraseCaps_eq,
      pathStart_eq, chain_eq] <;>
    first
    | rfl
    | contradiction
    | fd_excl [primNeq_irrefl, notBothLit, notFf_ff, lub_entity, desc_notDesc, desc_actionFf,
        actDesc_notActDesc, actDesc_litMem, notActDesc_litMem, hasAttrInRecord_notContains,
        attrs_notContains, attrs_enum, hasTagSchema_noTags, hasTagSchema_notContains]))

set_option maxHeartbeats 0 in
theorem uniq_lit {env : TypeEnv} {p : Prim}
    (ihU : ∀ y, sizeOf y < sizeOf (Expr.lit p) → Uniq env y) : Uniq env (.lit p : Expr) := by
  uniq_tac

set_option maxHeartbeats 0 in
theorem uniq_var {env : TypeEnv} {v : Var}
    (ihU : ∀ y, sizeOf y < sizeOf (Expr.var v : Expr) → Uniq env y) : Uniq env (.var v : Expr) := by
  uniq_tac

set_option maxHeartbeats 0 in
theorem uniq_ite {env : TypeEnv} {x₁ x₂ x₃ : Expr}
    (ihU : ∀ y, sizeOf y < sizeOf (Expr.ite x₁ x₂ x₃ : Expr) → Uniq env y) : Uniq env (.ite x₁ x₂ x₃ : Expr) := by
  uniq_tac

set_option maxHeartbeats 0 in
theorem uniq_and {env : TypeEnv} {x₁ x₂ : Expr}
    (ihU : ∀ y, sizeOf y < sizeOf (Expr.and x₁ x₂ : Expr) → Uniq env y) : Uniq env (.and x₁ x₂ : Expr) := by
  uniq_tac

set_option maxHeartbeats 0 in
theorem uniq_or {env : TypeEnv} {x₁ x₂ : Expr}
    (ihU : ∀ y, sizeOf y < sizeOf (Expr.or x₁ x₂ : Expr) → Uniq env y) : Uniq env (.or x₁ x₂ : Expr) := by
  uniq_tac

set_option maxHeartbeats 0 in
theorem uniq_unaryApp {env : TypeEnv} {op : UnaryOp} {x₁ : Expr}
    (ihU : ∀ y, sizeOf y < sizeOf (Expr.unaryApp op x₁ : Expr) → Uniq env y) : Uniq env (.unaryApp op x₁ : Expr) := by
  uniq_tac

set_option maxHeartbeats 0 in
theorem uniq_binaryApp_eq {env : TypeEnv} {x₁ x₂ : Expr}
    (ihU : ∀ y, sizeOf y < sizeOf (Expr.binaryApp .eq x₁ x₂) → Uniq env y) :
    Uniq env (.binaryApp .eq x₁ x₂) := by
  uniq_tac

set_option maxHeartbeats 0 in
theorem uniq_binaryApp_mem {env : TypeEnv} {x₁ x₂ : Expr}
    (ihU : ∀ y, sizeOf y < sizeOf (Expr.binaryApp .mem x₁ x₂) → Uniq env y) :
    Uniq env (.binaryApp .mem x₁ x₂) := by
  uniq_tac

set_option maxHeartbeats 0 in
theorem uniq_binaryApp_hasTag {env : TypeEnv} {x₁ x₂ : Expr}
    (ihU : ∀ y, sizeOf y < sizeOf (Expr.binaryApp .hasTag x₁ x₂) → Uniq env y) :
    Uniq env (.binaryApp .hasTag x₁ x₂) := by
  uniq_tac

set_option maxHeartbeats 0 in
theorem uniq_binaryApp_getTag {env : TypeEnv} {x₁ x₂ : Expr}
    (ihU : ∀ y, sizeOf y < sizeOf (Expr.binaryApp .getTag x₁ x₂) → Uniq env y) :
    Uniq env (.binaryApp .getTag x₁ x₂) := by
  uniq_tac

set_option maxHeartbeats 0 in
theorem uniq_binaryApp_less {env : TypeEnv} {x₁ x₂ : Expr}
    (ihU : ∀ y, sizeOf y < sizeOf (Expr.binaryApp .less x₁ x₂) → Uniq env y) :
    Uniq env (.binaryApp .less x₁ x₂) := by
  uniq_tac

set_option maxHeartbeats 0 in
theorem uniq_binaryApp_lessEq {env : TypeEnv} {x₁ x₂ : Expr}
    (ihU : ∀ y, sizeOf y < sizeOf (Expr.binaryApp .lessEq x₁ x₂) → Uniq env y) :
    Uniq env (.binaryApp .lessEq x₁ x₂) := by
  uniq_tac

set_option maxHeartbeats 0 in
theorem uniq_binaryApp_add {env : TypeEnv} {x₁ x₂ : Expr}
    (ihU : ∀ y, sizeOf y < sizeOf (Expr.binaryApp .add x₁ x₂) → Uniq env y) :
    Uniq env (.binaryApp .add x₁ x₂) := by
  uniq_tac

set_option maxHeartbeats 0 in
theorem uniq_binaryApp_sub {env : TypeEnv} {x₁ x₂ : Expr}
    (ihU : ∀ y, sizeOf y < sizeOf (Expr.binaryApp .sub x₁ x₂) → Uniq env y) :
    Uniq env (.binaryApp .sub x₁ x₂) := by
  uniq_tac

set_option maxHeartbeats 0 in
theorem uniq_binaryApp_mul {env : TypeEnv} {x₁ x₂ : Expr}
    (ihU : ∀ y, sizeOf y < sizeOf (Expr.binaryApp .mul x₁ x₂) → Uniq env y) :
    Uniq env (.binaryApp .mul x₁ x₂) := by
  uniq_tac

set_option maxHeartbeats 0 in
theorem uniq_binaryApp_contains {env : TypeEnv} {x₁ x₂ : Expr}
    (ihU : ∀ y, sizeOf y < sizeOf (Expr.binaryApp .contains x₁ x₂) → Uniq env y) :
    Uniq env (.binaryApp .contains x₁ x₂) := by
  uniq_tac

set_option maxHeartbeats 0 in
theorem uniq_binaryApp_containsAll {env : TypeEnv} {x₁ x₂ : Expr}
    (ihU : ∀ y, sizeOf y < sizeOf (Expr.binaryApp .containsAll x₁ x₂) → Uniq env y) :
    Uniq env (.binaryApp .containsAll x₁ x₂) := by
  uniq_tac

set_option maxHeartbeats 0 in
theorem uniq_binaryApp_containsAny {env : TypeEnv} {x₁ x₂ : Expr}
    (ihU : ∀ y, sizeOf y < sizeOf (Expr.binaryApp .containsAny x₁ x₂) → Uniq env y) :
    Uniq env (.binaryApp .containsAny x₁ x₂) := by
  uniq_tac

theorem uniq_binaryApp {env : TypeEnv} {op : BinaryOp} {x₁ x₂ : Expr}
    (ihU : ∀ y, sizeOf y < sizeOf (Expr.binaryApp op x₁ x₂ : Expr) → Uniq env y) :
    Uniq env (.binaryApp op x₁ x₂ : Expr) := by
  cases op
  · exact uniq_binaryApp_eq ihU
  · exact uniq_binaryApp_mem ihU
  · exact uniq_binaryApp_hasTag ihU
  · exact uniq_binaryApp_getTag ihU
  · exact uniq_binaryApp_less ihU
  · exact uniq_binaryApp_lessEq ihU
  · exact uniq_binaryApp_add ihU
  · exact uniq_binaryApp_sub ihU
  · exact uniq_binaryApp_mul ihU
  · exact uniq_binaryApp_contains ihU
  · exact uniq_binaryApp_containsAll ihU
  · exact uniq_binaryApp_containsAny ihU


set_option maxHeartbeats 0 in
theorem uniq_getAttr {env : TypeEnv} {x₁ : Expr} {a : Attr}
    (ihU : ∀ y, sizeOf y < sizeOf (Expr.getAttr x₁ a : Expr) → Uniq env y) : Uniq env (.getAttr x₁ a : Expr) := by
  uniq_tac

set_option maxHeartbeats 0 in
theorem uniq_hasAttr {env : TypeEnv} {x₁ : Expr} {a : Attr}
    (ihU : ∀ y, sizeOf y < sizeOf (Expr.hasAttr x₁ a : Expr) → Uniq env y) : Uniq env (.hasAttr x₁ a : Expr) := by
  uniq_tac

set_option maxHeartbeats 0 in
theorem uniq_extHasAttr {env : TypeEnv} {x₁ : Expr} {a : Attr} {as : List Attr}
    (ihU : ∀ y, sizeOf y < sizeOf (Expr.extHasAttr x₁ a as : Expr) → Uniq env y) : Uniq env (.extHasAttr x₁ a as : Expr) := by
  uniq_tac

set_option maxHeartbeats 0 in
theorem uniq_set {env : TypeEnv} {xs : List Expr}
    (ihU : ∀ y, sizeOf y < sizeOf (Expr.set xs : Expr) → Uniq env y) : Uniq env (.set xs : Expr) := by
  uniq_tac

set_option maxHeartbeats 0 in
theorem uniq_record {env : TypeEnv} {axs : List (Attr × Expr)}
    (ihU : ∀ y, sizeOf y < sizeOf (Expr.record axs : Expr) → Uniq env y) : Uniq env (.record axs : Expr) := by
  uniq_tac

set_option maxHeartbeats 0 in
theorem uniq_call {env : TypeEnv} {f : ExtFun} {xs : List Expr}
    (ihU : ∀ y, sizeOf y < sizeOf (Expr.call f xs : Expr) → Uniq env y) : Uniq env (.call f xs : Expr) := by
  uniq_tac

theorem uniq_aux {env : TypeEnv} : ∀ n x, sizeOf x < n → Uniq env x := by
  intro n
  induction n with
  | zero => intro x hx; omega
  | succ n ihn =>
    intro x hx
    have ihU : ∀ y, sizeOf y < sizeOf x → Uniq env y := fun y hy => ihn y (by omega)
    intro _ _ _ _ _ _ _ _ _ h₁ h₂
    cases x
    · exact uniq_lit ihU h₁ h₂
    · exact uniq_var ihU h₁ h₂
    · exact uniq_ite ihU h₁ h₂
    · exact uniq_and ihU h₁ h₂
    · exact uniq_or ihU h₁ h₂
    · exact uniq_unaryApp ihU h₁ h₂
    · exact uniq_binaryApp ihU h₁ h₂
    · exact uniq_getAttr ihU h₁ h₂
    · exact uniq_hasAttr ihU h₁ h₂
    · exact uniq_extHasAttr ihU h₁ h₂
    · exact uniq_set ihU h₁ h₂
    · exact uniq_record ihU h₁ h₂
    · exact uniq_call ihU h₁ h₂

/-- Uniqueness, with equal output capabilities. -/
theorem hasType_unique {d₁ d₂ : EntityCheck} {s₁ s₂ : SyntaxCheck} {x : Expr} {c : TCaps}
    {env : TypeEnv} {ty₁ ty₂ : CedarType} {c₁ c₂ : TCaps} :
    HasType d₁ s₁ x c env ty₁ c₁ → HasType d₂ s₂ x c env ty₂ c₂ → ty₁ = ty₂ ∧ c₁ = c₂ :=
  fun h₁ h₂ => by cases uniq_aux _ x (Nat.lt_succ_self _) h₁ h₂; exact ⟨rfl, rfl⟩

/-- The functional dependency of `HasType`: the type and the output capabilities are determined by
    the expression, the input capabilities and the environment, whatever the flags. -/
@[specimen_fundep] theorem hasType_ty_unique {d₁ d₂ : EntityCheck} {s₁ s₂ : SyntaxCheck} {x : Expr} {c : TCaps}
    {env : TypeEnv} {ty₁ ty₂ : CedarType} {c₁ c₂ : TCaps} :
    HasType d₁ s₁ x c env ty₁ c₁ → HasType d₂ s₂ x c env ty₂ c₂ → ty₁ = ty₂ ∧ TCapsEquiv c₁ c₂ :=
  fun h₁ h₂ => by
    obtain ⟨rfl, rfl⟩ := hasType_unique h₁ h₂
    exact ⟨rfl, ⟨fun _ => Iff.rfl⟩⟩

end Cedar.Validation.Relational.Fundep

#print axioms Cedar.Validation.Relational.Fundep.hasType_ty_unique
#print axioms Cedar.Validation.Relational.Fundep.hasType_unique
#print axioms Cedar.Validation.Relational.Fundep.capMerge_unique
