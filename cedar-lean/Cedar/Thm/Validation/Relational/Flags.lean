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

public import Cedar.Thm.Validation.Relational.TypingSoundness
import Batteries.Data.List.Lemmas
import all Cedar.Data.List
import all Cedar.Data.Map
import all Cedar.Data.Set
import all Cedar.Spec.Value
import all Cedar.Validation.Typechecker
import all Cedar.Validation.TypedExpr
import all Cedar.Validation.Types
import all Cedar.Validation.Validator

/-! # The strictness flags of `HasType`

`HasType` is monotone in both flags (`HasType.mono`); strict typing (`⊢ˢ`) guarantees the syntactic
conditions (`HasType.strict_syntax`), and conversely (`HasType.strengthen`). -/

@[expose] public section

namespace Cedar.Validation.Relational

open Cedar.Spec Cedar.Data Cedar.Validation

/-! ## The flag-indexed helpers -/

theorem IsTargetOf.mono {b b' : EntityCheck} {env : TypeEnv} {T : EntityType}
    (hb : b' = .declared → b = .declared) (h : IsTargetOf b env T) : IsTargetOf b' env T := by
  cases h with
  | strict _ _ _ hv => exact .strict _ _ _ hv
  | lax =>
    cases b' with
    | unchecked => exact .lax _ _
    | declared => nomatch hb rfl

theorem DeclIf.mono {b b' : EntityCheck} {ets : EntitySchema} {acts : ActionSchema} {x : Expr}
    (hb : b' = .declared → b = .declared) (h : DeclIf b ets acts x) : DeclIf b' ets acts x := by
  cases h with
  | yes _ _ _ _ hd => exact .yes _ _ _ _ hd
  | no =>
    cases b' with
    | unchecked => exact .no _ _ _
    | declared => nomatch hb rfl

theorem ExtHasIf.mono {b b' : SyntaxCheck} {a : Attr} {as : List Attr}
    (hb : b' = .parsed → b = .parsed) (h : ExtHasIf b a as) : ExtHasIf b' a as := by
  cases h with
  | yes _ _ _ hp => exact .yes _ _ _ hp
  | no =>
    cases b' with
    | any => exact .no _ _
    | parsed => nomatch hb rfl

theorem DistinctKeysIf.mono {b b' : SyntaxCheck} {axs : List (Attr × Expr)}
    (hb : b' = .parsed → b = .parsed) (h : DistinctKeysIf b axs) : DistinctKeysIf b' axs := by
  cases h with
  | yes => exact .yes _ _ ‹_›
  | no =>
    cases b' with
    | any => exact .no _
    | parsed => nomatch hb rfl

theorem CallArgsIf.mono {b b' : SyntaxCheck} {f : ExtFun} {xs : List Expr}
    (hb : b' = .parsed → b = .parsed) (h : CallArgsIf b f xs) : CallArgsIf b' f xs := by
  cases h with
  | yes => exact .yes _ _ _ ‹_›
  | no =>
    cases b' with
    | any => exact .no _ _
    | parsed => nomatch hb rfl

theorem CallArgsIf.parsed {f : ExtFun} {xs : List Expr} (h : CallArgsIf .parsed f xs) :
    CallArgsParsed f xs := by
  cases h; assumption

theorem DistinctKeysIf.distinctKeys {axs : List (Attr × Expr)} (h : DistinctKeysIf .parsed axs) :
    DistinctKeys axs := by
  cases h; assumption

theorem IdentIf.mono {b b' : SyntaxCheck} {a : Attr}
    (hb : b' = .parsed → b = .parsed) (h : IdentIf b a) : IdentIf b' a := by
  cases h with
  | parsed _ hi =>
    cases b' with
    | any => exact .any _
    | parsed => exact .parsed _ hi
  | any =>
    cases b' with
    | any => exact .any _
    | parsed => nomatch hb rfl

theorem IdentsIf.mono {b b' : SyntaxCheck} {as : List Attr}
    (hb : b' = .parsed → b = .parsed) (h : IdentsIf b as) : IdentsIf b' as := by
  induction h with
  | nil => exact .nil _
  | cons => rename_i hi _ ih; exact .cons _ _ _ (hi.mono hb) ih

theorem PathKey.mono {b b' : SyntaxCheck} {env : TypeEnv} {ty : CedarType} {a : Attr}
    (hb : b' = .parsed → b = .parsed) (h : PathKey b env ty a) : PathKey b' env ty a := by
  cases h with
  | record => rename_i hmc hi; have := hi.mono hb; constructor <;> assumption
  | entity => rename_i hma hmc hi; have := hi.mono hb; constructor <;> assumption

theorem PathKeyNext.mono {b b' : SyntaxCheck} {env : TypeEnv} {ty : CedarType} {a : Attr}
    (hb : b' = .parsed → b = .parsed) (h : PathKeyNext b env ty a) : PathKeyNext b' env ty a := by
  cases h with
  | record => rename_i hmc hq hp hi; have := hi.mono hb; constructor <;> assumption
  | entity => rename_i hma hmc hq hp hi; have := hi.mono hb; constructor <;> assumption

theorem RequestVarStep.mono {syn syn' : SyntaxCheck} {env : TypeEnv} {v : Var} {ty : CedarType}
    {a : Attr} {ty' : CedarType} (hs : syn' = .parsed → syn = .parsed)
    (h : RequestVarStep syn env v ty a ty') : RequestVarStep syn' env v ty a ty' := by
  cases h
  rename_i hv hn ha hk
  have := hn.mono hs; have := hk.mono hs
  constructor <;> assumption

theorem EntityTypeStep.mono {syn syn' : SyntaxCheck} {env : TypeEnv} {ety : EntityType}
    {a : Attr} {ty' : CedarType} (hs : syn' = .parsed → syn = .parsed)
    (h : EntityTypeStep syn env ety a ty') : EntityTypeStep syn' env ety a ty' := by
  cases h
  rename_i hma hn hk ha
  have := hn.mono hs; have := hk.mono hs
  constructor <;> assumption

theorem HasPathNames.mono_aux {syn b₀ : SyntaxCheck} {env : TypeEnv} {ty : CedarType} {a : Attr}
    {as : List Attr} {found : Bool} (h : HasPathNames syn b₀ env ty a as found) :
    ∀ {syn' b₀'}, (syn' = .parsed → syn = .parsed) → (b₀' = .parsed → b₀ = .parsed) →
      HasPathNames syn' b₀' env ty a as found := by
  induction h with
  | lastDeclared =>
    rename_i hk
    exact fun _ hb => by have := hk.mono hb; exact .lastDeclared _ _ _ _ _ this
  | lastUndeclared =>
    rename_i hp hi
    exact fun _ hb => by have := hi.mono hb; apply HasPathNames.lastUndeclared <;> assumption
  | firstUndeclared =>
    rename_i hp hi his
    exact fun hs _ => by
      have := hi.mono hs; have := his.mono hs; apply HasPathNames.firstUndeclared <;> assumption
  | throughAttr =>
    rename_i hn hat _ ih
    exact fun hs _ => by
      have := hn.mono hs; have := ih hs hs; apply HasPathNames.throughAttr <;> assumption

theorem ExtHasAttrChain.mono_aux {syn b₀ : SyntaxCheck} {env : TypeEnv} {ty : CedarType} {x : Expr}
    {a : Attr} {as : List Attr} {c : TCaps} {b : BoolType} {cout : TCaps}
    (h : ExtHasAttrChain syn b₀ env ty x a as c b cout) :
    ∀ {syn' b₀'}, (syn' = .parsed → syn = .parsed) → (b₀' = .parsed → b₀ = .parsed) →
      ExtHasAttrChain syn' b₀' env ty x a as c b cout := by
  induction h with
  | lastFound =>
    rename_i hk hh
    exact fun _ hb => by have := hk.mono hb; apply ExtHasAttrChain.lastFound <;> assumption
  | lastAbsent =>
    rename_i hi hh
    exact fun _ hb => by have := hi.mono hb; apply ExtHasAttrChain.lastAbsent <;> assumption
  | absent =>
    rename_i hi hh his
    exact fun hs _ => by
      have := hi.mono hs; have := his.mono hs; apply ExtHasAttrChain.absent <;> assumption
  | restFf =>
    rename_i hk hh hnf hm hga _ ih
    exact fun hs _ => by
      have := hk.mono hs; have := ih hs hs; apply ExtHasAttrChain.restFf <;> assumption
  | restTt =>
    rename_i hk hh hnf hm hga _ hm₂ ih
    exact fun hs _ => by
      have := hk.mono hs; have := ih hs hs; apply ExtHasAttrChain.restTt <;> assumption
  | restAnyBool =>
    rename_i hk hh hnf hm hga _ hm₂ ih
    exact fun hs _ => by
      have := hk.mono hs; have := ih hs hs; apply ExtHasAttrChain.restAnyBool <;> assumption

theorem HasPathNames.mono {syn syn' b₀ b₀' : SyntaxCheck} {env : TypeEnv} {ty : CedarType}
    {a : Attr} {as : List Attr} {found : Bool} (hs : syn' = .parsed → syn = .parsed)
    (hb : b₀' = .parsed → b₀ = .parsed) (h : HasPathNames syn b₀ env ty a as found) :
    HasPathNames syn' b₀' env ty a as found :=
  h.mono_aux hs hb

theorem ExtHasAttrChain.mono {syn syn' b₀ b₀' : SyntaxCheck} {env : TypeEnv} {ty : CedarType}
    {x : Expr} {a : Attr} {as : List Attr} {c : TCaps} {b : BoolType} {cout : TCaps}
    (hs : syn' = .parsed → syn = .parsed) (hb : b₀' = .parsed → b₀ = .parsed)
    (h : ExtHasAttrChain syn b₀ env ty x a as c b cout) :
    ExtHasAttrChain syn' b₀' env ty x a as c b cout :=
  h.mono_aux hs hb

theorem DeadOperand.mono {decl decl' : EntityCheck} {syn syn' : SyntaxCheck} {env : TypeEnv}
    {x : Expr} (hd : decl' = .declared → decl = .declared) (hs : syn' = .parsed → syn = .parsed)
    (h : DeadOperand decl syn env x) : DeadOperand decl' syn' env x := by
  induction h using DeadOperand.rec
    (motive_2 := fun xs _ => DeadOperandList decl' syn' env xs)
    (motive_3 := fun axs _ => DeadOperandFields decl' syn' env axs) with
  | lit _ hl => exact .lit _ _ (hl.mono hd)
  | is _ _ ht _ ih => exact .is _ _ _ (ht.mono hd) ih
  | extHasAttr _ _ _ he _ ih => exact .extHasAttr _ _ _ _ (he.mono hs) ih
  | record _ hk _ ih => exact .record _ _ (hk.mono hs) ih
  | call _ _ hc _ ih => exact .call _ _ _ (hc.mono hs) ih
  | _ => intros; constructor <;> assumption

theorem IsTargetOf.validEntityType {env : TypeEnv} {T : EntityType}
    (h : IsTargetOf .declared env T) : ValidEntityType T env.ets env.acts := by
  cases h with
  | strict _ _ _ hv => exact hv

theorem DeclIf.entitiesDeclared {ets : EntitySchema} {acts : ActionSchema} {x : Expr}
    (h : DeclIf .declared ets acts x) : EntitiesDeclared ets acts x := by
  cases h with
  | yes _ _ _ _ hd => exact hd

theorem ExtHasIf.parsed {a : Attr} {as : List Attr} (h : ExtHasIf .parsed a as) :
    ExtHasParsed a as := by
  cases h with
  | yes _ _ _ hp => exact hp

/-! ## Monotonicity -/

/-- Lax checking (`.any`) never requires the parser's image. -/
theorem SyntaxCheck.any_ne_parsed (b : SyntaxCheck) : SyntaxCheck.any = .parsed → b = .parsed :=
  fun h => nomatch h

open Lean Meta Elab Tactic in
/-- Closes a premise of a rebuilt rule: by a hypothesis (an induction hypothesis, or a side
    condition of the original rule), by one of the given lemmas or a hypothesis that is an
    implication, applied with its premises closed in turn (to a bounded depth), or by
    constructors. No search beyond that. -/
private meta partial def rebuildClose (ls : Array Term) (ihs : Array FVarId) (p : MVarId)
    (depth : Nat) : TacticM Bool := do
  if (← p.isAssigned) || (← p.assumptionCore) then return true
  if depth == 0 then return false
  let tryApply (mk : TacticM Lean.Expr) : TacticM Bool := do
    let s ← saveState
    try
      let e ← mk
      for p' in (← p.apply e { newGoals := .nonDependentOnly }).reverse do
        unless ← rebuildClose ls ihs p' (depth - 1) do throwError ""
      return true
    catch _ => s.restore; return false
  for l in ls do
    if ← tryApply (elabTermForApply l true) then return true
  for h in ihs do
    if ← tryApply (pure (mkFVar h)) then return true
  -- constructors, for the syntactic side conditions on a rebuilt subexpression
  let s ← saveState
  try
    for p' in (← p.constructor).reverse do
      unless ← rebuildClose ls ihs p' (depth - 1) do throwError ""
    return true
  catch _ => s.restore; return false

open Lean Meta Elab Tactic in
/-- Rebuilds a derivation by the rule the induction case is named after: the goal `I …` (for one
    of the inductives `I` of the typing relation) is refined by `I.r`, and its premises are closed
    last first (`rebuildClose`), as the typings of the operands fix the variables of the side
    conditions. -/
local elab "rebuild_rule" "[" ls:term,* "]" : tactic => withMainContext do
  let g ← getMainGoal
  let some I := (← instantiateMVars (← g.getType)).getAppFn.constName?
    | throwError "rebuild_rule: the goal is not an application of an inductive"
  let rule ← mkConstWithFreshMVarLevels (I ++ (← g.getTag).getRoot)
  let ihs ← (← getLCtx).getFVarIds.filterM fun h => do
    let d ← h.getDecl
    return !d.isImplementationDetail && (← whnfR d.type).isForall
  for p in (← g.apply rule { newGoals := .nonDependentOnly }).reverse do
    unless ← rebuildClose ls.getElems ihs p 4 do
      throwError "rebuild_rule: cannot close premise{indentExpr (← p.getType)}"
  replaceMainGoal []

/-- A record literal's typing is for any flag at most as strict as the one it was typed at. -/
theorem RecordTypeOf.flag {decl : EntityCheck} {syn b b' : SyntaxCheck}
    {axs : List (Attr × Expr)} {c : TCaps} {env : TypeEnv} {rty : RecordType}
    (hb : b' = .parsed → b = .parsed) (h : RecordTypeOf decl syn b axs c env rty) :
    RecordTypeOf decl syn b' axs c env rty := by
  cases h with
  | sorted => rename_i hsort ho; exact .sorted _ _ _ _ _ _ hsort ho
  | lax =>
    rename_i hf
    cases b' with
    | any => exact .lax _ _ _ _ hf
    | parsed => nomatch hb rfl

/-- **Monotonicity of `HasType` in its flags.** A derivation remains one when either flag is
    relaxed, to `.unchecked` or `.any`. -/
theorem HasType.mono {decl decl' : EntityCheck} {syn syn' : SyntaxCheck}
    (hd : decl' = .declared → decl = .declared) (hs : syn' = .parsed → syn = .parsed)
    {x : Expr} {c : TCaps} {env : TypeEnv} {ty : CedarType} {cout : TCaps}
    (h : HasType decl syn x c env ty cout) : HasType decl' syn' x c env ty cout := by
  induction h using HasType.rec
    (motive_2 := fun xs c env tys _ => HasTypeList decl' syn' xs c env tys)
    (motive_3 := fun lb axs c env atys _ => HasTypeRecord decl' syn' lb axs c env atys)
    (motive_4 := fun f args c env t _ => HasTypeExtCall decl' syn' f args c env t)
    (motive_5 := fun b axs c env rty _ => RecordTypeOf decl' syn' b axs c env rty)
    (motive_6 := fun axs c env atys _ => HasTypeFields decl' syn' axs c env atys)
    (motive_7 := fun x c env ty fs cout _ => PathBase decl' syn' x c env ty fs cout)
    (motive_8 := fun x c env ty fs cout _ => ReachExpr decl' syn' x c env ty fs cout)
    (motive_9 := fun lb axs c env ty atys _ => ReachFields decl' syn' lb axs c env ty atys)
    (motive_10 := fun x c env ty a as found _ => HasPathStart decl' syn' x c env ty a as found)
    (motive_11 := fun h hty x c env ty _ => UsesHole decl' syn' h hty x c env ty)
    with
  -- Every other rule: the same rule, with each premise replaced by its induction hypothesis, or
  -- relaxed by `mono` if it mentions a flag.
  | _ =>
    all_goals
      intros
      rebuild_rule [IsTargetOf.mono hd, DeadOperand.mono hd hs, ExtHasIf.mono hs,
        ExtHasAttrChain.mono hs (SyntaxCheck.any_ne_parsed .any), RequestVarStep.mono hs,
        EntityTypeStep.mono hs, HasPathNames.mono hs hs,
        HasPathNames.mono hs (SyntaxCheck.any_ne_parsed .any), RecordTypeOf.flag hs]

/-- A derivation with any flags is one of `⊢ˡ`, i.e. of `typeOf`. -/
theorem HasType.weaken {decl : EntityCheck} {syn : SyntaxCheck} {x : Expr} {c : TCaps}
    {env : TypeEnv} {ty : CedarType} {cout : TCaps} (h : HasType decl syn x c env ty cout) :
    HasType .unchecked .any x c env ty cout :=
  HasType.mono (decl' := .unchecked) (syn' := .any) (fun h => nomatch h) (fun h => nomatch h) h

/-! ## The syntactic conditions -/

theorem DeadOperand.entitiesDeclared {syn : SyntaxCheck} {env : TypeEnv} {x : Expr}
    (h : DeadOperand .declared syn env x) : EntitiesDeclared env.ets env.acts x := by
  induction h using DeadOperand.rec
    (motive_2 := fun xs _ => EntitiesDeclaredList env.ets env.acts xs)
    (motive_3 := fun axs _ => EntitiesDeclaredRecord env.ets env.acts axs) with
  | lit _ hl => exact hl.entitiesDeclared
  | is _ _ ht _ ih => exact .is _ _ _ _ ht.validEntityType ih
  | _ => intros; constructor <;> assumption

theorem DeadOperand.parserImage {decl : EntityCheck} {env : TypeEnv} {x : Expr}
    (h : DeadOperand decl .parsed env x) : ParserImage x := by
  induction h using DeadOperand.rec
    (motive_2 := fun xs _ => ParserImageList xs)
    (motive_3 := fun axs _ => ParserImageFields axs) with
  | extHasAttr _ _ _ he _ ih => exact .extHasAttr _ _ _ he.parsed ih
  | record _ hk _ ih => exact .record _ hk.distinctKeys ih
  | call _ _ hc _ ih => exact .call _ _ hc.parsed ih
  | _ => intros; constructor <;> assumption

/-- The condition on a subexpression, from the same condition on the expression. -/
local macro "sub% " h:term:max : term => `(fun hh => by cases $h hh; assumption)

set_option hygiene false in
/-- The recursive call on a subexpression (or list of them), passing down the conditions `hd`
    and `hp` on the expression. -/
local macro "rec% " x:term:max : term => `(.of $x (sub% hd) (sub% hp))

mutual
/-- A skipped operand is any expression meeting the conditions its flags select. -/
theorem DeadOperand.of {decl : EntityCheck} {syn : SyntaxCheck} {env : TypeEnv} :
    ∀ (x : Expr), (decl = .declared → EntitiesDeclared env.ets env.acts x) →
      (syn = .parsed → ParserImage x) → DeadOperand decl syn env x
  | .lit p, hd, _ => .lit _ _ (by cases decl with
      | declared => exact .yes _ _ _ _ (hd rfl)
      | unchecked => exact .no _ _ _)
  | .var v, _, _ => .var _ _
  | .ite a b c, hd, hp => .ite _ _ _ _ (rec% a) (rec% b) (rec% c)
  | .and a b, hd, hp => .and _ _ _ (rec% a) (rec% b)
  | .or a b, hd, hp => .or _ _ _ (rec% a) (rec% b)
  | .unaryApp (.is ety) a, hd, hp => .is _ _ _
      (by cases decl with
        | declared => cases hd rfl; exact .strict _ _ _ ‹_›
        | unchecked => exact .lax _ _)
      (rec% a)
  | .unaryApp .not a, hd, hp => .not _ _ (rec% a)
  | .unaryApp .neg a, hd, hp => .neg _ _ (rec% a)
  | .unaryApp .isEmpty a, hd, hp => .isEmpty _ _ (rec% a)
  | .unaryApp (.like _) a, hd, hp => .like _ _ _ (rec% a)
  | .binaryApp _ a b, hd, hp => .binaryApp _ _ _ _ (rec% a) (rec% b)
  | .getAttr a _, hd, hp => .getAttr _ _ _ (rec% a)
  | .hasAttr a _, hd, hp => .hasAttr _ _ _ (rec% a)
  | .extHasAttr a _ _, hd, hp => .extHasAttr _ _ _ _
      (by cases syn with
        | parsed => cases hp rfl; exact .yes _ _ _ ‹_›
        | any => exact .no _ _)
      (rec% a)
  | .set xs, hd, hp => .set _ _ (rec% xs)
  | .record axs, hd, hp => .record _ _
      (by cases syn with
        | parsed => cases hp rfl; exact .yes _ _ ‹_›
        | any => exact .no _)
      (rec% axs)
  | .call _ xs, hd, hp => .call _ _ _
      (by cases syn with
        | parsed => cases hp rfl; exact .yes _ _ _ ‹_›
        | any => exact .no _ _)
      (rec% xs)

theorem DeadOperandList.of {decl : EntityCheck} {syn : SyntaxCheck} {env : TypeEnv} :
    ∀ (xs : List Expr), (decl = .declared → EntitiesDeclaredList env.ets env.acts xs) →
      (syn = .parsed → ParserImageList xs) → DeadOperandList decl syn env xs
  | [], _, _ => .nil _
  | x :: xs, hd, hp => .cons _ _ _ (rec% x) (rec% xs)

theorem DeadOperandFields.of {decl : EntityCheck} {syn : SyntaxCheck} {env : TypeEnv} :
    ∀ (axs : List (Attr × Expr)), (decl = .declared → EntitiesDeclaredRecord env.ets env.acts axs) →
      (syn = .parsed → ParserImageFields axs) → DeadOperandFields decl syn env axs
  | [], _, _ => .nil _
  | (_, x) :: axs, hd, hp => .cons _ _ _ _ (rec% x) (rec% axs)
end

/-- **`DeadOperand` means what it did.** A skipped operand is exactly an expression with declared
    entities when `decl = .declared` and in the parser's image when `syn = .parsed`. -/
theorem deadOperand_iff {decl : EntityCheck} {syn : SyntaxCheck} {env : TypeEnv} {x : Expr} :
    DeadOperand decl syn env x ↔
      (decl = .declared → EntitiesDeclared env.ets env.acts x) ∧ (syn = .parsed → ParserImage x) :=
  ⟨fun h => ⟨fun hd => by subst hd; exact h.entitiesDeclared,
             fun hs => by subst hs; exact h.parserImage⟩,
   fun ⟨hd, hp⟩ => DeadOperand.of x hd hp⟩

/-- With `.unchecked` and `.any`, any expression is an acceptable skipped operand. -/
theorem DeadOperand.lax (env : TypeEnv) (x : Expr) : DeadOperand .unchecked .any env x :=
  DeadOperand.of x (fun h => nomatch h) (fun h => nomatch h)

theorem mapNotContainsKey_mk_iff {α β : Type} [DecidableEq α] {k : α} :
    ∀ {l : List (α × β)}, MapNotContainsKey k (Map.mk l) ↔ k ∉ l.map Prod.fst
  | [] => ⟨fun _ h => (nomatch h), fun _ => .empty k⟩
  | (k', v') :: l => by
    rw [List.map_cons, List.mem_cons, not_or, ← mapNotContainsKey_mk_iff]
    constructor
    · intro h; cases h; exact ⟨‹_›, ‹_›⟩
    · rintro ⟨hne, hr⟩; exact .skip _ _ _ _ hne hr

theorem distinctKeys_iff : ∀ {axs : List (Attr × Expr)}, DistinctKeys axs ↔ (axs.map Prod.fst).Nodup
  | [] => ⟨fun _ => .nil, fun _ => .nil⟩
  | (a, x) :: axs => by
    rw [List.map_cons, List.nodup_cons, ← mapNotContainsKey_mk_iff (β := Expr), ← distinctKeys_iff]
    constructor
    · intro h; cases h; exact ⟨‹_›, ‹_›⟩
    · rintro ⟨hn, hd⟩; exact .cons _ _ _ hn hd

theorem idents_iff : ∀ {as : List Attr}, Idents as ↔ as.all isCedarIdent = true
  | [] => ⟨fun _ => rfl, fun _ => .nil⟩
  | a :: as => by
    rw [List.all_cons, Bool.and_eq_true, ← idents_iff]
    constructor
    · intro h; cases h; exact ⟨‹_›, ‹_›⟩
    · rintro ⟨ha, hs⟩; exact .cons _ _ ha hs

theorem extHasParsed_iff {a : Attr} {as : List Attr} :
    ExtHasParsed a as ↔ extHasAttrsParsed a as = true := by
  cases as with
  | nil => exact ⟨fun _ => rfl, fun _ => .single a⟩
  | cons a' as =>
    simp only [extHasAttrsParsed, List.isEmpty_cons, Bool.false_or, ← idents_iff]
    constructor
    · intro h; cases h; assumption
    · exact .path _ _ _

/-- Inserting a field only adds it. -/
theorem InsertSortedField.perm {ax : Attr × Expr} {axs axs' : List (Attr × Expr)}
    (h : InsertSortedField ax axs axs') : axs'.Perm (ax :: axs) := by
  induction h with
  | nil | here => exact .refl _
  | there a x a' x' _ _ _ _ ih => exact (ih.cons _).trans (.swap _ _ _)

/-- Sorting only rearranges the fields. -/
theorem SortsTo.perm {axs axs' : List (Attr × Expr)} (h : SortsTo axs axs') : axs'.Perm axs := by
  induction h with
  | nil => exact .refl _
  | cons ax _ _ _ _ hins ih => exact hins.perm.trans (ih.cons ax)

theorem nodup_keys_of_sortedBy {l : List (Attr × Expr)} (h : List.SortedBy Prod.fst l) :
    (l.map Prod.fst).Nodup :=
  sortedBy_map_nodup h

/-- A record literal that sorts (`SortsTo`) has distinct keys. -/
theorem SortsTo.nodup_keys {axs axs' : List (Attr × Expr)} (h : SortsTo axs axs') :
    (axs.map Prod.fst).Nodup := by
  have hsorted := sortsTo_canonicalize h ▸ List.canonicalize_sortedBy Prod.fst axs
  exact ((h.perm.map Prod.fst).nodup_iff).mp (nodup_keys_of_sortedBy hsorted)

theorem entitiesDeclaredRecord_iff {ets : EntitySchema} {acts : ActionSchema} :
    ∀ {axs : List (Attr × Expr)},
      EntitiesDeclaredRecord ets acts axs ↔ ∀ ax ∈ axs, EntitiesDeclared ets acts ax.2
  | [] => ⟨fun _ _ h => (nomatch h), fun _ => EntitiesDeclaredRecord.nil _ _⟩
  | (a, x) :: axs => by
    rw [List.forall_mem_cons, ← entitiesDeclaredRecord_iff]
    constructor
    · intro h; cases h; constructor <;> assumption
    · rintro ⟨hx, hr⟩; exact .cons _ _ _ _ _ hx hr

/-- A record literal that sorts has declared entities when its sorted form has. -/
theorem EntitiesDeclaredRecord.of_sortsTo {ets : EntitySchema} {acts : ActionSchema}
    {axs axs' : List (Attr × Expr)} (hsort : SortsTo axs axs')
    (h : EntitiesDeclaredRecord ets acts axs') : EntitiesDeclaredRecord ets acts axs :=
  entitiesDeclaredRecord_iff.mpr fun ax hax =>
    entitiesDeclaredRecord_iff.mp h ax (hsort.perm.mem_iff.mpr hax)

/-- A record literal that sorts has declared entities when it does. -/
theorem EntitiesDeclaredRecord.sortsTo {ets : EntitySchema} {acts : ActionSchema}
    {axs axs' : List (Attr × Expr)} (hsort : SortsTo axs axs')
    (h : EntitiesDeclaredRecord ets acts axs) : EntitiesDeclaredRecord ets acts axs' :=
  entitiesDeclaredRecord_iff.mpr fun ax hax =>
    entitiesDeclaredRecord_iff.mp h ax (hsort.perm.mem_iff.mp hax)

/-- **Declared entities.** A derivation with `decl = .declared` types only expressions whose
    entity literals are valid and whose `is` targets are declared (`checkEntities` succeeds):
    typed entity literals are valid by `litEntity`, `is` targets by `IsTargetOf .declared`, and
    skipped operands by `DeadOperand .declared`. -/
theorem HasType.entitiesDeclared {syn : SyntaxCheck} {x : Expr} {c : TCaps} {env : TypeEnv}
    {ty : CedarType} {cout : TCaps} (h : HasType .declared syn x c env ty cout) :
    EntitiesDeclared env.ets env.acts x := by
  induction h using HasType.rec
    (motive_2 := fun xs _ env _ _ => EntitiesDeclaredList env.ets env.acts xs)
    (motive_3 := fun _ axs _ env _ _ => EntitiesDeclaredRecord env.ets env.acts axs)
    (motive_4 := fun _ args _ env _ _ => EntitiesDeclaredList env.ets env.acts args)
    (motive_5 := fun _ axs _ env _ _ => EntitiesDeclaredRecord env.ets env.acts axs)
    (motive_6 := fun axs _ env _ _ => EntitiesDeclaredRecord env.ets env.acts axs)
    (motive_7 := fun x _ env _ _ _ _ => EntitiesDeclared env.ets env.acts x)
    (motive_8 := fun x _ env _ _ _ _ => EntitiesDeclared env.ets env.acts x)
    (motive_9 := fun _ axs _ env _ _ _ => EntitiesDeclaredRecord env.ets env.acts axs)
    (motive_10 := fun x _ env _ _ _ _ _ => EntitiesDeclared env.ets env.acts x)
    (motive_11 := fun h _ x _ env _ _ =>
      EntitiesDeclared env.ets env.acts h → EntitiesDeclared env.ets env.acts x)
    with
  | sorted _ _ _ _ _ _ hsort _ ih => exact .of_sortsTo hsort ih
  | _ =>
    intros
    repeat' (first
      | assumption
      | (apply DeadOperand.entitiesDeclared; assumption)
      | (apply IsTargetOf.validEntityType; assumption)
      | (apply EntitiesDeclaredRecord.of_sortsTo <;> assumption)
      | constructor
      | (refine ‹EntitiesDeclared _ _ _ → EntitiesDeclared _ _ _› ?_; assumption))

open Lean Meta Elab Tactic in
/-- Splits every hypothesis that is a conjunction. -/
local elab "split_ands" : tactic => do
  repeat do
    let some h ← withMainContext do
        (← getLCtx).findDeclM? fun d => do
          if d.isImplementationDetail then return none
          return if (← whnfR d.type).isAppOf ``And then some d.fvarId else none
      | break
    liftMetaTactic fun g => return (← g.cases h).toList.map (·.mvarId)

/-- A name that must be an identifier is one. -/
theorem IdentIf.parsed_ident {a : Attr} (h : IdentIf .parsed a) : isCedarIdent a = true := by
  cases h; assumption

/-- Names that must be identifiers are. -/
theorem IdentsIf.parsed_idents {as : List Attr} (h : IdentsIf .parsed as) : Idents as := by
  induction h with
  | nil => exact .nil
  | cons => rename_i hi _ ih; exact .cons _ _ hi.parsed_ident ih

/-- The names of a path under `.parsed` are identifiers, except possibly the only one. -/
theorem HasPathNames.idents {b₀ : SyntaxCheck} {env : TypeEnv} {ty : CedarType} {a : Attr}
    {as : List Attr} {found : Bool} (h : HasPathNames .parsed b₀ env ty a as found)
    (hb : as ≠ [] ∨ b₀ = .parsed) : Idents (a :: as) := by
  induction h with
  | lastDeclared =>
    rename_i hk
    cases hb with
    | inl h => exact absurd rfl h
    | inr h => subst h; cases hk with
      | record => rename_i hi; exact .cons _ _ hi.parsed_ident .nil
      | entity => rename_i hi; exact .cons _ _ hi.parsed_ident .nil
  | lastUndeclared =>
    rename_i _ hi
    cases hb with
    | inl h => exact absurd rfl h
    | inr h => subst h; exact .cons _ _ hi.parsed_ident .nil
  | firstUndeclared =>
    rename_i _ hi his
    exact .cons _ _ hi.parsed_ident his.parsed_idents
  | throughAttr =>
    rename_i hn _ _ ih
    cases hn with
    | record => rename_i hi; exact .cons _ _ hi.parsed_ident (ih (.inr rfl))
    | entity => rename_i hi; exact .cons _ _ hi.parsed_ident (ih (.inr rfl))

/-- The first name of a path step under `.parsed` is an identifier. -/
theorem PathKeyNext.parsed_ident {env : TypeEnv} {ty : CedarType} {a : Attr}
    (h : PathKeyNext .parsed env ty a) : isCedarIdent a = true := by
  cases h with
  | record => rename_i hi; exact hi.parsed_ident
  | entity => rename_i hi; exact hi.parsed_ident

/-- A path from a request variable has parsed names. -/
theorem ExtHasParsed.of_requestVarStep {env : TypeEnv} {v : Var} {ty ty' : CedarType} {a a' : Attr}
    {as : List Attr} {found : Bool} (hs : RequestVarStep .parsed env v ty a ty')
    (hn : HasPathNames .parsed .parsed env ty' a' as found) : ExtHasParsed a (a' :: as) := by
  cases hs with
  | mk => rename_i _ hk _ _; exact .path _ _ _ (.cons _ _ hk.parsed_ident (hn.idents (.inr rfl)))

/-- A path from an entity type has parsed names. -/
theorem ExtHasParsed.of_entityTypeStep {env : TypeEnv} {ety : EntityType} {ty' : CedarType}
    {a a' : Attr} {as : List Attr} {found : Bool} (hs : EntityTypeStep .parsed env ety a ty')
    (hn : HasPathNames .parsed .parsed env ty' a' as found) : ExtHasParsed a (a' :: as) := by
  cases hs with
  | mk => rename_i _ hk _ _; exact .path _ _ _ (.cons _ _ hk.parsed_ident (hn.idents (.inr rfl)))

/-- A path from any expression has parsed names. -/
theorem ExtHasParsed.of_names {env : TypeEnv} {ty : CedarType} {a : Attr} {as : List Attr}
    {found : Bool} (hn : HasPathNames .parsed .any env ty a as found) : ExtHasParsed a as := by
  cases as with
  | nil => exact .single _
  | cons a' as =>
    have := hn.idents (.inl (List.cons_ne_nil _ _))
    exact .path _ _ _ this

/-- A record literal that sorts has distinct keys. -/
theorem DistinctKeys.of_sortsTo {axs axs' : List (Attr × Expr)} (hsort : SortsTo axs axs') :
    DistinctKeys axs :=
  distinctKeys_iff.mpr hsort.nodup_keys

/-- A record literal that sorts is in the parser's image when its sorted form is. -/
theorem ParserImageFields.of_sortsTo {axs axs' : List (Attr × Expr)} (hsort : SortsTo axs axs')
    (h : ParserImageFields axs') : ParserImageFields axs :=
  parserImageFields_iff.mpr fun x hx =>
    parserImageFields_iff.mp h x ((hsort.perm.map Prod.snd).mem_iff.mpr hx)

/-- A record literal that sorts has a sorted form in the parser's image when it is. -/
theorem ParserImageFields.sortsTo {axs axs' : List (Attr × Expr)} (hsort : SortsTo axs axs')
    (h : ParserImageFields axs) : ParserImageFields axs' :=
  parserImageFields_iff.mpr fun x hx =>
    parserImageFields_iff.mp h x ((hsort.perm.map Prod.snd).mem_iff.mp hx)

/-- **The parser's image.** A derivation with `syn = .parsed` types only expressions in the
    image of the parser: typed record literals have distinct keys by `RecordTypeOf.sorted`,
    typed extended `has` paths are identifiers (`HasPathStart`), and skipped operands are covered
    by `DeadOperand`. -/
theorem HasType.parserImage {decl : EntityCheck} {x : Expr} {c : TCaps} {env : TypeEnv}
    {ty : CedarType} {cout : TCaps} (h : HasType decl .parsed x c env ty cout) :
    ParserImage x := by
  induction h using HasType.rec
    (motive_2 := fun xs _ _ _ _ => ParserImageList xs)
    (motive_3 := fun _ axs _ _ _ _ => ParserImageFields axs)
    (motive_4 := fun f args _ _ _ _ => CallArgsParsed f args ∧ ParserImageList args)
    (motive_5 := fun b axs _ _ _ _ => (b = .parsed → DistinctKeys axs) ∧ ParserImageFields axs)
    (motive_6 := fun axs _ _ _ _ => ParserImageFields axs)
    (motive_7 := fun x _ _ _ _ _ _ => ParserImage x)
    (motive_8 := fun x _ _ _ _ _ _ => ParserImage x)
    (motive_9 := fun _ axs _ _ _ _ _ => ParserImageFields axs)
    (motive_10 := fun x _ _ _ a as _ _ => ExtHasParsed a as ∧ ParserImage x)
    (motive_11 := fun h _ x _ _ _ _ => ParserImage h → ParserImage x)
    with
  | sorted _ _ _ _ _ _ hsort _ ih =>
    exact ⟨fun _ => .of_sortsTo hsort, .of_sortsTo hsort ih⟩
  | lax _ _ _ _ _ ih => exact ⟨fun h => (nomatch h), ih⟩
  | _ =>
    intros
    split_ands
    repeat' (first
      | assumption
      | exact .method _ _ _
      | (apply DeadOperand.parserImage; assumption)
      | (exact ‹SyntaxCheck.parsed = .parsed → _› rfl)
      | (apply DistinctKeys.of_sortsTo; assumption)
      | (apply ParserImageFields.of_sortsTo <;> assumption)
      | (apply ExtHasParsed.of_requestVarStep <;> assumption)
      | (apply ExtHasParsed.of_entityTypeStep <;> assumption)
      | (apply ExtHasParsed.of_names; assumption)
      | constructor
      | (refine ‹ParserImage _ → ParserImage _› ?_; assumption))

/-- **Strict derivations meet the syntactic conditions.** An expression typed by
    `⊢ˢ` has declared entities and is in the parser's image, the two conditions
    beyond `typeOf` that a validated, parsed policy meets. -/
theorem HasType.strict_syntax {x : Expr} {c : TCaps} {env : TypeEnv} {ty : CedarType}
    {cout : TCaps} (h : HasType .declared .parsed x c env ty cout) :
    EntitiesDeclared env.ets env.acts x ∧ ParserImage x :=
  ⟨h.entitiesDeclared, h.parserImage⟩

/-! ## Strengthening -/

/-- Inserting an attribute by key into the typed attributes of a literal types the literal with
    the attribute inserted, with `List.insertCanonical` on the attribute types. -/
theorem HasTypeFields.insertSortedField {decl : EntityCheck} {syn : SyntaxCheck} {ax : Attr × Expr}
    {axs axs' : List (Attr × Expr)} {c : TCaps} {env : TypeEnv} {ty : CedarType}
    {oc : TCaps} (hins : InsertSortedField ax axs axs')
    (hx : HasType decl syn ax.2 c env ty oc) :
    ∀ {atys}, HasTypeFields decl syn axs c env atys →
      HasTypeFields decl syn axs' c env
        (List.insertCanonical Prod.fst (ax.1, .required ty) atys) := by
  induction hins with
  | nil a x =>
    intro atys h
    cases h
    exact .cons _ _ _ _ _ _ _ hx (.nil _ _)
  | here a x a' x' axs hlt =>
    intro atys h
    cases h with
    | cons _ _ _ _ _ ty' atys' hx' h' =>
      simp only [List.insertCanonical, hlt, ↓reduceIte]
      exact .cons _ _ _ _ _ _ _ hx (.cons _ _ _ _ _ _ _ hx' h')
  | there a x a' x' axs axs' hlt _ ih =>
    intro atys h
    cases h with
    | cons _ _ _ _ _ ty' atys' hx' h' =>
      simp only [List.insertCanonical, StrictLT.asymmetric a' a hlt, hlt, ↓reduceIte]
      exact .cons _ _ _ _ _ _ _ hx' (ih hx h')

/-- Typing the attributes of a record literal in source order types them in key order too, with
    the attribute types canonicalized (`List.canonicalize`), as `Map.make` does. -/
theorem HasTypeFields.sortsTo {decl : EntityCheck} {syn : SyntaxCheck}
    {axs axs' : List (Attr × Expr)} {c : TCaps} {env : TypeEnv} (hsort : SortsTo axs axs') :
    ∀ {atys}, HasTypeFields decl syn axs c env atys →
      HasTypeFields decl syn axs' c env (List.canonicalize Prod.fst atys) := by
  induction hsort with
  | nil => intro atys h; cases h; exact .nil _ _
  | cons ax axs axs' axs'' _ hins ih =>
    intro atys h
    obtain ⟨a, x⟩ := ax
    cases h with
    | cons _ _ _ _ _ ty atys' hx h' => exact (ih h').insertSortedField hins hx

/-- Attributes typed in strictly increasing key order are typed by `HasTypeRecord`. -/
theorem HasTypeFields.hasTypeRecord {decl : EntityCheck} {syn : SyntaxCheck} {c : TCaps}
    {env : TypeEnv} :
    ∀ {axs : List (Attr × Expr)} {atys : List (Attr × QualifiedType)} {lb : Option Attr},
      HasTypeFields decl syn axs c env atys → (∀ ax ∈ axs, KeyAbove lb ax.1) →
      List.SortedBy Prod.fst axs → HasTypeRecord decl syn lb axs c env atys
  | [], _, _, h, _, _ => by cases h; exact .nil _ _ _
  | (a, x) :: axs, _, lb, h, hka, hsorted => by
    cases h with
    | cons _ _ _ _ _ ty atys hx h' =>
      exact .cons _ _ _ _ _ _ _ _ (hka (a, x) List.mem_cons_self) hx
        (h'.hasTypeRecord
          (fun ax hax => .some a ax.1 (List.sortedBy_implies_head_lt_tail hsorted ax hax))
          (List.tail_sortedBy hsorted))

/-- An attribute whose key is not in the list can be inserted into it. -/
theorem insertSortedField_exists {a : Attr} {x : Expr} :
    ∀ {axs : List (Attr × Expr)}, a ∉ axs.map Prod.fst → ∃ axs', InsertSortedField (a, x) axs axs'
  | [], _ => ⟨_, .nil a x⟩
  | (a', x') :: axs, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rcases StrictLT.connected a a' h.1 with hlt | hlt
    · exact ⟨_, .here a x a' x' axs hlt⟩
    · obtain ⟨axs', hins⟩ := insertSortedField_exists (x := x) h.2
      exact ⟨_, .there a x a' x' axs axs' hlt hins⟩

/-- A record literal with distinct keys can be sorted. -/
theorem sortsTo_of_nodup :
    ∀ {axs : List (Attr × Expr)}, (axs.map Prod.fst).Nodup → ∃ axs', SortsTo axs axs'
  | [], _ => ⟨[], .nil⟩
  | (a, x) :: axs, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    obtain ⟨axs', hs⟩ := sortsTo_of_nodup h.2
    have hnot : a ∉ axs'.map Prod.fst := fun hmem => h.1 ((hs.perm.map Prod.fst).mem_iff.mp hmem)
    obtain ⟨axs'', hins⟩ := insertSortedField_exists (x := x) hnot
    exact ⟨axs'', .cons _ _ _ _ hs hins⟩

/-- With distinct keys, the `lax` record rule is an instance of the `sorted` one. -/
theorem HasTypeFields.recordTypeOf_sorted {decl : EntityCheck} {syn b : SyntaxCheck}
    {axs : List (Attr × Expr)}
    {c : TCaps} {env : TypeEnv} {atys : List (Attr × QualifiedType)}
    (h : HasTypeFields decl syn axs c env atys) (hnd : (axs.map Prod.fst).Nodup) :
    RecordTypeOf decl syn b axs c env (Map.make atys) := by
  obtain ⟨axs', hsort⟩ := sortsTo_of_nodup hnd
  have hsorted := sortsTo_canonicalize hsort ▸ List.canonicalize_sortedBy Prod.fst axs
  exact .sorted _ _ _ _ _ _ hsort
    ((h.sortsTo hsort).hasTypeRecord (fun ax _ => .none ax.1) hsorted)

/-- A skipped operand meeting both syntactic conditions is acceptable with both flags set. -/
theorem DeadOperand.strict {env : TypeEnv} {x : Expr} (hd : EntitiesDeclared env.ets env.acts x)
    (hk : ParserImage x) : DeadOperand .declared .parsed env x :=
  DeadOperand.of x (fun _ => hd) (fun _ => hk)

/-! ### Strengthening the extended `has` path -/

theorem IdentIf.of_ident (b : SyntaxCheck) {a : Attr} (h : isCedarIdent a = true) : IdentIf b a := by
  cases b with
  | parsed => exact .parsed _ h
  | any => exact .any _

theorem IdentsIf.of_idents (b : SyntaxCheck) {as : List Attr} (h : Idents as) : IdentsIf b as := by
  induction h with
  | nil => exact .nil _
  | cons => rename_i hi _ ih; exact .cons _ _ _ (.of_ident _ hi) ih

/-- A declared name of a type with attributes, for any flag, given that it is an identifier. -/
theorem PathKey.of_ident {b b' : SyntaxCheck} {env : TypeEnv} {ty : CedarType} {a : Attr}
    (h : PathKey b env ty a) (hi : isCedarIdent a = true) : PathKey b' env ty a := by
  have := IdentIf.of_ident b' hi
  cases h with
  | record => rename_i hmc _; apply PathKey.record <;> assumption
  | entity => rename_i hma hmc _; apply PathKey.entity <;> assumption

theorem PathKeyNext.of_ident {b b' : SyntaxCheck} {env : TypeEnv} {ty : CedarType} {a : Attr}
    (h : PathKeyNext b env ty a) (hi : isCedarIdent a = true) : PathKeyNext b' env ty a := by
  have := IdentIf.of_ident b' hi
  cases h with
  | record => rename_i hmc hq hp _; apply PathKeyNext.record <;> assumption
  | entity => rename_i hma hmc hq hp _; apply PathKeyNext.entity <;> assumption

/-- The names of an extended `has` as the parser writes them: identifiers, unless there is only
    one. -/
theorem ExtHasParsed.idents {a : Attr} {as : List Attr} (h : ExtHasParsed a as) (hne : as ≠ []) :
    Idents (a :: as) := by
  cases h with
  | single => exact absurd rfl hne
  | path => assumption

theorem ExtHasParsed.tail {a a' : Attr} {as : List Attr} (h : ExtHasParsed a (a' :: as)) :
    Idents (a' :: as) := by
  cases h.idents (List.cons_ne_nil _ _) with
  | cons => assumption

theorem ExtHasParsed.head {a a' : Attr} {as : List Attr} (h : ExtHasParsed a (a' :: as)) :
    isCedarIdent a = true := by
  cases h.idents (List.cons_ne_nil _ _) with
  | cons => assumption

/-- A path whose names are all identifiers is a path at any flags. -/
theorem HasPathNames.of_idents {syn b₀ : SyntaxCheck} {env : TypeEnv} {ty : CedarType} {a : Attr}
    {as : List Attr} {found : Bool} (h : HasPathNames syn b₀ env ty a as found)
    (hi : Idents (a :: as)) {syn' b₀' : SyntaxCheck} : HasPathNames syn' b₀' env ty a as found := by
  induction h generalizing syn' b₀' with
  | lastDeclared =>
    rename_i hk
    cases hi with
    | cons =>
      rename_i hi _
      have := hk.of_ident (b' := b₀') hi
      apply HasPathNames.lastDeclared; assumption
  | lastUndeclared =>
    rename_i hp _
    cases hi with
    | cons =>
      rename_i hi _
      have := IdentIf.of_ident b₀' hi
      apply HasPathNames.lastUndeclared <;> assumption
  | firstUndeclared =>
    rename_i hp _ _
    cases hi with
    | cons =>
      rename_i hi hrest
      have := IdentIf.of_ident syn' hi
      have := IdentsIf.of_idents syn' hrest
      apply HasPathNames.firstUndeclared <;> assumption
  | throughAttr =>
    rename_i hn hat _ ih
    cases hi with
    | cons =>
      rename_i hi hrest
      have := hn.of_ident (b' := syn') hi
      have := ih hrest (syn' := syn') (b₀' := syn')
      apply HasPathNames.throughAttr <;> assumption

/-- A path whose names are as the parser writes them is a path at any flags. -/
theorem HasPathNames.strengthen {syn b₀ syn' : SyntaxCheck} {env : TypeEnv} {ty : CedarType}
    {a : Attr} {as : List Attr} {found : Bool} (h : HasPathNames syn b₀ env ty a as found)
    (hp : ExtHasParsed a as) : HasPathNames syn' b₀ env ty a as found := by
  cases as with
  | nil =>
    cases h with
    | lastDeclared => rename_i hk; apply HasPathNames.lastDeclared; assumption
    | lastUndeclared => rename_i hp hi; apply HasPathNames.lastUndeclared <;> assumption
  | cons a' as => exact h.of_idents (hp.idents (List.cons_ne_nil _ _))

/-- The rest of a path whose names are as the parser writes them. -/
theorem HasPathNames.strengthen_tail {syn b₀ syn' b₀' : SyntaxCheck} {env : TypeEnv}
    {ty : CedarType} {a a' : Attr} {as : List Attr} {found : Bool}
    (h : HasPathNames syn b₀ env ty a' as found) (hp : ExtHasParsed a (a' :: as)) :
    HasPathNames syn' b₀' env ty a' as found :=
  h.of_idents hp.tail

/-- A path from a request variable, as a path from the variable's type. -/
theorem HasPathNames.of_requestVarStep {syn : SyntaxCheck} {env : TypeEnv} {v : Var}
    {ty ty' : CedarType} {a a' : Attr} {as : List Attr} {found : Bool}
    (hstep : RequestVarStep syn env v ty a ty') (hn : HasPathNames syn syn env ty' a' as found)
    (hp : ExtHasParsed a (a' :: as)) {syn' b₀' : SyntaxCheck} :
    HasPathNames syn' b₀' env ty a (a' :: as) found := by
  cases hstep
  rename_i _ hk _ hat
  have := hk.of_ident (b' := syn') hp.head
  have := hn.strengthen_tail (syn' := syn') (b₀' := syn') hp
  apply HasPathNames.throughAttr <;> assumption

/-- A path from an entity type, as a path from the entity type. -/
theorem HasPathNames.of_entityTypeStep {syn : SyntaxCheck} {env : TypeEnv} {ety : EntityType}
    {ty' : CedarType} {a a' : Attr} {as : List Attr} {found : Bool}
    (hstep : EntityTypeStep syn env ety a ty') (hn : HasPathNames syn syn env ty' a' as found)
    (hp : ExtHasParsed a (a' :: as)) {syn' b₀' : SyntaxCheck} :
    HasPathNames syn' b₀' env (.entity ety) a (a' :: as) found := by
  cases hstep
  rename_i _ hk _ hat
  have := hk.of_ident (b' := syn') hp.head
  have := hn.strengthen_tail (syn' := syn') (b₀' := syn') hp
  apply HasPathNames.throughAttr <;> assumption

/-- A request variable has the type `typeOf` gives it, whatever the flags. -/
theorem HasType.of_requestVarType {decl : EntityCheck} {syn : SyntaxCheck} {c : TCaps}
    {env : TypeEnv} {v : Var} {ty : CedarType} (h : RequestVarType env v ty) :
    HasType decl syn (.var v) c env ty [] := by
  cases h with
  | principal => exact .varPrincipal _ _ _ _ _ _ _
  | action => exact .varAction _ _ _ _ _ _ _ _
  | resource => exact .varResource _ _ _ _ _ _ _
  | context => exact .varContext _ _ _ _ _ _ _

theorem RequestVarStep.varType {syn : SyntaxCheck} {env : TypeEnv} {v : Var} {ty ty' : CedarType}
    {a : Attr} (h : RequestVarStep syn env v ty a ty') : RequestVarType env v ty := by
  cases h; assumption

/-- A chain whose names are all identifiers is a chain at any flags. -/
theorem ExtHasAttrChain.of_idents {syn b₀ : SyntaxCheck} {env : TypeEnv} {ty : CedarType}
    {x : Expr} {a : Attr} {as : List Attr} {c : TCaps} {b : BoolType} {cout : TCaps}
    (h : ExtHasAttrChain syn b₀ env ty x a as c b cout) (hi : Idents (a :: as))
    {syn' b₀' : SyntaxCheck} : ExtHasAttrChain syn' b₀' env ty x a as c b cout := by
  induction h generalizing syn' b₀' with
  | lastFound =>
    rename_i hk hh
    cases hi with
    | cons =>
      rename_i hi _
      have := hk.of_ident (b' := b₀') hi
      apply ExtHasAttrChain.lastFound <;> assumption
  | lastAbsent =>
    rename_i _ hh
    cases hi with
    | cons =>
      rename_i hi _
      have := IdentIf.of_ident b₀' hi
      apply ExtHasAttrChain.lastAbsent <;> assumption
  | absent =>
    rename_i _ hh _
    cases hi with
    | cons =>
      rename_i hi hrest
      have := IdentIf.of_ident syn' hi
      have := IdentsIf.of_idents syn' hrest
      apply ExtHasAttrChain.absent <;> assumption
  | restFf =>
    rename_i hk hh hnf hm hga _ ih
    cases hi with
    | cons =>
      rename_i hi hrest
      have := hk.of_ident (b' := syn') hi
      have := ih hrest (syn' := syn') (b₀' := syn')
      apply ExtHasAttrChain.restFf <;> assumption
  | restTt =>
    rename_i hk hh hnf hm hga _ hm₂ ih
    cases hi with
    | cons =>
      rename_i hi hrest
      have := hk.of_ident (b' := syn') hi
      have := ih hrest (syn' := syn') (b₀' := syn')
      apply ExtHasAttrChain.restTt <;> assumption
  | restAnyBool =>
    rename_i hk hh hnf hm hga _ hm₂ ih
    cases hi with
    | cons =>
      rename_i hi hrest
      have := hk.of_ident (b' := syn') hi
      have := ih hrest (syn' := syn') (b₀' := syn')
      apply ExtHasAttrChain.restAnyBool <;> assumption

/-- A chain whose names are as the parser writes them is a chain at any `syn`. -/
theorem ExtHasAttrChain.strengthen {syn b₀ syn' : SyntaxCheck} {env : TypeEnv} {ty : CedarType}
    {x : Expr} {a : Attr} {as : List Attr} {c : TCaps} {b : BoolType} {cout : TCaps}
    (h : ExtHasAttrChain syn b₀ env ty x a as c b cout) (hp : ExtHasParsed a as) :
    ExtHasAttrChain syn' b₀ env ty x a as c b cout := by
  cases as with
  | nil =>
    cases h with
    | lastFound => rename_i hk hh; apply ExtHasAttrChain.lastFound <;> assumption
    | lastAbsent => rename_i hi hh; apply ExtHasAttrChain.lastAbsent <;> assumption
  | cons a' as => exact h.of_idents (hp.idents (List.cons_ne_nil _ _))

/-- Closes the premises of a typing rule from the context, the induction hypotheses, and the
    syntactic conditions on the subexpressions. -/
local macro "premises" : tactic =>
  `(tactic| first | done | solve_by_elim* (maxDepth := 16) [IsTargetOf.strict, DeadOperand.strict, ExtHasIf.yes])

open Lean Meta Elab Tactic in
/-- Takes apart every syntactic hypothesis (`EntitiesDeclared`, `ParserImage`, and their list and
    field versions) about an expression, list or field list that is a constructor application. -/
local elab "split_syntactic" : tactic => do
  let heads := [``EntitiesDeclared, ``EntitiesDeclaredList, ``EntitiesDeclaredRecord,
    ``ParserImage, ``ParserImageList, ``ParserImageFields, ``ExtHasParsed, ``Idents]
  repeat do
    let some h ← withMainContext do
        (← getLCtx).findDeclM? fun d => do
          if d.isImplementationDetail then return none
          let t ← instantiateMVars d.type
          let some c := t.getAppFn.constName? | return none
          unless heads.contains c do return none
          let some e := t.getAppArgs.back? | return none
          let some k := e.getAppFn.constName? | return none
          unless (← getEnv).isConstructor k do return none
          -- a literal is only taken apart once the primitive is known
          if k == ``Cedar.Spec.Expr.lit then
            let some k' := (e.getAppArgs.back?).bind (·.getAppFn.constName?) | return none
            unless (← getEnv).isConstructor k' do return none
          return some d.fvarId
      | break
    liftMetaTactic fun g => return (← g.cases h).toList.map (·.mvarId)

/-- A `⊢ˡ` derivation of an expression with declared entities, in the parser's
    image, is a `⊢ˢ` derivation. -/
theorem HasType.strengthen {x : Expr} {c : TCaps} {env : TypeEnv} {ty : CedarType}
    {cout : TCaps} (h : HasType .unchecked .any x c env ty cout)
    (hd : EntitiesDeclared env.ets env.acts x) (hk : ParserImage x) :
    HasType .declared .parsed x c env ty cout := by
  revert hd hk
  induction h using HasType.rec
    (motive_2 := fun xs c env tys _ => EntitiesDeclaredList env.ets env.acts xs →
      ParserImageList xs → HasTypeList .declared .parsed xs c env tys)
    (motive_3 := fun lb axs c env atys _ => EntitiesDeclaredRecord env.ets env.acts axs →
      ParserImageFields axs → HasTypeRecord .declared .parsed lb axs c env atys)
    (motive_4 := fun f args c env t _ => EntitiesDeclaredList env.ets env.acts args →
      ParserImageList args → HasTypeExtCall .declared .parsed f args c env t)
    (motive_5 := fun _ axs c env rty _ => EntitiesDeclaredRecord env.ets env.acts axs →
      DistinctKeys axs → ParserImageFields axs → RecordTypeOf .declared .parsed .parsed axs c env rty)
    (motive_6 := fun axs c env atys _ => EntitiesDeclaredRecord env.ets env.acts axs →
      ParserImageFields axs → HasTypeFields .declared .parsed axs c env atys)
    (motive_7 := fun x c env ty fs cout _ => EntitiesDeclared env.ets env.acts x →
      ParserImage x → PathBase .declared .parsed x c env ty fs cout)
    (motive_8 := fun x c env ty fs cout _ => EntitiesDeclared env.ets env.acts x →
      ParserImage x → ReachExpr .declared .parsed x c env ty fs cout)
    (motive_9 := fun lb axs c env ty atys _ => EntitiesDeclaredRecord env.ets env.acts axs →
      ParserImageFields axs → ReachFields .declared .parsed lb axs c env ty atys)
    (motive_10 := fun x c env ty a as found _ => EntitiesDeclared env.ets env.acts x →
      ParserImage x → ExtHasParsed a as → HasPathStart .declared .parsed x c env ty a as found)
    (motive_11 := fun h hty x c env ty _ => EntitiesDeclared env.ets env.acts h → ParserImage h →
      EntitiesDeclared env.ets env.acts x → ParserImage x →
      UsesHole .declared .parsed h hty x c env ty)
    with
  -- The `RecordTypeOf` rules: `sorted` types the attributes in key order, and `lax` is an
  -- instance of `sorted` given distinct keys.
  | sorted _ _ _ _ _ _ hsort _ ih hd _ hk =>
    refine .sorted _ _ _ _ _ _ hsort (ih (entitiesDeclaredRecord_iff.mpr fun ax hax => ?_)
      (parserImageFields_iff.mpr fun x hx => ?_))
    · exact entitiesDeclaredRecord_iff.mp hd ax (hsort.perm.mem_iff.mp hax)
    · exact parserImageFields_iff.mp hk x ((hsort.perm.map Prod.snd).mem_iff.mp hx)
  | lax _ _ _ _ _ ih hd hnd hk => exact (ih hd hk).recordTypeOf_sorted (distinctKeys_iff.mp hnd)
  -- The paths: every start is one from any expression, with the names as the parser writes them.
  | fromRequestVar =>
    intros
    rename_i hstep hn _ _ hp
    have := HasType.of_requestVarType (decl := .declared) (syn := .parsed) (c := ‹TCaps›)
      hstep.varType
    have := HasPathNames.of_requestVarStep hstep hn hp (syn' := .parsed) (b₀' := .any)
    apply HasPathStart.fromAnyExpr <;> assumption
  | fromEntityType =>
    intros
    rename_i hstep hn _ ih hd hk hp
    have := ih hd hk
    have := HasPathNames.of_entityTypeStep hstep hn hp (syn' := .parsed) (b₀' := .any)
    apply HasPathStart.fromAnyExpr <;> assumption
  | fromAnyExpr =>
    intros
    rename_i _ hn ih hd hk hp
    have := ih hd hk
    have := hn.strengthen (syn' := .parsed) hp
    apply HasPathStart.fromAnyExpr <;> assumption
  -- Every other rule: the same rule, with each premise replaced by its induction hypothesis.
  | _ =>
    intros
    split_syntactic
    rebuild_rule [IsTargetOf.strict, DeadOperand.strict, ExtHasAttrChain.strengthen,
      EntitiesDeclaredRecord.sortsTo, ParserImageFields.sortsTo]

end Cedar.Validation.Relational
