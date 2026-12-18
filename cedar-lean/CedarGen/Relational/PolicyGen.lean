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

import CedarGen.Relational.ExprGen
import CedarGen.Relational.ValidIn
import Specimen.Basalt

/-! # Generators for valid policies

A policy is valid for a schema when it is well typed in every request environment of the schema and
not statically false in all of them (`ValidPolicy`). `GuidedPolicy` generates over all of them at once:
the scope in one environment, which fixes the environments where it is not statically false
(`ApplicableEnvs`); then each condition over the environments where everything before it is still live
(`CondsOver`), either Boolean in all of them or guarded by a test on the request that is false in some.

`ValidGuidedPolicy` ends by checking `ValidPolicy` with the validator (`validIn_iff`), so what it
produces is valid by construction; the guide only makes the check likely to pass. -/

namespace Cedar.Validation.Relational.PolicyGen

open Cedar.Spec
open Cedar.Data
open Cedar.Validation
open Scoring Schedules
open ExprGen.RequestVars

set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true
set_option specimen.autoDeriveDeps true
set_option specimen.multiOutput true
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000

/-! ## Scopes -/

/-- An action declared in `acts`. -/
inductive ActionDeclared : ActionSchema → EntityUID → Prop where
  | mk : ∀ acts uid entry, MapContains uid entry acts → ActionDeclared acts uid

/-- Declared actions, all of entity type `ty`. -/
inductive ActionsDeclared : ActionSchema → EntityType → List EntityUID → Prop where
  | nil : ∀ acts ty, ActionsDeclared acts ty []
  | cons : ∀ acts ty eid uids, ActionDeclared acts ⟨ty, eid⟩ → ActionsDeclared acts ty uids →
      ActionsDeclared acts ty (⟨ty, eid⟩ :: uids)

/-- Declared actions of entity type `ty`, one of which `act` is a descendant of. The shared type
    keeps the scope's set literal well typed: the validator rejects `action in [a, b]` when `a` and
    `b` have different entity types (`incompatibleSetTypes`). -/
inductive ActionAncestorIn : ActionSchema → EntityUID → EntityType → List EntityUID → Prop where
  | here : ∀ acts act ty eid uids, ActionDescendentOf acts act ⟨ty, eid⟩ →
      ActionDeclared acts (id ⟨ty, eid⟩) → ActionsDeclared acts ty uids →
      ActionAncestorIn acts act ty (⟨ty, eid⟩ :: uids)
  | there : ∀ acts act ty eid uids, ActionDeclared acts ⟨ty, eid⟩ → ActionAncestorIn acts act ty uids →
      ActionAncestorIn acts act ty (⟨ty, eid⟩ :: uids)

/-- A principal or resource scope that is not statically false when the principal (resource)
    has entity type `ety`. Its entity literals are declared. -/
inductive ScopeFor : EntitySchema → ActionSchema → EntityType → Scope → Prop where
  | any : ∀ ets acts ety, ScopeFor ets acts ety .any
  | eq : ∀ ets acts ety eid, ValidEntityUID ety eid ets acts → ScopeFor ets acts ety (.eq ⟨ety, eid⟩)
  | mem : ∀ ets acts ety anc eid, DescendentOf ets acts ety anc → ValidEntityUID anc eid ets acts →
      ScopeFor ets acts ety (.mem ⟨anc, eid⟩)
  | is : ∀ ets acts ety, ScopeFor ets acts ety (.is ety)
  | isMem : ∀ ets acts ety anc eid, DescendentOf ets acts ety anc →
      ValidEntityUID anc eid ets acts → ScopeFor ets acts ety (.isMem ety ⟨anc, eid⟩)

/-- An action scope that is not statically false for the action `act`. -/
inductive ActionScopeFor : ActionSchema → EntityUID → ActionScope → Prop where
  | any : ∀ acts act, ActionScopeFor acts act (.actionScope .any)
  | eq : ∀ acts act, ActionScopeFor acts act (.actionScope (.eq act))
  | mem : ∀ acts act anc, ActionDescendentOf acts act anc → ActionDeclared acts (id anc) →
      ActionScopeFor acts act (.actionScope (.mem anc))
  | inAny : ∀ acts act ty uids, ActionAncestorIn acts act ty uids →
      ActionScopeFor acts act (.actionInAny uids)

/-! ## Whether the scope is statically false in each environment

`scopeLiveIn` runs `typecheckPolicy`. -/

/-- The scope is not statically false in `env`. -/
def scopeLiveIn (env : TypeEnv) (ps : PrincipalScope) (acs : ActionScope) (rs : ResourceScope) :
    Bool :=
  match typecheckPolicy ⟨"", .permit, ps, acs, rs, []⟩ env with
  | .ok tx => tx.typeOf != .bool .ff
  | .error _ => false

inductive ScopeLiveIn : TypeEnv → PrincipalScope → ActionScope → ResourceScope → Prop where
  | mk : ∀ env ps acs rs, scopeLiveIn env ps acs rs = true → ScopeLiveIn env ps acs rs

inductive ScopeDeadIn : TypeEnv → PrincipalScope → ActionScope → ResourceScope → Prop where
  | mk : ∀ env ps acs rs, scopeLiveIn env ps acs rs = false → ScopeDeadIn env ps acs rs

instance : DecOpt (ScopeLiveIn env ps acs rs) where decOpt _ := .ok (scopeLiveIn env ps acs rs)
instance : DecOpt (ScopeDeadIn env ps acs rs) where decOpt _ := .ok !(scopeLiveIn env ps acs rs)

/-! The checks are complete: each answers exactly whether its relation holds. -/
section GuideLaws
open Specimen.Correctness
instance : DecOptCompleteAll (ScopeLiveIn env ps acs rs) :=
  ⟨fun h _ => by cases h with | mk h => exact congrArg Except.ok h⟩
instance : DecOptRefuteCompleteAll (ScopeLiveIn env ps acs rs) :=
  ⟨fun h _ => congrArg Except.ok (Bool.eq_false_iff.mpr fun hb => h (.mk _ _ _ _ hb))⟩
instance : DecOptCompleteAll (ScopeDeadIn env ps acs rs) :=
  ⟨fun h _ => by cases h with | mk h => exact congrArg Except.ok (by simp [h])⟩
instance : DecOptRefuteCompleteAll (ScopeDeadIn env ps acs rs) :=
  ⟨fun h _ => congrArg Except.ok (by
    cases hb : scopeLiveIn env ps acs rs
    · exact absurd (.mk _ _ _ _ hb) h
    · rfl)⟩

-- Total, as their checks say (`specimen.emitTotal`): each answers alike at every size.
instance : Decidable (ScopeLiveIn env ps acs rs) := Specimen.Correctness.decidableOfDecOptAll _
instance : Decidable (ScopeDeadIn env ps acs rs) := Specimen.Correctness.decidableOfDecOptAll _
end GuideLaws

/-! ## Environments -/

inductive EnvIn : List TypeEnv → TypeEnv → Prop where
  | here : ∀ env envs, EnvIn (env :: envs) env
  | there : ∀ env env' envs, EnvIn envs env → EnvIn (env' :: envs) env

/-- An environment where everything before a condition is live, and the capabilities that the
    conditions before it grant there, one list per condition (or guard), latest first: the validator
    types the condition under all of them (`CapsFlat`). They are kept apart so that the capabilities
    `HasType` outputs go straight into a rule's conclusion and are not an input of another premise:
    otherwise Specimen's schedule search, scoring the order that generates them first, derives the
    whole `HasType` block in a mode with its capabilities given, which takes minutes, and discards
    it. -/
abbrev LiveEnv := TypeEnv × List TCaps

/-- `c` is `c₁` followed by `c₂`. -/
inductive CapsAppend : TCaps → TCaps → TCaps → Prop where
  | nil : ∀ c, CapsAppend [] c c
  | cons : ∀ k c₁ c₂ c, CapsAppend c₁ c₂ c → CapsAppend (k :: c₁) c₂ (k :: c)

/-- `c` is the capabilities of `cs` together. -/
inductive CapsFlat : List TCaps → TCaps → Prop where
  | nil : CapsFlat [] []
  | cons : ∀ c₁ cs c₂ c, CapsFlat cs c₂ → CapsAppend c₁ c₂ c → CapsFlat (c₁ :: cs) c

/-- `app` are the environments of `envs` where the scope is not statically false, each with no
    capabilities yet (a scope grants none). -/
inductive ApplicableEnvs : List TypeEnv → PrincipalScope → ActionScope → ResourceScope →
    List LiveEnv → Prop where
  | nil : ∀ ps acs rs, ApplicableEnvs [] ps acs rs []
  | keep : ∀ env envs ps acs rs app, ScopeLiveIn env ps acs rs →
      ApplicableEnvs envs ps acs rs app → ApplicableEnvs (env :: envs) ps acs rs ((env, []) :: app)
  | drop : ∀ env envs ps acs rs app, ScopeDeadIn env ps acs rs →
      ApplicableEnvs envs ps acs rs app → ApplicableEnvs (env :: envs) ps acs rs app

/-- `env` is one of `envs`, and `c` its capabilities (flattened here, where the list is known, so
    that no caller generates a list to look up). -/
inductive LiveEnvIn : List LiveEnv → TypeEnv → TCaps → Prop where
  | here : ∀ env cs c envs, CapsFlat cs c → LiveEnvIn ((env, cs) :: envs) env c
  | there : ∀ e env c envs, LiveEnvIn envs env c → LiveEnvIn (e :: envs) env c

/-- Some environment's principal (resource) type is `t`. -/
inductive PrincipalTypeIn : List LiveEnv → EntityType → Prop where
  | here : ∀ ets acts p a r ctx c envs,
      PrincipalTypeIn ((⟨ets, acts, ⟨p, a, r, ctx⟩⟩, c) :: envs) p
  | there : ∀ e envs p, PrincipalTypeIn envs p → PrincipalTypeIn (e :: envs) p

inductive ResourceTypeIn : List LiveEnv → EntityType → Prop where
  | here : ∀ ets acts p a r ctx c envs,
      ResourceTypeIn ((⟨ets, acts, ⟨p, a, r, ctx⟩⟩, c) :: envs) r
  | there : ∀ e envs r, ResourceTypeIn envs r → ResourceTypeIn (e :: envs) r

/-- Some environment's context has attribute `k`. -/
inductive ContextAttrIn : List LiveEnv → Attr → Prop where
  | here : ∀ ets acts p a r ctx c envs k qty, MapContains k qty ctx →
      ContextAttrIn ((⟨ets, acts, ⟨p, a, r, ctx⟩⟩, c) :: envs) k
  | there : ∀ e envs k, ContextAttrIn envs k → ContextAttrIn (e :: envs) k

/-- `ins` are the environments of `envs` whose principal type is `t`, and `outs` the rest. -/
inductive SplitPrincipal : EntityType → List LiveEnv → List LiveEnv → List LiveEnv → Prop where
  | nil : ∀ t, SplitPrincipal t [] [] []
  | keep : ∀ t ets acts a r ctx c envs ins outs, SplitPrincipal t envs ins outs →
      SplitPrincipal t ((⟨ets, acts, ⟨t, a, r, ctx⟩⟩, c) :: envs)
        ((⟨ets, acts, ⟨t, a, r, ctx⟩⟩, c) :: ins) outs
  | drop : ∀ t ets acts p a r ctx c envs ins outs, p ≠ t → SplitPrincipal t envs ins outs →
      SplitPrincipal t ((⟨ets, acts, ⟨p, a, r, ctx⟩⟩, c) :: envs) ins
        ((⟨ets, acts, ⟨p, a, r, ctx⟩⟩, c) :: outs)

/-- `ins` are the environments of `envs` whose resource type is `t`, and `outs` the rest. -/
inductive SplitResource : EntityType → List LiveEnv → List LiveEnv → List LiveEnv → Prop where
  | nil : ∀ t, SplitResource t [] [] []
  | keep : ∀ t ets acts p a ctx c envs ins outs, SplitResource t envs ins outs →
      SplitResource t ((⟨ets, acts, ⟨p, a, t, ctx⟩⟩, c) :: envs)
        ((⟨ets, acts, ⟨p, a, t, ctx⟩⟩, c) :: ins) outs
  | drop : ∀ t ets acts p a r ctx c envs ins outs, r ≠ t → SplitResource t envs ins outs →
      SplitResource t ((⟨ets, acts, ⟨p, a, r, ctx⟩⟩, c) :: envs) ins
        ((⟨ets, acts, ⟨p, a, r, ctx⟩⟩, c) :: outs)

/-- `ins` are the environments of `envs` whose context has attribute `k`, and `outs` the rest. -/
inductive SplitContext : Attr → List LiveEnv → List LiveEnv → List LiveEnv → Prop where
  | nil : ∀ k, SplitContext k [] [] []
  | keep : ∀ k ets acts p a r ctx qty c envs ins outs, MapContains (id k) qty ctx →
      SplitContext k envs ins outs →
      SplitContext k ((⟨ets, acts, ⟨p, a, r, ctx⟩⟩, c) :: envs)
        ((⟨ets, acts, ⟨p, a, r, ctx⟩⟩, c) :: ins) outs
  | drop : ∀ k ets acts p a r ctx c envs ins outs, MapNotContainsKey k ctx →
      SplitContext k envs ins outs →
      SplitContext k ((⟨ets, acts, ⟨p, a, r, ctx⟩⟩, c) :: envs) ins
        ((⟨ets, acts, ⟨p, a, r, ctx⟩⟩, c) :: outs)

/-- `out` is `envs` with the capabilities the guard `g` grants in each, under which the validator
    types the right of `g && b`. (`id c`: `c` comes from `CapsFlat`, not from a `HasType` mode that
    produces capabilities.) -/
inductive AfterGuard : Expr → List LiveEnv → List LiveEnv → Prop where
  | nil : ∀ g, AfterGuard g [] []
  | cons : ∀ g env cs c ty cout envs out,
      CapsFlat cs c →
      HasType .declared .parsed g (id c) env ty cout →
      AfterGuard g envs out →
      AfterGuard g ((env, cs) :: envs) ((env, cout :: cs) :: out)

/-! ## Conditions over several environments -/

/-- `act` is the action of `env`. -/
inductive EnvAction : TypeEnv → EntityUID → Prop where
  | mk : ∀ ets acts p act r ctx, EnvAction ⟨ets, acts, ⟨p, act, r, ctx⟩⟩ act

inductive IsFf : BoolType → Prop where
  | ff : IsFf .ff

inductive IsTt : BoolType → Prop where
  | tt : IsTt .tt

inductive NotTt : BoolType → Prop where
  | ff : NotTt .ff
  | anyBool : NotTt .anyBool

/-- The Boolean type a condition body is generated at, in the environment it is generated in. A
    body may be dead there and live in another environment. -/
inductive CondBoolType : BoolType → Prop where
  | tt : CondBoolType .tt
  | anyBool : CondBoolType .anyBool
  | ff : CondBoolType .ff

mutual
/-- `UnsubstAction uid x' x`: `x` is `x'` with some occurrences of the literal `uid` replaced by
    `action`, so `substituteAction uid x` is `x'` when `x'` has no `action`. A body is generated
    typed with the literal, which is what the validator types; `x'` may also keep `action`, which
    the checks then type with the literal (`CondLive`). -/
inductive UnsubstAction : EntityUID → Expr → Expr → Prop where
  | lit : ∀ uid p, UnsubstAction uid (.lit p) (.lit p)
  | action : ∀ uid, UnsubstAction uid (.lit (.entityUID uid)) (.var .action)
  | var : ∀ uid v, UnsubstAction uid (.var v) (.var v)
  | ite : ∀ uid a b c a' b' c', UnsubstAction uid a a' → UnsubstAction uid b b' →
      UnsubstAction uid c c' → UnsubstAction uid (.ite a b c) (.ite a' b' c')
  | and : ∀ uid a b a' b', UnsubstAction uid a a' → UnsubstAction uid b b' →
      UnsubstAction uid (.and a b) (.and a' b')
  | or : ∀ uid a b a' b', UnsubstAction uid a a' → UnsubstAction uid b b' →
      UnsubstAction uid (.or a b) (.or a' b')
  | unaryApp : ∀ uid op a a', UnsubstAction uid a a' →
      UnsubstAction uid (.unaryApp op a) (.unaryApp op a')
  | binaryApp : ∀ uid op a b a' b', UnsubstAction uid a a' → UnsubstAction uid b b' →
      UnsubstAction uid (.binaryApp op a b) (.binaryApp op a' b')
  | getAttr : ∀ uid a k a', UnsubstAction uid a a' →
      UnsubstAction uid (.getAttr a k) (.getAttr a' k)
  | hasAttr : ∀ uid a k a', UnsubstAction uid a a' →
      UnsubstAction uid (.hasAttr a k) (.hasAttr a' k)
  | extHasAttr : ∀ uid a k ks a', UnsubstAction uid a a' →
      UnsubstAction uid (.extHasAttr a k ks) (.extHasAttr a' k ks)
  | set : ∀ uid xs xs', UnsubstActionList uid xs xs' → UnsubstAction uid (.set xs) (.set xs')
  | record : ∀ uid axs axs', UnsubstActionRecord uid axs axs' →
      UnsubstAction uid (.record axs) (.record axs')
  | call : ∀ uid f xs xs', UnsubstActionList uid xs xs' →
      UnsubstAction uid (.call f xs) (.call f xs')

inductive UnsubstActionList : EntityUID → List Expr → List Expr → Prop where
  | nil : ∀ uid, UnsubstActionList uid [] []
  | cons : ∀ uid x xs x' xs', UnsubstAction uid x x' → UnsubstActionList uid xs xs' →
      UnsubstActionList uid (x :: xs) (x' :: xs')

inductive UnsubstActionRecord : EntityUID → List (Attr × Expr) → List (Attr × Expr) → Prop where
  | nil : ∀ uid, UnsubstActionRecord uid [] []
  | cons : ∀ uid a x axs x' axs', UnsubstAction uid x x' → UnsubstActionRecord uid axs axs' →
      UnsubstActionRecord uid ((a, x) :: axs) ((a, x') :: axs')
end

/-- A condition body, generated for the live environments `envs`.
    `uniform` generates it in one of them, under that environment's capabilities, typed as the
    validator types it there (with `action` replaced by that environment's action). A guard
    `g && b` generates `b` for the environments where `g` may hold, under the capabilities `g`
    grants; it must be false in some environment (`o :: os`), or it only nests the body. Where the
    body is live is checked afterwards (`CondLive`). The `id`s keep Specimen from producing the
    environments or capabilities a second time where they are already known (without `id env`,
    the schedule search tries `HasType` modes that produce an environment, and does not finish). -/
inductive CondBody : List LiveEnv → Expr → Prop where
  | uniform : ∀ envs env c act body' body bty cout,
      LiveEnvIn envs env c →
      EnvAction (id env) act →
      CondBoolType bty →
      HasType .declared .parsed body' (id c) (id env) (.bool (id bty)) cout →
      UnsubstAction (id act) (id body') body →
      CondBody envs body
  | guardPrincipal : ∀ envs t ins ins' o os b,
      PrincipalTypeIn envs t →
      SplitPrincipal (id t) envs ins (o :: os) →
      AfterGuard (.unaryApp (.is t) (.var .principal)) (id ins) ins' →
      CondBody (id ins') b →
      CondBody envs (.and (.unaryApp (.is t) (.var .principal)) b)
  | guardResource : ∀ envs t ins ins' o os b,
      ResourceTypeIn envs t →
      SplitResource (id t) envs ins (o :: os) →
      AfterGuard (.unaryApp (.is t) (.var .resource)) (id ins) ins' →
      CondBody (id ins') b →
      CondBody envs (.and (.unaryApp (.is t) (.var .resource)) b)
  | guardContext : ∀ envs k ins ins' o os b,
      ContextAttrIn envs k →
      SplitContext (id k) envs ins (o :: os) →
      AfterGuard (.hasAttr (.var .context) k) (id ins) ins' →
      CondBody (id ins') b →
      CondBody envs (.and (.hasAttr (.var .context) k) b)

/-- `live` are the environments of `envs` where a condition of kind `k` with body `x` is live,
    with their capabilities after it. In each of `envs`, `x` with `action` replaced by that
    environment's action is Boolean under that environment's capabilities, as the validator types
    it. One rule per outcome, so that the capabilities `x` grants go straight into the conclusion
    (`LiveEnv`); `!x` grants none. Each rule types `x` with its type an output and checks it after:
    with `.bool .ff` written in, `HasType` would be used with its type given, which searches. -/
inductive CondLive : ConditionKind → List LiveEnv → Expr → List LiveEnv → Prop where
  | nil : ∀ k x, CondLive k [] x []
  | whenLive : ∀ env cs c envs act x x' b cout live,
      CapsFlat cs c →
      EnvAction env act →
      SubstAction (id act) x x' →
      HasType .declared .parsed (id x') (id c) env (.bool b) cout →
      NotFf (id b) →
      CondLive .when envs x live →
      CondLive .when ((env, cs) :: envs) x ((env, cout :: cs) :: live)
  | whenDead : ∀ env cs c envs act x x' b cout live,
      CapsFlat cs c →
      EnvAction env act →
      SubstAction (id act) x x' →
      HasType .declared .parsed (id x') (id c) env (.bool b) cout →
      IsFf (id b) →
      CondLive .when envs x live →
      CondLive .when ((env, cs) :: envs) x live
  | unlessLive : ∀ env cs c envs act x x' b cout live,
      CapsFlat cs c →
      EnvAction env act →
      SubstAction (id act) x x' →
      HasType .declared .parsed (id x') (id c) env (.bool b) cout →
      NotTt (id b) →
      CondLive .unless envs x live →
      CondLive .unless ((env, cs) :: envs) x ((env, cs) :: live)
  | unlessDead : ∀ env cs c envs act x x' b cout live,
      CapsFlat cs c →
      EnvAction env act →
      SubstAction (id act) x x' →
      HasType .declared .parsed (id x') (id c) env (.bool b) cout →
      IsTt (id b) →
      CondLive .unless envs x live →
      CondLive .unless ((env, cs) :: envs) x live

/-- Conditions, each over the environments where the earlier ones are live; some environment is
    live after each. -/
inductive CondsOver : List LiveEnv → List Condition → Prop where
  | nil : ∀ envs, CondsOver envs []
  | when : ∀ envs body l live rest, CondBody (id envs) body →
      CondLive .when (id envs) (id body) (l :: live) → CondsOver (id (l :: live)) rest →
      CondsOver envs (⟨.when, body⟩ :: rest)
  | unless : ∀ envs body l live rest, CondBody (id envs) body →
      CondLive .unless (id envs) (id body) (l :: live) → CondsOver (id (l :: live)) rest →
      CondsOver envs (⟨.unless, body⟩ :: rest)

/-! ## Policies -/

/-- A policy, generated over the environments `envs` together. -/
inductive GuidedPolicy : List TypeEnv → Policy → Prop where
  /-- The scope is generated for one environment. -/
  | scoped : ∀ envs ets acts reqty pid eff ps acs rs app cs,
      EnvIn envs ⟨ets, acts, reqty⟩ →
      ScopeFor ets acts reqty.principal ps →
      ActionScopeFor acts reqty.action acs →
      ScopeFor ets acts reqty.resource rs →
      ApplicableEnvs envs (id (.principalScope ps)) (id acs) (id (.resourceScope rs)) app →
      CondsOver (id app) cs →
      GuidedPolicy envs ⟨pid, eff, .principalScope ps, acs, .resourceScope rs, cs⟩
  /-- Only the action is constrained, so the conditions range over every environment of the
      action scope. -/
  | broad : ∀ envs ets acts reqty pid eff acs app cs,
      EnvIn envs ⟨ets, acts, reqty⟩ →
      ActionScopeFor acts reqty.action acs →
      ApplicableEnvs envs (id (.principalScope .any)) (id acs) (id (.resourceScope .any)) app →
      CondsOver (id app) cs →
      GuidedPolicy envs ⟨pid, eff, .principalScope .any, acs, .resourceScope .any, cs⟩

/-- A guided policy the validator accepts for the environments `envs` of the schemas `ets` and
    `acts`: its last premise is the validator's run (`validIn`) itself, which decides `ValidPolicy` on
    well-formed environments (`ValidGuidedPolicy.valid`). -/
inductive ValidGuidedPolicy : EntitySchema → ActionSchema → List TypeEnv → Policy → Prop where
  | mk : ∀ ets acts envs p, GuidedPolicy envs p → validIn ets acts envs (id p) = true →
      ValidGuidedPolicy ets acts envs p

/-- On well-formed environments, a `ValidGuidedPolicy` is a valid policy. -/
theorem ValidGuidedPolicy.valid {ets : EntitySchema} {acts : ActionSchema} {envs : List TypeEnv}
    {p : Policy} (h : ValidGuidedPolicy ets acts envs p)
    (hndE : (ets.toList.map Prod.fst).Nodup)
    (hwf : ∀ env ∈ envs, EnvAssumptions env) :
    ValidPolicy ets acts envs p := by
  cases h with
  | mk _ hv => exact (validIn_iff hndE hwf).mp hv

/-- Raises `CondsOver.when`, so policies carry conditions more often, and lowers bodies generated
    dead. -/
def favorConditions (baseWeight : Nat) (ctorName : Lean.Name) (_outputIndices : List Nat)
    (_deriveSort : DeriveSort) (_scoreBadness : Nat) (_isRec : Bool) (_size : Nat)
    (_numBase _numRec : Nat) (_numRecCalls : Nat) : Nat :=
  match ctorName with
  | .str (.str _ "CondsOver") "when" => baseWeight * 3 + 1
  -- A body dead where it is generated is rarely live elsewhere.
  | .str (.str _ "CondBoolType") "ff" => max 1 (baseWeight / 4)
  | _ => baseWeight

set_option specimen.emitSound true in
set_option specimen.deferSound true in
set_option specimen.emitComplete true in
set_option specimen.deferComplete true in
set_option specimen.completeAllSorts true in
set_option specimen.completeDropUnreachable true in
set_option specimen.reachSimpAll false in
set_option basalt.walk.pruneDischarge false in
set_option specimen.parallelProofs true in
set_option specimen.parallelCodegen true in
set_option specimen.scoreType "Scoring.BudgetAwareScore" in
set_option specimen.weightModifier "Cedar.Validation.Relational.PolicyGen.favorConditions" in
derive_mutual
  generator (fun envs => ∃ p, GuidedPolicy envs p)

set_option specimen.emitSound true in
set_option specimen.deferSound true in
set_option specimen.emitComplete true in
set_option specimen.deferComplete true in
set_option specimen.completeAllSorts true in
set_option specimen.completeDropUnreachable true in
set_option specimen.reachSimpAll false in
set_option basalt.walk.pruneDischarge false in
set_option specimen.parallelProofs true in
set_option specimen.parallelCodegen true in
set_option specimen.scoreType "Scoring.BudgetAwareScore" in
derive_mutual
  generator (fun ets acts envs => ∃ p, ValidGuidedPolicy ets acts envs p)

end Cedar.Validation.Relational.PolicyGen
