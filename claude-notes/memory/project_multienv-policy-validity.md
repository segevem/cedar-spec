---
name: multienv-policy-validity
description: "Investigation into multi-environment policy VALIDITY (vs single-env well-typedness) for the relational generator — strategies A/B/C, rejection-rate sweep, and a WORKING Specimen-derived minimal strategy B. Branch relational-typeof."
---

Follow-on to [[relational-completeness-proof]]. Question: does `HasType` (single `TypeEnv`) capture Cedar **validity**? NO — `Cedar.Validation.validate` = `typecheckPolicyWithEnvironments` runs `typeOf` over **all** `schema.environments` (Validator.lean:216–226; `Schema.environments` = product of each action's `appliesToPrincipal × appliesToResource`, sharing ets/acts, varying reqty), requires `⊑ .bool .anyBool` in every env, plus `checkEntities` + `allFalse`/impossiblePolicy. `HasType`≡`typeOf` is only the innermost single-env primitive.

**Three strategies to generate multi-env-valid policies from a single-constraint generator:**
- **A** generate-for-one-env + check-the-rest (rejection sampling; encode extra envs as check-mode premises).
- **B** lift `HasType` to a joint relation typing across ALL envs at once (per-env type vector; only request-variable rules + `and`/`ite`/`is` narrowing need real per-env logic — everything else lifts trivially). Valid-by-construction, complete incl. guarded/polymorphic policies.
- **C** meet/intersection env (sound, incomplete — misses dead-branch policies, fast).

**KEY MECHANISM (verified):** `typeOfAnd` (Typechecker.lean:96) `| .bool .ff => ok r₁.fst` — a statically-false LHS returns WITHOUT typing the RHS. And `is` on a disjoint entity type (`:134`) yields `.bool .ff`. So `principal is User && principal.age > 18` typechecks (to `.bool .ff`) in a `Guest` env — the guarded/polymorphic class is real and multi-env-valid. This class exists ONLY because of multi-env validity (in one env the guard is pointless), so single-env generation NEVER produces it.

**MEASUREMENTS (BudgetAware gen, divergent schemas, `caps=[]`):**
- Strategy A rejection is ~0.4–1.6% overall — but ONLY because the generator puts principal/resource in ~3–4% of outputs (operand poverty, see [[run3-operator-frequency]]).
- Conditional rejection among principal/resource-USING outputs: ~15–20% (rises with #envs: 15%@4env → 20%@9env); among attribute-ACCESSING outputs: ~50–66%. So A degrades sharply if the generator is biased toward request-var use. genLeak=0 (generator empirically sound); insensitive-rejections=0 (all cross-env rejection provably flows through principal/resource).
- Single-env generator emits the guarded polymorphic class **0%** (0/3000); it's structurally unreachable.

**WORKING ARTIFACT — minimal strategy B is Specimen-derivable (2026-08-26):** `CedarGen/Relational/Variants/MultiEnvBDemo.lean` defines mutual `HasTypeAllBool`/`HasTypeAllInt : Expr → EntitySchema → (pc rc : List EntityType) → Prop` (candidate principal/resource type sets; narrowing via `guardP`/`guardR` = `(principal|resource) is t && body` typed under `[t]`; int-attr gate `AllIntAttr` reusing DecOpt'd `MapContainsAttrs`+`MapContains`), then `derive_mutual generator (fun ets pc rc => ∃ e, HasTypeAllBool e ets pc rc)`. Derive SUCCEEDS (10 specs/10 components). Derived generator: **100% valid-in-all-envs**, produces guarded polymorphic class 2.7% (default weights; tunable via a favor-guardP weight modifier like BudgetAware's favorHasTag). Conventions that made it derive: output-arg-first, `∀`-bind all vars, premises-before-conclusion, reuse existing DecOpt'd relations, all generated fields bounded (types from MemList over pc/rc, attrs from schema walk — no free string/int gen).

**SCRATCH harnesses (uncommitted, branch relational-typeof):** RunMultiEnvReject.lean, RunMultiEnvSweep.lean, RunMinimalB.lean (hand-rolled B prototype, 13.7% polymorphic), MultiEnvBDemo.lean (the DERIVED minimal B — the keeper). Run via `lake env lean --run <file>` after scoped `lake build`.

**REMAINING for real B:** (2) extend grammar to all operators + weight modifier; (3) prove `HasTypeAllBool e ets pc rc → ∀ p∈pc r∈rc, ∃ bty cout, HasType e [] ⟨ets,acts,⟨p,_,r,_⟩⟩ (.bool bty) cout` (soundness, reuse per-env `hasType_sound`) + converse (completeness).
