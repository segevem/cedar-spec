---
name: specimen-test-policy-properties
description: "How to test Cedar policy properties over well-typed inputs with specimen_test + a relational (req,es) generator; Specimen scheduling fixes"
---

Goal: use Specimen's `specimen_test` command to test properties about Cedar policies (equivalence, never-errors — symcc-style properties) over *well-typed* requests+entities.

## Files (cedar-lean/CedarGen/Relational/)
- `RequestEntities.lean` — derivable relational spec `WellTypedRequestAndEntities env req es` generating a *minimal* store (principal + resource + all declared action entities). Structural style like [[functional-to-relational-pitfalls]]. Helpers: `UIDForType`, `ValueConforms`, `RecordConforms`, `EntityAttrsForType`, `ActionEntities`.
- `RequestEntitiesTest.lean` — derives the generator; `specimen_test` soundness property: relation ⟹ functional validators (`instanceOfRequestType`/`instanceOfSchema`). User owns this file (added all the `Shrinkable` instances).
- `PolicyPropertyTest.lean` — demo: schema `E{foo:Bool,bar:Bool}`, tests `principal.foo && resource.bar ≡ resource.bar && principal.foo` (PASSES on well-typed inputs) + a control inequivalence that finds a counterexample.

## Ground truth = functional spec (user rule)
The relational spec is a **generator/sampler only**. Well-typedness truth is the functional Lean spec (`Cedar.Validation.instanceOf*`, `evaluate`, `typecheckPolicy`). Always validate generated samples against it — `specimen_test (∀ req es, Relation env req es → functional... = true)` tests exactly "relation implies function."

## Two Specimen scheduling fixes that unblocked generation (both needed under multiOutput)
1. **Mixed bound/fresh var in a premise argument** (pitfall #7). `IsValidEntityUID ents ⟨pty, eid⟩` (pty bound, eid fresh) gets scheduled as a CHECK with `eid` never generated → dead-end. Fix: a helper whose OUTPUT is the whole `EntityUID` — `UIDForType ents ety uid` builds `⟨ety, eid⟩` in the conclusion (ety input, eid generated).
2. **Free intermediate output filled arbitrarily.** `Lookup ents ety attrsTy` (checker) + `RecordConforms ents attrsV attrsTy` let the scheduler *generate* a random `attrsTy` via RecordConforms' multi-output and then check the lookup (never matches) → dead-end. Fix: FUSE lookup+conformance into one inductive (`EntityAttrsForType`) so the attr-*type* list is bound by **destructuring the input schema entry** (`Map.mk attrsTy`), never a free existential. `specimen_test` forces `multiOutput:=true`, so this must hold without relying on `multiOutput:=false`.

## Practical knobs
- Scoring: `Scoring.BudgetAwareScore` is NOT in the pinned Specimen version — use `Scoring.BoundedGradedScore`.
- Shrinking: `specimen.shrink` (default true), `specimen.shrinkBreadth` (8), `specimen.shrinkDepth` (100) — raise breadth/depth for more-minimal counterexamples.
- Ext values: don't `Arbitrary Ext.*` (yields ill-formed IPs/datetimes) — deferred; later reuse `Valid{Decimal,Datetime,Duration}` string generators.
- `Map.find?` is linear (no sortedness needed) — unsorted `Map.mk` in conclusions is fine as long as keys are unique (walk the declared schema).
- A counterexample makes `specimen_test` log an error (exit 1); wrap in `#guard_msgs (error, drop info, substring := true)` to keep a build green (Specimen's own TacticTest convention).

## Build
`lake build CedarGen.Relational.<Module>` from cedar-lean builds one module in isolation (CedarGen.lean root pulls in expensive test files, so don't add these there). bg-isolation disabled via `.claude/settings.json` (`worktree.bgIsolation:none`) because `require specimen from "../../specimen"` breaks under a worktree.

