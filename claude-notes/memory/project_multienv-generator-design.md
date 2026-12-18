---
name: multienv-generator-design
description: "2026-10-22 Specimen experiments designing the multi-environment policy generator — V9 \"joint conditions over live envs with splitting guards\" is the recommended relation; measured table V0→V9"
---

Experiments in the 4.34 test pair /tmp/st (old cedar, no extHasAttr; patched struct-fuel Specimen); sources + logs persisted at ~/multienv-experiments/ (Exp.lean…Exp7.lean, Run*.lean, run*_n2000.log). Schema `multiSchema`: view(User→Doc, ctx{ip,mfa}), edit(User|Group→Doc, ctx{ip}, memberOf view), share(User→Doc|Group, ctx{}) = 5 envs. Generators derived with BudgetAwareScore; checks use functional `DecOpt`s (ValidIn = validate over envs; BoolIn/NonFfIn = typeOf), justified by `validate_iff`/`hasType_iff_typeOf_ok`.

**Key findings:**
- Single-env guide (WellTypedPolicy env₀ then check): 73.7% accepted; 97.7% of rejections are *statically false everywhere* (free `bty` makes ~1/3 of `when` bodies `.ff`), not cross-env type errors. Fix = `when` body `NotFf`, `unless` body `NotTt` → 97.9%.
- Cross-env type-error rejection is concentrated in request-var-using conditions: 8–25% (0.1% without request vars) under lockstep (generate in env₀, check others).
- Joint design (V9, recommended): scope from env₀ (or `broad` = principal/resource `any`) → `Applicable envs scope app` (keep/drop by scope non-ff) → `JointConds9 app cs` threading *live* envs (`c₂` generated only over envs where `c₁` is not `.ff`, mirroring typeOfAnd short-circuit) → `CondBody9 envs body live` = `uniform` (generate in head, `AllBoolIn` rest, `LiveIn` filter) | `guardPrincipal`/`guardResource` (`x is t && b`) | `guardContext` (`context has k && b`), each guard required to EXCLUDE ≥1 env (`Split… ins (o :: os)`) — unrestricted guards nested to depth 8 vacuously (V6). Weight modifier favoring `JointConds9.when` ×3.
- V9: 99.9% accepted pre-check, checked generator 2.2k/s with 0.05% gen failures, principal/resource/context used in 44/32/22% of policies, 43% guarded, 36k cond nodes/2000.
- Specimen gotchas: `id`-wrap to pin data flow (scopes into `Applicable`, app into `JointConds`, sublists into inner `CondBody`) — without it Specimen picked schedules producing env lists/scopes (275 specs, missing `Arbitrary ActionScope`, `DecOpt (TypeEnv = TypeEnv)`); `ValidIn … (id p)` forces check mode.
- Remaining quality gaps: `lit.bool` ≈28% of nodes (HasType weights), `action` var ~7%, ~58% of policies live in exactly 1 env; guard forms limited (no `principal in g`, entity `has`, `||`/`ite`-polymorphism, `unless` in joint variant).
NEXT: port V9 relations to clean branch (relational DecOpt-free versions or keep functional checks), prove `JointPolicy9 → ValidPolicy` (or keep `ValidPolicy` as final check, soundness trivial). Related: [[relational-spec-pr-scoping]], [[multienv-policy-validity]], [[specimen-id-force-check-mode]].
