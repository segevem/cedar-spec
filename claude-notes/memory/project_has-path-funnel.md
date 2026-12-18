---
name: has-path-funnel
description: "`x has a.b` (extHasAttr) generation funnel, bottleneck = start type chosen blind; HasPathStart/HasPathNames design; id pitfalls that caused hangs (2026-12-14)"
---

Work in ~/pr-stack/cedar-recv (uncommitted, branch exp/recvpath). Diags: `gendiag exthas gen|file`,
`exthasprobe` (CedarGenDiag.lean); hw valid corpus ~/sv3/tmp/hwdump/valtd{1,2}.frames. Results in
~/sv3/tmp/inv/sweep/*-<variant>.txt; backups ~/sv3/tmp/inv/bak/{pre-exthas,pre-deep,deep}.

Findings (size 8, per 1000 policy-envs, live):
- hw valid corpus has only 1.5 paths, 0.31 declared length ≥2; its 0.035/policy is in impossible/ill-typed.
- Ours before: 57 paths, 53 length-1 (dup of `has`), 0 declared deep. Weights ×4 → 258 / 3.0 deep.
- PathKeyNext (walk only through record/entity attrs) was a WRONG guess: 3.0 → 3.4.
- Real bottleneck MEASURED: start ("receiver") type chosen before the walk, ~85% have no 2nd step.
  Hint rule extHasAttrDeep (schema PathRoot first) → 21.4 deep, +10% gen time; user rejected hint rules.
- User's framing: schema = graph, path = walk; fix ordering, not add rules.

Design adopted (user OK'd, "descriptive names"): extHasAttr premises `HasPathStart x c env ty a as`
(ctors fromRequestVar ×6 / fromEntityType ×3 [schema ety first] / fromAnyExpr ×1, complete alone)
then chain with names given; `HasPathNames` = type-only walk (lastDeclared, lastUndeclared,
firstUndeclared, throughAttr); `RequestVarType`.

**Pitfalls (each caused a full hang):** (1) HasPathNames with ty OUTPUT enumerates all types
(lastUndeclared unconstrained) → need `id ty` in its premise; (2) GENERATOR modes (not enumerators)
chose chain-first, fabricating x₁/ty₁ then checking HasPathStart → explosive LubRecord checks →
need `id` on x₁ ty₁ a as in the chain premise. Always check `## generator` blocks, not just enumerators.

Build: ~11 min per Typing change (ExprGen derive 395 s + C 73 s + CedarFFI.Generate 111+131 s).
gendiag now imports CedarGenDiagGen (light copy of schema/policies) instead of CedarFFI.Generate.

**State 2026-12-14 (pathstart6, current tree):** joint step relations `RequestVarStep`/`EntityTypeStep`
in Typing; checkers derived early in `CedarGen/Relational/PathStartSteps.lean` + hand-written
`ofCandidates` TotalFor (high priority) over `entityAttrEdges`/`requestVarEdges` (mem lemmas sorry).
Derived `TotalFor.run` of a multi-premise total relation does NOT backtrack across binds in a random
gen monad (dead end after the bind → fail); `ofCandidates` = one choice point → works. User rejected
switching Specimen to `TotalFor.uniform`.
Result: deep declared 12.4/1000 (hint rule 21.4), 59% of paths deep, but total paths 101 (hint 317).
OPEN: low total — suspect fromRequestVar/fromEntityType (×9 of ×10 weight) fail in schemas without a
continuing edge and abandon extHasAttr instead of falling back to fromAnyExpr; measure per-ctor success.

## Plain `has` absent share (item 3, 2026-12-14)
- Ours 421 absent-ff per 1000 policies vs hw 10.7. 297 of them are the right operand of an ff `&&` (`C && x has a`).
- 67% of our policy-envs type the whole policy as ff (hw: 4.8%; hw is 93% tt). 312/421 absent-ff `has` are in envs where the policy is ff, so they are the multi-env splitting guard, by design.
- In envs where the policy is live, absent share is 25% (108 absent / 318 found) vs hw 3%.
- The diag lines are `has1 env:`, `policy-env:` and `ffnode:` in CedarGenDiag exthasReport (withParT labels and/or side + type). Results in sweep/exthas-andsplit.txt and exthas-hw3.txt.
- pathstart9 (PathType on undeclared ctors): found=false probe errors 1132 → 0; funnel unchanged (149 total, 24.5 declared length≥2, 31.1 s).
- runround.sh's `until ! pgrep -f gendiag-$v` matched its own caller's command line and hung; replaced with `wait`.
