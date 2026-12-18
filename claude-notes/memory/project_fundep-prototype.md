---
name: fundep-prototype
description: Specimen `@[specimen_fundep]` prototype (2026-12-14) — premise rewrite + shared-first-call hoisting in matchTrees leaves; toy 10–20× faster & complete; worktree ~/pr-stack/specimen-fundep (exp/fundep, uncommitted)
---

User asked (2026-12-14) to implement the fundep design (~/sv3/tmp/inv/fundep-design.md) and test at increasing scale.
Worktree `~/pr-stack/specimen-fundep` (git worktree of ~/specimen, branch exp/fundep, base 5954cd7 + cedar-recv's
package patch ~/sv3/tmp/inv/bak/specimen-pre-fundep.patch). cedar-recv's own Specimen package untouched.
Run scratches with `bash ~/sv3/tmp/inv/run_with.sh ~/pr-stack/specimen-fundep <abs file> <abs out>`
(needs `lake build Specimen Specimen:shared` in the worktree; absolute paths — script cd's).

Code: `Specimen/Fundep.lean` (tag attr, `depsOf` parses `R a… → R b… → aⱼ = bⱼ`), options `specimen.fundep`
(off) / `specimen.fundepShare` (on). `fundepRewrite` (DeriveConstrainedProducer, generator only): premise whose
determinants use only conclusion inputs gets each fully-bound dependent arg replaced by fresh `fd_k_j` +
premise `a = id fd` (id keeps the eq from producing it). Hoisting: `fundepSplit/fundepGroups/fundepBranch` in
`trieTerm` leaves (inductive pool, Basalt): rules with same Match/Check prefix + same first SuchThat (outputs
renamed `__fd{i}`) → one branch, weight = sum, call once, inner backtrack over arms (weights with full-rule
numRecCalls). Shared call gets size' (not the split part).

Toy (~/sv3/tmp/inv/fd/toy_*.lean, HT e ty k): off 63–283 ms, 279–295/300 typed; rewrite only 12–47 ms 300/300;
rewrite+share 6–14 ms 300/300. Gap: `andAny` schedules b first so it doesn't share (scheduler group step not done).
Cedar scale: EG_fd.lean (expression-in off vs on), PG_{caps,base}_{on,off}.lean (gap-1 gentime) — see results.
