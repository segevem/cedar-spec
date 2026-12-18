---
name: guided-policy-completeness-fix
description: GuidedPolicy completeness (item 5, 2026-12-14): 4 gaps found by mutation search, gaps 2/3/4 fixed in cedar-recv (uncommitted), gap 1 (caps across conditions) implemented as caps-chunk lists, derive 31 s; root cause of derive hangs = speculative dep derivation
---

Branch exp/recvpath in ~/pr-stack/cedar-recv, all uncommitted. Backups ~/sv3/tmp/inv/bak/pol/.

Gaps vs `validate` (found with `gendiag guidedmem`/`guidedmut`, a Bool mirror of GuidedPolicy + validity-checked mutants of hw and our policies):
1. caps from one condition don't reach the next — IMPLEMENTED 2026-12-14 (measuring): `LiveEnv := TypeEnv × List TCaps` (chunks, latest first, `CapsFlat`/`CapsAppend`), `CondLive` split per outcome (whenLive/whenDead/unlessLive/unlessDead) so HasType's `cout` goes straight into the conclusion, `KeepLive`/`BoolOf`/CapMerge removed; AfterGuard pushes HasType's cout. Backup of hanging id-wrap version: bak/pol/PolicyGen.lean.caps-idwrap.
2. uniform needed head env non-ff — FIXED: `EnvIn envs env`, any `CondBoolType` (ff weight 1/4).
3. no action substitution — FIXED: generate substituted `body'`, `UnsubstAction act body' body` (lit→`action`, also keeps `action`), boolTypeIn types `substituteAction`.
4. `action is T` scopes — spec FIX: `ParsedActionScope` premise in `ValidPolicyStrict` + strict theorems take it; Thm file can't build on this branch (Relational/Lemmas.lean broken by TCaps), unverified.
Checks merged into `LiveEnvs k envs (id body) (l :: live)` (DeadIn = Boolean and not live).

Result: mutation check 0 misses except caps (gen 192, hw 9). 49/4000 generated policies are outside the old relation. Gen time 30.3 s vs 31.1 s / 16k policies; validIn pass 94.9%. Policy-env ff share unchanged (~68%).

**Pitfall:** `EnvIn envs env` + `HasType … env` hung the derive (>2 h, schedule search tries HasType modes producing env; searchLimit doesn't help). `id env` in later premises → 35 s. Bisect harness ~/sv3/tmp/inv/pgtest/ (B0 old 30 s).
**Derive-hang root cause (2026-12-14, confirmed):** any premise consuming HasType's OUTPUT caps (`cout`) in the same rule — even `CapsSame (id cout) c'` — makes autoDeriveDeps derive the whole HasType block in a mode with cout GIVEN (no such mode exists) just to score the losing order "fabricate cout first"; ~10 min per rule, discarded. `id` does NOT forbid an order, it only makes it score worse (the var is generated arbitrarily first). Consuming `ty` is cheap because the ty-given mode exists. Proof: same rule with `specimen.autoDeriveDeps false` derives in 2 s. Fix pattern: put HasType outputs straight into the conclusion. emitTotal/matchTrees not the cause. Pins (`run_cmd Schedules.PinnedOrders.install …`): key format verified via getChosenOrders (outputIndices [3], .Generator) but my multi-line run_cmd failed to parse — untested.
**Harness pitfall:** `lake env lean` scratch files lack CedarGen's leanOptions (`weak.specimen.emitBasalt`, `weak.specimen.matchTrees`) and nativeLibs → use ~/sv3/tmp/inv/pgrun.sh (reads lakefile nativeLibs). `SPECIMEN_TIMER_LOG` only writes after components finish.
**Runtime hang of gap-1 (2026-12-14):** caps-chunk version derives (31 s) but `gentime` hangs: HasType's expression-in GENERATOR (x c env → ty cout) is guess-and-check — rules check subterms at constant types via the ty-given mode (`not`: tt/ff/any each re-type x₁; `<`: int/datetime/duration), some draw a random type then check (hasAttrRecord, EqEntityDiff, EqNonLitLub) → cost multiplies per depth. Fix in progress = Specimen fundep prototype [[fundep-prototype]].
