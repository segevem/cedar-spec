---
name: checker-soundness-interim
description: "Derived-checker soundness via check_hyps (W.checkSound) is a STOPGAP; the real design is the user's generic checker interpreter decRel/decRelS (CheckerInterp.lean) + the emitted-checker bridge pattern of DerivedCheckerSoundness.lean"
---

2026-11-02: to get Cedar ExprGen's `emitSound` through, I added (wf-measure worktree, uncommitted)
`Specimen/Correctness/CheckHyps.lean` (`check_hyps` reads `X = .ok true` runs of the emitted
`Except` checkers by fuel induction) and `CheckSoundOf.lean` (`W.checkSound` per derived checker
block, via `specimenCheckSoundHook`; generator leaves run `check_hyps` before `ctor_leaf`). A
`check_false` (refutation) prototype is parked in `~/relpr/ckproto/CheckFalse.lean`.

**Why stopgap:** the user's design is that checkers are their own thing, *interpreted* (not treated as
enumerators, and NOT Basalt `Graded` — user explicitly rejected that): `Specimen/Correctness/CheckerInterp.lean`
`decRel`/`decRelS` = fuel iteration of a one-level `CheckerStep`, with generic `decRelS_sound`,
`decRelS_refute`, `decRelS_complete`, `decRelS_decisive`, and `stepBacktrack_*` reducing them to
per-constructor branch obligations. `SpecimenTest/Correctness/DerivedCheckerSoundness.lean` is the
worked pattern on a real emitted checker: transcribed `sortedStep` (size-indexed; size-0 recursive slot
is a `throw`; side conditions at `initSize`), bridge `aux_dec_eq : W fuel i sz xs = decRelS …`, then
the four properties via `decRelS_*`. User also wants checker *cost* to be reasonable-about this way.

**How to apply:** after ExprGen proves, automate that pattern (like `StepOf`'s `#specimen_step` /
`eq_genRelB` for generators): extract each derived checker's step, emit the bridge, discharge the
one-level Step obligations, and get both checkSound and refutation from `decRelS_*`; then delete
check_hyps/check_false. Reuse `Combinators.lean` lemmas. Related: [[relational-soundness-proof]].

**2026-11-02 evening (runs 33–39), ExprGen HasType block CLOSED:**
- Mutual enumerator+checker components (e.g. HasTypeRecord/ExtCall/List checkers + HasType_4 … enumerators) need a JOINT fuel induction: `proveCheckSound items facts (gens := enumerators)` in CheckSoundOf (named holes `?w0..`, `case wi =>` per worker). emitSpecComponents: `joint` flag → searchFinds first, joint sound+checkSound, then searchSound.
- check_hyps reads `Specimen.searchWorker (W …) k = .ok true` via `W.searchFinds` + an ih `Obs.spec succObs` fact + `search_accepts`. Fact types must be `instantiateMVars …|>.consumeMData` before `forallMetaTelescope` (else "no soundness fact").
- ctor_leaf fixes: split Prod locals at depth 0; normalize ONLY `(!decide p) = true` (`not_decide_eq_true_iff`) — normalizing all `!b = true` breaks @[specimen_check] laws (stated in `!` form); closePremises matches uniquely-matched Prop premises first, never data witnesses. PITFALL: `if n == 1 && (← tac) then` runs `tac` unconditionally (lifted ←).
- Laws must use NAMED Bool tests (`bothLitB`, `isActionLitMemB`, …): inlined `match` = different matcher constants in instance vs law → never unify.
- Generic facts `succ_enum_eqRight/Left` (EnumFor `x = t`), and unfold_arbitrary unfolds instEnumForEq* for searchFinds.
- Never `lake build` wf-measure while a run_u.sh ExprGen run is live (it loads wf-measure oleans); after Debug.lean changes rebuild ALL Specimen + cedar InstanceLaws or lean crashes "incomplete case".
- **Run 42 (2026-11-02 ~19:15Z): ExprGen RequestVars FULLY PROVED** — sound 92/92, floor 86/86, check 13/13, search 53/53, axiom audit 445 theorems standard-only, 0 file errors, ~12.5 min. Floor fixes: `alignFloorAtoms` in SplitLaws (assert defeq copies of hyps with goal's floor atoms; collect closed terms only), expand `hps` split-sum before omega. TEMP axiom-audit `#eval` appended to cedar-perf ExprGen.lean (remove before commit; backup relpr/bak-joint/ExprGen.lean.pre-axcheck).
