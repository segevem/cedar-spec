---
name: project_total-weight-hint
description: "Deferred design (user-approved, 2026-11-25): derived total programs should take a size HINT for weightModifier instead of a fixed specimen.totalWeightSize; scope + constraints"
---

Derived total programs (`TotalFor.run`, `DeriveTotal`) pick rules by a weighted `backtrack` (`Total.orElseW`). For now (option b) the weights are the weight function + `weightModifier` evaluated at a FIXED size `specimen.totalWeightSize`, clamped `max 1`. The user wants eventually (option a): `TotalFor.run` takes a `hint : Nat` — the calling sized generator's size — used ONLY for weights (never gating), decremented on recursive calls (saturating), weights `max 1 (modifier base … size:=hint …)` so no rule is ever unreachable and `run_holds` stays exact for every hint.

**Why:** `weightModifier` is a user function of base weight AND size; size was the user's lever on term-size probability. User: "size 0 should not lead to failure" — hint must be a distribution seed, not fuel.

**How to apply (scope found):** class + helpers (any/all/nonempty/runD pass 0) ~30 lines; callers (MExp passes caller size, adapters, TotalLaws walk rules, floor nonempty, tests) ~40; DeriveTotal programs (hint param, `hint - 1` on recursion, premise searches pass hint, checkers→enum pass 0, runtime weight terms) ~60; laws (binders, calls, `arity` +1 for enum, strong-induction motive) ~50; `mprByRec` builds Exprs directly — thread hint as quantified arg or disable for enumerators first. Size-change analysis unaffected (hint is not a relation input). Documented also in Specimen `Docs/Generator-config.md`. Related: [[scheduling-time-totality]].
