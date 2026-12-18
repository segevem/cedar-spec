---
name: proof-golf-lessons
description: "What worked/didn't when golfing #1087's relational proofs (9.8k→7.5k lines) with parallel agents; techniques, rejected metaprogram tactic, cost of local elabs"
---

Golfed `Cedar/Thm/Validation/Relational/*` (Dec 2026): 9,828 → 7,520 lines, compile times flat or faster (typing files ~2× faster), no statement changes. Ran one `lean4:proof-golfer` agent per file in its own worktree (`cp -a .lake`), then merged files and a final dedup pass into `Relational/Lemmas.lean`.

Worked:
- `do_eq_ok` (Cedar.Thm.Data.Control) instead of `cases h : typeOf … | error | ok` + `rw` + `simp only [Except.bind_ok]`; a shared `ok_inj` for `.ok` results.
- `generalize hT : x.typeOf = T at h …` before `split`, so split substitutes into IHs (kills `rename_i heq` noise).
- Per-shape helper lemmas (unaryApp/binaryApp/hasAttr/getAttr) so many rule cases are one line; `list_rel_iff_forall` for nil/cons list relations.
- Replacing bare `simp [...]` over induction hypotheses with `simp only` + small lemmas — the main speed win.
- Small `rebuild`-style Meta elab (~20 lines, apply rule from case tag, close premises from a fixed lemma list) — CapsCongr 519→213 at same speed.

Didn't:
- Big per-rule metaprogram tactic for `hasType_sound` (~100 lines): −16 lines net, +50% compile time. Declaring any sizeable `local elab` in a large file costs ~1 s; placing it late costs more (waits for proofs above). Rejected.
- `nomatch h` inside `first | …` doesn't backtrack (logs error) — use `simp only [err, reduceCtorEq] at h` or put `nomatch` last.
- `local macro`s can cost seconds of wall time; always time against baseline.

**How to apply:** for future golf requests, give agents these techniques up front and a ≤10% compile-time budget; insist on statement-text checks against the base commit.
