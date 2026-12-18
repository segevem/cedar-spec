# Triage: Lean/Rust disagreement on the spelling of `action`

Finding from the 2026-12-18 runs of the validation and SymCC differential-testing targets.

## The disagreement
For a request, the Lean model substitutes the request's action literal for the `action` variable before it
typechecks or compiles a policy. The Rust implementation keeps `action` as `Var::Action` and compares expressions
as written. A policy that spells the same action once as `action` and once as the literal (for example a capability
established by `hasTag`/`has` on one spelling and used by `getTag`/`getAttr` on the other, or `if` branches whose
types are only compatible after the substitution) is therefore treated differently:

- Validation: Lean accepts, Rust rejects (unable to guarantee safety of an access to a tag or optional attribute, or
  "types are not compatible"). Rust accepts the same policies once `action` is replaced by each action literal.
- SymCC never-errors: Lean's and Rust's assertion sets are different terms (Lean's often `false` or a simplified
  term; Rust's a nontrivial `ite`/`eq` over the compiled `action`), but they are equivalent.

It needs a bare `action` variable in a condition, so it appears only with richer policies. Rates seen:

| arm | rate |
|---|---|
| plain guided derived arms (about 3 nodes per policy) | much less often (policies too small to contain it) |
| guided "extend" arm (about 10 nodes per policy) | validation: 33,793 of 439k attempts explained by it; SymCC: 80 violations in 433k attempts, all of this kind |
| fundep-derived generators | about 25x more often than the baseline generators |

## How it was classified
- Validation: a disagreement is "known action spelling" when Lean accepts, Rust rejects, and Rust accepts the policies
  with `action` replaced by each action literal. Those are counted separately (`known_action_spelling`; the first 20
  inputs saved as `known_*`) and the input is still treated as an ordinary valid input. Any other disagreement, and
  the opposite direction, remains a real violation. The probe of the extend arm had 0 real validation violations.
- SymCC: of the 80 violations of the extend probe, 63 were saved. Each saved input was compiled per request
  environment with both compilers; 89 (environment, policy) pairs differ syntactically. For every one of them,
  cvc5 answers unsat on "Lean's assertion set is not equivalent to Rust's", so the two term sets are equivalent. All
  80 violations are therefore this divergence, not a compiler bug.
- Earlier SymCC violations of the hybrid (21) and unguided (1) arms of the baseline run were not re-triaged against
  this explanation.

## Which side is "right"
Not decided here. The Lean behaviour follows from substituting the action first, which makes more policies valid;
Rust's validator is conservative on policies that mix the two spellings. Anyone comparing the two implementations
should expect this disagreement whenever generated policies contain a bare `action` next to action-dependent
accesses.

## Related
- `RESULTS-SUMMARY.md` (numbers), `docs/HANDOVER-2026-12-18.md` (open items), `ISSUE-size-split-starvation.md`.
