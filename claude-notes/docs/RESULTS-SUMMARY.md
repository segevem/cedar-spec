# Results summary (2026-12-18 cloud runs; redacted)

All numbers come from probe, collect and coverage runs of the experiment harness (`cedar-drt/coverage/` in the
harness branch). Cloud identifiers and local paths are removed; plots, JSON and corpora are not part of this branch.
The runs used the BASELINE derived generators (no `CedarGen.Relational.Fundeps`). The fundep-derived generators are
proved but about 11-26% slower per attempt, and expose the Lean/Rust action-spelling divergence (see
`SYMCC-TRIAGE.md` and the validation section below) about 25x more often; they were not in these runs.

Terms: "scoped lines (L3)" are validator source lines covered after removing error-path, annotation and template
lines and keeping masks that survived falsification; "L0" keeps the error lines; "3-paths" is the number of distinct
3-edge control-flow paths covered; "mean nodes" is the mean AST size per policy of the corpus.

# 1. Baseline run: handwritten vs derived, 30-minute probe, 15 reps per arm

Caveats: SymCC hw-guided rep 02 INVALID (collect guard), 14 reps; 30 min not the planned 1 h; Cedar nightly-style comparison not included.


## validation DRT

| arm | reps | attempts (median) | valid (median) | valid per s | DRT violations (probe, sum over reps) | scoped lines (L3, median) | L0 (with error lines) | all lines | 3-paths (mean) | unique inputs (mean) | mean nodes |
|---|---|---|---|---|---|---|---|---|---|---|---|
| derived-unguided | 15 | 306,701 | 306,683 | 170 | 378 | 2248 | 2248 | 5489 | 6855 | 198,342 | 12.7 |
| derived-guided-normalized | 15 | 5,407,512 | 5,407,212 | 3004 | 11,544 | 2182 | 2182 | 5393 | 1806 | 169,568 | 3.2 |
| derived-hybrid-normalized | 15 | 2,128,599 | 2,127,113 | 1182 | 12,707 | 2200 | 2200 | 5412 | 3097 | 173,903 | 4.9 |
| hw-guided | 15 | 1,200,065 | 954,543 | 530 | 0 | 2594 | 2921 | 6843 | 3029 | 201,883 | 31.3 |
| hw-unguided | 15 | 8,783,950 | 205,689 | 114 | 0 | 2556 | 2882 | 6749 | 2189 | 164,887 | 14.3 |
| hw-welltyped | 15 | 1,255,897 | 1,106,710 | 615 | 0 | 2313 | 2403 | 6108 | 2392 | 135,563 | 18.0 |

## SymCC never-errors

| arm | reps | attempts (median) | valid (median) | valid per s | DRT violations (probe, sum over reps) | scoped lines (L3, median) | L0 (with error lines) | all lines | 3-paths (mean) | unique inputs (mean) | mean nodes |
|---|---|---|---|---|---|---|---|---|---|---|---|
| derived-unguided | 15 | 288,065 | 288,062 | 160 | 1 | 2083 | 2084 | 2465 | 6736 | 185,666 | 12.7 |
| derived-guided-normalized | 15 | 4,756,578 | 4,756,564 | 2643 | 0 | 2037 | 2037 | 2400 | 1851 | 155,608 | 3.7 |
| derived-hybrid-normalized | 15 | 1,846,151 | 1,845,969 | 1026 | 21 | 2085 | 2085 | 2451 | 3117 | 153,309 | 5.1 |
| hw-guided | 14 | 1,216,991 | 1,135,347 | 631 | 0 | 2067 | 2069 | 2428 | 1972 | 186,335 | 15.0 |
| hw-unguided | 15 | 6,173,381 | 1,344,643 | 747 | 0 | 2059 | 2061 | 2425 | 3801 | 1,194,856 | 15.8 |
| hw-welltyped | 15 | 834,926 | 799,600 | 444 | 0 | 2062 | 2062 | 2421 | 1753 | 136,883 | 14.9 |

## getTag (validation, share of policies, all reps; syntactic)

| arm | any getTag | guarded by hasTag | unguarded |
|---|---|---|---|
| derived-unguided | 0.281% | 0.177% | 0.107% |
| derived-guided-normalized | 0.021% | 0.020% | 0.001% |
| derived-hybrid-normalized | 0.053% | 0.042% | 0.012% |
| hw-guided | 0.564% | 0.001% | 0.564% |
| hw-unguided | 0.128% | 0.000% | 0.128% |
| hw-welltyped | 0.039% | 0.000% | 0.039% |

hw-guided getTag grows over the run (median over 15 reps by quarter: 0.075% -> 0.33% -> 0.60% -> 0.86%), all unguarded; the validator rejects them (UnsafeTagAccess in 0.52% of hw-guided inputs).



Heading of the source table: "hw" is the handwritten Rust generator; "derived" is the Specimen-derived generators.
Plots and JSON per arm (over time, levels, coverage, features) were produced locally; the corpora and results are in
object storage (`__S3_BUCKET__`), prefixes `{val,symcc}-20261218-30m-b-collect/results/`.

# 2. Guided "extend" arm (derived-guided-normalized-extend), same harness, 15 reps

The plain guided derived arm produces tiny inputs (mean 3.2 / 3.7 policy nodes): the normalized mutator re-encodes
every input as the canonical form of its draws, and draws past the end read the simplest constructor. The extend
variant is the guided arm that avoids this: it gives larger policies (about 10 nodes) and more distinct paths.

| target | arm | scoped lines (L3) | L0 (with error lines) | 3-paths (mean) | mean nodes |
|---|---|---|---|---|---|
| validation | derived-guided-normalized (plain) | 2,182 | 2,182 | 1,805 | 3.2 |
| validation | derived-guided-normalized-extend | 2,359 | 2,501 | 4,180 | 10.0 |
| SymCC never-errors | derived-guided-normalized (plain) | 2,037 | 2,037 | 1,851 | 3.7 |
| SymCC never-errors | derived-guided-normalized-extend | 2,080 | - | 4,146 | 10.1 |

(For comparison, the best handwritten arm in section 1 has L3 2,594 and 3-paths 3,029 on validation; on SymCC L3
2,067 and 3-paths 1,972 for hw-guided, 3,801 for hw-unguided.) The L3 of the extend arm on validation is +177 over
the plain guided arm; its L0 is 2,501 against the handwritten 2,921. (Plain-guided 3-paths: 1,806 in the section 1 table, 1,805 in the extend comparison.)

## Probe of the extend arm
| target | attempts | valid per s | violations | notes |
|---|---|---|---|---|
| validation | 439k | 244 | 0 real | 33,793 inputs explained by the known action-spelling disagreement (counted separately, `known_action_spelling`) |
| SymCC never-errors | 433k | - | 80 | all action spelling; 63 saved; cvc5 reports unsat for the disequality on all 89 differing pairs (terms are equivalent) |

The extend arm is where the divergence shows up most, because it needs the bare `action` variable in a condition and
the richer policies contain it more often. See `SYMCC-TRIAGE.md`.

# 3. Mask falsification (validation and SymCC, 15 reps x 6 arms, 30-minute run)

Nothing was falsified on either target: for every feature the kept masks equal the candidates, so the levels L0..L3,
the L3 numbers and the arm ranking are unchanged.

| target | feature | candidates | falsified | kept |
|---|---|---|---|---|
| validation | annotation | 117 | 0 | 117 |
| validation | template | 860 | 0 | 860 |
| validation | error | 6,441 | 0 | 6,441 |
| SymCC | annotation | 117 | 0 | 117 |
| SymCC | template | 860 | 0 | 860 |
| SymCC | error | 6,441 | 0 | 6,441 |

Evidence: the F-free reps of the derived arms and of hw-welltyped were replayed in full, plus 20,000 sampled inputs
from the other handwritten arms; the falsified count was 0 at 5k, 10k, 15k and 20k samples. Positive controls (every
rep counted as F-free) falsify lines as expected (validation 7 / 101 / 332 for annotation / template / error; SymCC
0 / 0 / 2), so the method can falsify. The sampling path alone finds 309 of the 332 error lines.
