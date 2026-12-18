# Where the results were (internal paths removed)

All of these were local scratch directories or object-storage prefixes that are not part of this
branch. Only what each item was is recorded.

| What | Form | Notes |
|---|---|---|
| Cloud run 2026-12-18, validation and SymCC DRT, 6 arms x 15 reps, 30 min probe | plots, JSON, SUMMARY table (local); corpora and results (object storage `__S3_BUCKET__`, prefixes `{val,symcc}-20261218-30m-b-{probe,collect}`) | baseline generators, no fundeps |
| Live operator counts, validation arms | markdown tables plus a small Rust counting tool (local) | counts nodes the validator checks |
| Nightly 12 h corpus feature tables (syntactic and live) | TSV (local) | |
| Lines only the handwritten generator reaches | JSON (local) | from the validation run |
| Derived-vs-hw coverage comparison on the nightly corpus | text summary (local) | see project_nightly-vs-f-coverage.md |
| Size-split starvation probes | Lean probe files and their output, Rust decoder, aggregator (local) | see ISSUE-size-split-starvation.md |
| Record ==/if schedule dumps | derivation output (local) | |
| Earlier cloud runs (Aug 2026 onwards) | object storage `__S3_BUCKET__`, prefixes named `ci-run-*`, `val-*`, `symcc-*` | |
| Guided `extend` arm, validation and SymCC (15 reps; probe and collect) | plots, JSON (local); corpora in object storage | see RESULTS-SUMMARY.md section 2 |
| Mask falsification of the 2026-12-18 run | per-target reports and level tables (local) | 0 lines falsified; RESULTS-SUMMARY.md section 3 |
| SymCC violation triage (saved violations, term dumps, cvc5 checks) | local | SYMCC-TRIAGE.md |
