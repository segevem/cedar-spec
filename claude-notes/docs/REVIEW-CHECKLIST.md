# What to review in these branches (written 2026-12-18, before pushing)

These branches were prepared quickly on the last day of an internship, mostly by Claude agents, then redacted and
scanned for internal identifiers (account ids, bucket names, instance ids, internal hosts and tools, IAM and profile
names, local paths, keys: 0 hits in the pushed content; the only hits are ones the upstream tree has too). Nothing
below was compiled in the pushed trees. Please review before relying on them.

## Branches (on this fork)
| branch | what it is | base |
|---|---|---|
| `cedar/relational-spec-v2` | the relational validator specification and its ported proofs (#1087) | upstream main `0bc0fb68` |
| `cedar/relational-gen-v2` | the derived generators and their proofs (#1088), with `Fundeps.lean` | the spec branch |
| `drt/harness-2026-12` | the differential-testing harness, runbook and scripts | the gen branch |
| `claude-notes/2026-12` | these notes | upstream main `0bc0fb68` |

## Things that were NOT verified
1. **Builds.** No `lake` or `cargo` build was run on the pushed trees. The Cedar branches pin Specimen at
   `https://github.com/strata-org/specimen` rev `0e61b44e3fb3a5a45750cf64326ff56cde903b1f` (branch
   `stack/pr32-fundep-proofs`). The same configuration built and passed the proofs in a scratch tree (ExprGen 984 laws,
   PolicyGen 128, standard axioms only), but the pushed trees themselves are untested. Run `lake build CedarGen
   CedarGenProof` first.
2. **The harness with fundeps.** `drt/harness-2026-12` imports `CedarGen.Relational.Fundeps` (the fundep-derived
   generators). The recorded measurements were taken with the baseline generators (no fundeps); fundeps make
   generation about 11-26% slower per attempt and expose the Lean/Rust action-spelling divergence about 25x more often.
   Rerun before comparing. Removing that one import in `ExprGen.lean` reproduces the baseline.
3. **Harness Rust changes** (the action-spelling classifier, SymCC extend target, packaging fix) compile in the working
   trees they came from, not in the pushed squashed commit.
4. **The runbook scripts**: only dry runs and read paths were tested (see `runbook/TESTED.md`); every `CONFIRM=1` path
   (network up/down, launch, stop) was not exercised from the runbook.

## Things to read before sharing wider
1. `memory/project_pr-stacks-2026-11.md`, `project_specimen-pr-review-2026-12.md`, `project_pr-review-docket-2026-11.md`
   discuss review comments and name a reviewer's GitHub handle. Check the wording, or delete them.
2. Commits carry the author's name and work e-mail, and the spec commit a DCO sign-off. Re-author before any upstream PR.
3. Three small binary protobuf fixtures in `runbook/scripts/drt/sample_violations/` (delete if you want no binaries).
4. The AWS launch scripts describe how the cloud runs were set up (no identifiers, but the structure: NAT gateway, SSM,
   launch/stop/terminate). Decide whether you want them public.
5. The notes are working memory, not documentation: some entries are superseded by later ones; dated entries win.

## Open work (not in any branch)
- **Specimen review fixes.** The second round of review fixes for the open Specimen PRs (#92-#103, layers #104-#107)
  are on `strata-org/specimen` branch `backup/review-fixes-2026-12` (tip of a rebuilt chain on top of main), not on the PR
  branches. The PR branches diverge from it (rebuilt history). A safe way to land them without rewriting history:
  merge-forward (each `stack/prN` = old tip + the new tip of the branch below + that PR's "Review of #N" commit), so
  every push is a fast-forward and the Cedar pin stays reachable. A preparation of this was started in `~/pr-stack/land/`
  on the author's machine (unfinished at the time of writing). Replies for those fixes are drafted but not posted.
- **Live counts and operator tables** (checked nodes per operator, per extension function) are in `docs/RESULTS-SUMMARY.md`
  and the runbook (`scripts/analysis/livecount`).
- **Triage still open:** the 21 SymCC hybrid and 1 unguided violations of the first run were not re-triaged against the
  action-spelling finding (the extend run's 80 SymCC violations were: all action spelling, see `docs/SYMCC-TRIAGE.md`).
- **Known divergence to report upstream:** Lean's `typecheckPolicy` substitutes the request's action literal for `action`
  before typechecking; Rust keeps `Var::Action`, so capability keys and `if` branch typing differ. Draft issue text is in
  `docs/SYMCC-TRIAGE.md`.
- **Decisions:** whether to land the fundep generators in the submitted #1088 (proved; slower; more divergence reports),
  and the size-split starvation fix (late split or correct floors in Specimen; see `docs/ISSUE-size-split-starvation.md`).
