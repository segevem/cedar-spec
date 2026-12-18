# Notes from the Cedar generator / relational-spec work (Dec 2026)

Technical working notes (Claude-assisted project memory), redacted for publication. Cloud account,
bucket, instance, role and profile names, internal hostnames and tool names, and personal local
paths are replaced by placeholders:

`__AWS_ACCOUNT_ID__`, `__S3_BUCKET__`, `__INTERNAL_RESULTS_BUCKET__`, `__EC2_INSTANCE__`, `__AMI_ID__`,
`__AWS_RESOURCE_ID__`, `__IAM_ROLE__`, `__AWS_PROFILE__`, `__INTERNAL_GIT_HOST__`, `__INTERNAL_ANALYZER__`,
`__INTERNAL_ANALYZER_PKG__`, `__INTERNAL_FUZZING_TOOL__`; `~/` stands for the author's home directory and
`<fork-user>` for the fork's GitHub user. Paths like `~/pr-stack/...` or `~/sv3/...` were local scratch
trees and are not part of any branch.

Generators measured: the harness numbers in `docs/RESULTS-SUMMARY.md` are for the baseline derived generators
(`ExprGen.lean` without `import CedarGen.Relational.Fundeps`; the harness branch imports it, so rerun before comparing). The fundep-derived
generators are proved but slower per attempt (about 11-26%) and expose the action-spelling divergence about 25x more
often (see `docs/SYMCC-TRIAGE.md`, `project_unconditional-fundep`).

The notes record what was tried and measured; some entries are superseded by later ones (each file
is dated where it matters). Branch and commit ids refer to local trees.

## docs/
- `docs/REVIEW-CHECKLIST.md` READ FIRST: what was and was not verified, what to review before sharing, open work
- `docs/HANDOVER-2026-12-18.md` final state and open items
- `docs/ISSUE-size-split-starvation.md` write-up of the isInRange / record ==/if starvation
- `docs/RESULTS-LOCATIONS.md` what the results were, without internal paths
- `docs/RESULTS-SUMMARY.md` tables of the 2026-12-18 cloud runs (handwritten vs derived, 6 arms x 15 reps), the guided
  `extend` arm, and the mask falsification (no internal paths)
- `docs/SYMCC-TRIAGE.md` the Lean/Rust disagreement on the spelling of `action` (found by the validation and SymCC
  differential tests): what it is, how it was classified, why the SymCC term sets are equivalent

## memory/ index
- [project_1087-notation-deadoperand](memory/project_1087-notation-deadoperand.md) -- #1087 state: pushed 11479832 (notation, golfed proofs, levels split to cedar/relational-spec-level) and next steps for the #1088 rebase
- [project_basalt-vs-hw-drt-run](memory/project_basalt-vs-hw-drt-run.md) -- 2026-11-03 drt-basalt tree (Basalt generator FFI + harness port to 4.35/cedar 4.14) and the 1h 20-rep EC2 comparison vs handwritten guided Rust generator
- [project_basalt-walk-perf-and-succobs](memory/project_basalt-walk-perf-and-succobs.md) -- Specimen proofs via Basalt's walk — succObs observation, size-measure layer, walk perf fixes in a Basalt worktree, and the edge-count slow-unit PR (#1074)
- [project_cedargen-basalt-port](memory/project_cedargen-basalt-port.md) -- 2026-10-29 local setup porting CedarGen (relational-spec generators) to Specimen rework/pr13 + Basalt PR #35/#36, flag off vs specimen.emitBasalt on; worktrees, baseline numbers, gotchas
- [project_checker-refutation-fix](memory/project_checker-refutation-fix.md) -- checker false must mean ¬R; phase 1 bounded searches on stk/pr19-checker-refute; NOW total workers plan (witty-meandering-willow), Phase 0 passed, mutual_induct Lean bug → recursive-theorem laws
- [project_checker-soundness-interim](memory/project_checker-soundness-interim.md) -- Derived-checker soundness via check_hyps (W.checkSound) is a STOPGAP; the real design is the user's generic checker interpreter decRel/decRelS (CheckerInterp.lean) + the emitted-checker bridge pattern of DerivedCheckerSoundness.lean
- [project_completeness-holes](memory/project_completeness-holes.md) -- ExprGen completeness holes 58→20 (2026-11-08); remaining 20 all need derived-checker completeness; reach_close whnfR check bug + mf.py late slices fixed
- [project_completeness-tactic](memory/project_completeness-tactic.md) -- Specimen emitComplete on Cedar ExprGen + speed; TARGET (user 2026-11-08): proofs <1 min excluding generator derivation, i.e. whole file <=1:55-2:00 incl. derive
- [project_dead-operand-cause](memory/project_dead-operand-cause.md) -- Why the derived gen puts size into dead operands (3 structural causes) vs how the Rust type-directed gen does getTag/records (unguarded = ill-typed); code pointers
- [project_dead-operand-dominance](memory/project_dead-operand-dominance.md) -- Derived (4.36) policy generator: ~72-79% of nodes are dead to the validator; getTag ~never live; records live 5x below hw. Measured 2026-12-10 via typecheckPolicy typed-tree counts
- [project_drt-harness-fixes](memory/project_drt-harness-fixes.md) -- 2026-10-22 DRT harness bug fixes (record-order + JSON-depth false positives, silent schema skip) on two local branches, plus the multi-oracle multienv DRT driver and campaigns
- [project_drt-mismatch-tagnotfound-record-projection](memory/project_drt-mismatch-tagnotfound-record-projection.md) -- ROOT-CAUSED false-positive DRT mismatch (viol_166262): nondeterministic Schema Protobuf::encode (HashMap order) + order-SENSITIVE Lean validation → spurious tagNotFound on a valid policy; NOT a real spec-vs-Rust divergence
- [project_eval-generation-on-hold](memory/project_eval-generation-on-hold.md) -- Specimen-derived eval/authorization input generation scoped then put ON HOLD by user (2026-12-09); what exists and what's missing
- [project_experimentation-plan](memory/project_experimentation-plan.md) -- Plan for comparing Specimen-derived generators vs handwritten Cedar generators — metrics, phased runs, targets, variants
- [project_fixed-generator-drt-runs](memory/project_fixed-generator-drt-runs.md) -- 5 concurrent EC2 validation-drt runs (2026-08-03) verifying the enum-exclusion + closure generator fix
- [project_floor-tightness](memory/project_floor-tightness.md) -- Floor tightness work (2026-11-30): certified floors built (uncommitted), schema-table floor prototyped and declined by user
- [project_fundep-prototype](memory/project_fundep-prototype.md) -- Specimen `@[specimen_fundep]` prototype (2026-12-14) — premise rewrite + shared-first-call hoisting in matchTrees leaves; toy 10–20× faster & complete; worktree ~/pr-stack/specimen-fundep (exp/fundep, uncommitted)
- [project_genspeed-truncation-finding](memory/project_genspeed-truncation-finding.md) -- DistCheck-vs-Plausible gen-speed gap is the size-0 truncation branches (proof-only); without them DistCheck is 3–8% faster and derivation 49 vs 49 s
- [project_guided-handwritten-rebuild](memory/project_guided-handwritten-rebuild.md) -- CRITICAL correction + plan — handwritten baseline must run via cargo-fuzz (guided), not unguided; build state + remaining orchestration
- [project_guided-policy-completeness-fix](memory/project_guided-policy-completeness-fix.md) -- GuidedPolicy completeness (item 5, 2026-12-14): 4 gaps found by mutation search, gaps 2/3/4 fixed in cedar-recv (uncommitted), gap 1 (caps across conditions) implemented as caps-chunk lists, derive 31 s; root cause of derive hangs = speculative dep derivation
- [project_guidedpolicy-checker-id-blowup](memory/project_guidedpolicy-checker-id-blowup.md) -- Derived GuidedPolicy checker hangs on tiny hw policies — CondBody.uniform `UnsubstAction (id act) (id body') body` forces HasType enumeration of body'; needs mode-aware id (fundep) or SubstAction; hasAttr-use weights
- [project_has-path-funnel](memory/project_has-path-funnel.md) -- `x has a.b` (extHasAttr) generation funnel, bottleneck = start type chosen blind; HasPathStart/HasPathNames design; id pitfalls that caused hangs (2026-12-14)
- [project_hastag-gettag-funnel](memory/project_hastag-gettag-funnel.md) -- Measured funnel explaining why derived policy gen (F) almost never produces live hasTag-anyBool/getTag; per-1000-policy numbers at size 8, causes per stage, fix directions
- [project_hierarchy-closure-differential](memory/project_hierarchy-closure-differential.md) -- 2026-11-04 demonstrated Lean-vs-Rust validation differential on a non-closed (declared) entity hierarchy that Lean's validateWellFormed accepts; repro files
- [project_illtyped-policy-error-corpus](memory/project_illtyped-policy-error-corpus.md) -- Wired the TypeOfError error generator into the FFI as strategy=illtyped-policy for a validation error-path coverage corpus; the CedarGen.lean native-compile gotcha; 30s smoke results
- [project_inference-totality-path-fix](memory/project_inference-totality-path-fix.md) -- HasType inference mode (expr known) made TOTAL by receiver-recursive ReachExpr.step + getAttrPath via ReachExpr, dropping 2 id devices; worktree ~/pr-stack/cedar-path (2026-12-15)
- [project_multienv-generator-design](memory/project_multienv-generator-design.md) -- 2026-10-22 Specimen experiments designing the multi-environment policy generator — V9 \"joint conditions over live envs with splitting guards\" is the recommended relation; measured table V0→V9
- [project_multienv-policy-validity](memory/project_multienv-policy-validity.md) -- Investigation into multi-environment policy VALIDITY (vs single-env well-typedness) for the relational generator — strategies A/B/C, rejection-rate sweep, and a WORKING Specimen-derived minimal strategy B. Branch relational-typeof.
- [project_nightly-vs-f-coverage](memory/project_nightly-vs-f-coverage.md) -- 2026-12-12 same-Cedar replay of the team's 12 h nightly hw corpora vs F — valid-input typecheck coverage ≈ equal; per-feature table; hw extra = error paths
- [project_partial-typeof-experiment](memory/project_partial-typeof-experiment.md) -- PartialCedarType demand-threaded variant of the relational typing spec — status, results, open issues
- [project_pr-review-docket-2026-11](memory/project_pr-review-docket-2026-11.md) -- Decisions + docket from the 2026-11-18 self-review of Cedar PRs #1087/#1088 (flags, WfTypeEnv, B vs F schema gen, sparse positivity)
- [project_pr-stacks-2026-11](memory/project_pr-stacks-2026-11.md) -- Where the Basalt/Specimen work landed as PRs (2026-11-11): Basalt #43, Specimen #90-#94 (squashed+pushed), Cedar #1087/#1088 (pushed 9e7a563a), fork-only measurement branc
- [project_proof-speedups-2026-12](memory/project_proof-speedups-2026-12.md) -- 1088 proof build 37→12 min via scale-model profiling: floor align, checker search-fact filter, splitProjMVars cache, slice attempt limit; remaining = derive 356+125 s; commits on specimen-layers pr31
- [project_recvpath-experiment](memory/project_recvpath-experiment.md) -- record-demand getAttr PoC in ~/pr-stack/cedar-recv: v1 RecvPath (depth-indexed, ckpt 4b4f6a47) then v2 inside-out getAttrPath (PathBase/AttrPath/FieldReach, uncommitted): live Record 0.018→0.58, 2.6–4.4x faster than v1
- [project_relational-completeness-proof](memory/project_relational-completeness-proof.md) -- Completeness of relational HasType vs functional typeOf (TypeOfLeanComplete.lean) — COMPLETE. typeOf_complete is 0-sorry + axiom-clean (commit 50eff94). Gap A (declaredness) + Gap B (enum/action-operand rules) both done. Branch relational-typeof.
- [project_relational-soundness-proof](memory/project_relational-soundness-proof.md) -- Soundness of relational HasType vs functional typeOf (TypeOfLeanSound.lean) — COMPLETE, 0 sorries, axiom-clean (tip e9986e6). Golf/lint pass remains.
- [project_relational-spec-items-1-4](memory/project_relational-spec-items-1-4.md) -- 2026-11-04 user chose spec items 1-4 (WF equivalence, drop EnvAssumptions caveats, PR polish, request/entity/level validation); 3 parallel worktrees; error-side relations deferred for more theory
- [project_relational-spec-pr-scoping](memory/project_relational-spec-pr-scoping.md) -- 2026-10-21 scoping of a cedar-spec PR for the relational typing spec — two variants, WfTypeEnv vs TypeEnv.WellFormed gap, missing policy-level validate theorem
- [project_scheduling-time-totality](memory/project_scheduling-time-totality.md) -- preferTotal/finiteness-fixpoint work on specimen-stack stk/pr20-total-checkers (Nov 2026): pruning fixes, deferred+reachable refresh, ensureTotalDeps skip, site-aware total lookup; committed locally (unpushed)
- [project_schema-feature-comparison](memory/project_schema-feature-comparison.md) -- Hand-written vs Specimen F schema features under guided cargo-fuzz (2026-12-02): results in ~/sv3/schemafeat/RESULTS.md, hook DRT_SCHEMA_LOG, guided-F FuzzGen target
- [project_schema-gen-budget-and-slicing-bug](memory/project_schema-gen-budget-and-slicing-bug.md) -- GenTypeEnvB schema generator (exact iff with WfTypeEnv within env budget) replaced the degenerate WfTypeEnv generator; first DRT campaign on it found an entity-slicing decision flip
- [project_size-split-starvation](memory/project_size-split-starvation.md) -- 2026-12-18 isInRange rarity root cause = floor-0 understatement (getAttrPath outside block) + no retry after failed premise + IpAddrTypes at initSize; likely affects decimal/datetime/duration/records; full write-up ~/pr-stack/ISSUE-size-split-starvation.md
- [project_specimen-drt-layer3](memory/project_specimen-drt-layer3.md) -- Layer-3 branch cedar/specimen-drt (on #1088): DRT on the Specimen-derived generators via FFI; ParserImage receiver gap found
- [project_specimen-pr-review-2026-12](memory/project_specimen-pr-review-2026-12.md) -- mwhicks1 review of Specimen #83-#103 (2026-12-16): fixes committed, stack restacked + force-pushed, 16 replies posted; layers + Cedar port next
- [project_specimen-revamp-memory-blowup](memory/project_specimen-revamp-memory-blowup.md) -- derive_mutual on HasType OOMs >90GB on Lean 4.34 — root cause is WF-recursion eq_def kernel check; fix = emit `termination_by structural fuel`
- [project_specimen-vs-hw-coverage-findings](memory/project_specimen-vs-hw-coverage-findings.md) -- Fair (error+annotation-excluded) validator line-coverage: specimen vs hw-slots-off results + the == operand-diversity gap
- [project_symcc-crash-findings-and-hardening](memory/project_symcc-crash-findings-and-hardening.md) -- symcc-term-never-errors DRT surfaced two real findings (Lean tagNotFound on well-typed policy; Lean-vs-Rust term operand-order divergence); hardened the harness to collect+continue instead of panic=abort
- [project_symcc-derived-vs-hw-run-plan](memory/project_symcc-derived-vs-hw-run-plan.md) -- 2026-12-17 plan to rerun the SymCC never-errors derived-vs-handwritten EC2 comparison: arms, decisions, port worktree cedar-drt-gen, review fixes, open items
- [project_symcc-nevererrors-target](memory/project_symcc-nevererrors-target.md) -- SymCC never-errors DRT experiment target: handwritten arms instrumented + welltyped variant + dep-staleness fix; built, not yet launched
- [project_total-weight-hint](memory/project_total-weight-hint.md) -- Deferred design (user-approved, 2026-11-25): derived total programs should take a size HINT for weightModifier instead of a fixed specimen.totalWeightSize; scope + constraints
- [project_typeof-error-spec](memory/project_typeof-error-spec.md) -- Relational spec of Cedar VALIDATION errors (ErrorExpr augmenting HasType) for generating ill-typed policies; Phase 1 sound+faithful
- [project_unconditional-fundep](memory/project_unconditional-fundep.md) -- HasType fundep proved unconditionally (capu8, first-binding lookups); capu5–8 relation chain, Opt-rule id-rty fix, pairing-rule hole premise, funnel numbers (2026-12-16)
- [project_welltyped-generator-soundness-bugs](memory/project_welltyped-generator-soundness-bugs.md) -- Three soundness gaps in the welltyped-policy relational generator vs Rust validate; all resolved (Bug1 & Bug2 fixed, Bug3 non-issue)
- [reference_coverage-only-reuse-workflow](memory/reference_coverage-only-reuse-workflow.md) -- How to re-run coverage over an EXISTING corpus (no regen), apply the exclusion, and plot real-wall-clock over-time
- [reference_early30-coverage-zoom](memory/reference_early30-coverage-zoom.md) -- How to build the fine-grained first-30s source-line coverage curves (cov_early.py) + the specimen-saturates-instantly finding
- [reference_enum-hierarchy-drt-mismatch](memory/reference_enum-hierarchy-drt-mismatch.md) -- validation-drt \"Lean accepts/Rust rejects\" mismatches root-caused to enum entity types carrying hierarchy edges
- [reference_error-annotation-coverage-exclusion](memory/reference_error-annotation-coverage-exclusion.md) -- Sound error+annotation line-exclusion set for fair line-coverage comparison (what, where, how it was computed)
- [reference_experiment-harness-pitfalls](memory/reference_experiment-harness-pitfalls.md) -- cedar-experiment binary pitfalls: collect orchestrator drops flags, guided local drain is no-op, lean-typeof size blowup
- [reference_exprgen-derivation-inspection](memory/reference_exprgen-derivation-inspection.md) -- How to inspect Cedar ExprGen's derived schedules/totality (textOutput 3 rerun, olean constant listing) + findings 2026-12-10 (getAttrRecord generate-then-check, matchTrees skips main gen)
- [reference_functional-to-relational-pitfalls](memory/reference_functional-to-relational-pitfalls.md) -- Pitfalls when converting Cedar's functional typechecker to a relational (inductive) specification for Specimen generators
- [reference_generator-weight-tuning](memory/reference_generator-weight-tuning.md) -- How to tune welltyped-policy generator op frequencies (weight modifiers), measure them locally in Lean, and validate at scale on AWS
- [reference_guided-drain-loss-and-mapping](memory/reference_guided-drain-loss-and-mapping.md) -- Root cause + fix for the recurring 'guided coverage corpus smaller than throughput count / over-time curve stops before the run end' problem: lossy tmpfs drain + wrong wall-clock mapping (probe vs collect)
- [reference_id-bty-condition-speedup](memory/reference_id-bty-condition-speedup.md) -- id-wrapping the bool subtype in WellTypedConditions gives ~10x faster condition gen; retune favorConditions after
- [reference_local-line-coverage-analysis](memory/reference_local-line-coverage-analysis.md) -- How to get per-line/region coverage of a specific cedar file LOCALLY (30s, welltyped gen only) via an instrumented harness + llvm-cov, with the correct exclusion sets
- [reference_proof-golf-lessons](memory/reference_proof-golf-lessons.md) -- What worked/didn't when golfing #1087's relational proofs (9.8k→7.5k lines) with parallel agents; techniques, rejected metaprogram tactic, cost of local elabs
- [reference_relational-action-type-soundness-gap](memory/reference_relational-action-type-soundness-gap.md) -- Why validation-drt aborts on Specimen inputs: relational WfActionEntry generates non-Action-typed action UIDs (generator gap, not a typechecker bug)
- [reference_relational-typeof-mismatches](memory/reference_relational-typeof-mismatches.md) -- Diff-testing mismatches found between the relational HasType spec and Cedar's functional typeOf, with causes and fixes
- [reference_run3-operator-frequency](memory/reference_run3-operator-frequency.md) -- Run#3 corpus operator-frequency diff (specimen vs hw-slots-off); cold-start sampling pitfall; offset is the one specimen=0 gap
- [reference_specimen-derive-mutual-syntax](memory/reference_specimen-derive-mutual-syntax.md) -- Specimen derive_mutual syntax reference — sorts, input/output conventions, options, and usage patterns
- [reference_specimen-id-force-check-mode](memory/reference_specimen-id-force-check-mode.md) -- Wrap an output var in `id` to force Specimen check-mode (it can't produce an output from under a function application)
- [reference_specimen-native-derivation](memory/reference_specimen-native-derivation.md) -- cedar-lean lake builds run Specimen from per-module .so that `lake build` never rebuilds — in-place Specimen edits are silently ignored; plus whole-lib .so trick 722 s → 152 s
- [reference_specimen-tactic-async-fix](memory/reference_specimen-tactic-async-fix.md) -- How the `specimen` tactic was made to work deep inside a proof (after intro, inside a `have`) without disabling async elaboration
- [reference_specimen-test-policy-properties](memory/reference_specimen-test-policy-properties.md) -- How to test Cedar policy properties over well-typed inputs with specimen_test + a relational (req,es) generator; Specimen scheduling fixes
- [reference_specimen-weight-modifier](memory/reference_specimen-weight-modifier.md) -- Tune how often a Specimen constructor is chosen by registering a weight modifier that pattern-matches the constructor name
- [reference_symcc-coverage-differences](memory/reference_symcc-coverage-differences.md) -- SymCC never-errors 1h run: line-coverage + k-path coverage differences across wt-policy sz12/sz20 vs hw-symcc-plain
- [reference_typeof-check-capmerge-generator-hang](memory/reference_typeof-check-capmerge-generator-hang.md) -- Specimen typeof-check CapMerge generator can hang (backtrackFuel explosion); repro seed + systemic timeout fix
