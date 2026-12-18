# Runbook: experiments, results and DRT triage

How to run the generator-comparison experiments (derived generators vs the handwritten one, SymCC and
validation differential testing), how to regenerate every graph and table from a finished run, and how to
triage the Rust-vs-Lean disagreements the runs find. Everything here is parameterised by environment
variables (no account, bucket, subnet or instance is written in a file) and every script that writes to AWS
prints its plan and does nothing unless `CONFIRM=1`.

The experiment itself (what a probe and a collect are, the output layout, coverage ranges, the integrity gate,
masks and levels) is documented in `../experiment_scripts/README.md`; read that first for the model. This runbook
is the operating manual around it.

**Which generators the numbers are for.** The measurements in this directory (and in `reference/`) were taken with the
baseline derived generators, before the fundep lemmas were added. This branch uses the fundep-derived generators:
`cedar-lean/CedarGen/Relational/ExprGen.lean` imports `CedarGen.Relational.Fundeps`, which declares the two
`[specimen_fundep]` lemmas the derivation uses. They are proved, about 11-26% slower per attempt, and expose the
Lean/Rust action-spelling divergence (section 7) about 25x more often, so numbers from this branch will differ from
the ones recorded here; rerun before comparing. To reproduce the recorded baseline numbers, remove that one import line.

```
runbook/
  README.md                       this file
  reference/SUMMARY-2026-12-18.md the SUMMARY.md that summarize.py makes for the 2026-12-18 run (a golden sample)
  scripts/
    lib/                          common.sh (conventions), remote_step.sh (payload builder for instances)
    aws/                          net_up.sh net_down.sh package.sh launch_run.sh status.sh stop.sh ssm_run.sh
                                  recover_postprocess.sh analysis_bg.sh   remote/ (what runs ON the instance)
    results/                      fetch_results.{sh,py} summarize.py plots.sh levels.sh early_zoom.py
                                  gettag_over_run.py only_hw_lines.py restamp_analyze.py
                                  falsify.sh falsify_masks_parallel.py fetch_finals.py compare_levels.py
    analysis/                     livecount/ (live operator counts)  covcmp_live/ (nightly-corpus replay)
                                  ext_function_tables.py  iir_check/ (extension-call decoder)  symcc_triage/ (tool)
    drt/                          triage_symcc.sh classify_violations.sh bucket_violations.py sample_violations/
    local/                        smoke.sh (local end-to-end smoke)
```

All scripts: `-h`/`--help` prints the header (purpose, inputs, outputs, environment). Run them with `bash` or directly.

## 0. Conventions and environment variables

* **Dry run by default.** `net_up.sh`, `net_down.sh`, `package.sh`, `launch_run.sh`, `stop.sh`, `recover_postprocess.sh`,
  `analysis_bg.sh`, `smoke.sh` print what they would do and change nothing without `CONFIRM=1`. `stop.sh` with
  `ACTION=terminate` also needs `I_KNOW_TERMINATE_IS_FINAL=1`. `status.sh`, `fetch_results.sh` and all analysis scripts are read-only.
* **State.** The ids of what the scripts create (NAT gateway, instances, ...) go to `$RUNBOOK_STATE` (default
  `~/.local/state/cedar-runbook`), so that the matching teardown finds them. Nothing else is guessed or looked up by tag.
* **Placeholders** (you provide them; none is stored in the repo):

| variable | meaning |
|---|---|
| `AWS_PROFILE` | profile of the AWS CLI (unset = default credential chain). `launch.sh`/`run_experiment.sh` default it to `default`, and the wrappers always export it |
| `REGION` | AWS region (default `us-east-1`) |
| `BUCKET` | S3 bucket of the experiment: sources, corpora, results |
| `SRC_PREFIX` | key prefix of one source package: `s3://$BUCKET/$SRC_PREFIX/{src.tgz,lean_cache.tgz}`. A NEW one per package |
| `TAG` | names a run; its S3 roots are `<val\|symcc>-$TAG-probe` and `<val\|symcc>-$TAG-collect` (results under `.../results/`) |
| `S3ROOT` | the S3 root of ONE instance (the collect's holds the corpora `<arm>/rep_NN/corpus/`) |
| `SUBNET_ID`, `NAT_SUBNET_ID`, `VPC_ID` | subnet to launch in; a subnet of the same VPC that has an internet-gateway route (hosts the NAT); the VPC (derived) |
| `REPS`, `RUN_SECS` | reps per arm (15), probe length in seconds (1800 or 3600) |
| `APPROACHES_FILE` | one line per arm: `name generator strategy lean_size [fuzz_target]` (defaults: `../experiment_scripts/aws/approaches.{validation,symcc}-derived-vs-hw.txt`, six arms) |
| `RUNBOOK_STATE`, `CONFIRM`, `DRY_RUN` | see above |

Tools you need: bash, python3 (+numpy, matplotlib for plots; `boto3` optional for fast downloads, the AWS CLI is the fallback),
the AWS CLI v2, and for the Rust/Lean tools a built Lean library (`cedar-lean-ffi/build_lean_lib_gen.sh`, then
`source cedar-drt/set_env_vars.sh`).

## 1. "I want to ..." (decision tree)

| I want to ... | do this |
|---|---|
| check that nothing is broken before spending money | local smoke: section 2 |
| run a full experiment on EC2 | section 3 (package, network up, launch, monitor, post-process, stop, network down) |
| see what an instance is doing / whether the run finished | `TAG=.. BUCKET=.. aws/status.sh val` (section 3.4) |
| the coverage/feature/plot step failed or was killed | section 4 (recover the post-processing) |
| the CI table (`bootstrap_ci.*`) is missing | pitfall 14: `results/restamp_analyze.py`, then `results/plots.sh` |
| download and summarise results | section 5 (`fetch_results.sh`, `summarize.py`) |
| regenerate a graph | section 6 (table: which script makes which file) |
| see which lines only one side covers | `results/only_hw_lines.py` (section 6.3) |
| see the getTag (or another feature) incidence over a run | `results/gettag_over_run.py` (section 6.2) |
| classify validation violations | `drt/classify_violations.sh` (section 7.1) |
| triage SymCC violations | `drt/triage_symcc.sh` (section 7.2) |
| count LIVE operators (what the validator really checks) | `analysis/livecount/run_livecount.sh` (section 8) |
| compare with the nightly fuzzing corpus | `analysis/covcmp_live/run_covcmp_live.sh` + `ext_function_tables.py nightly` (section 8.2) |
| falsify the feature masks | `results/falsify.sh` (section 9) |
| stop paying | `CONFIRM=1 aws/stop.sh`, `CONFIRM=1 aws/net_down.sh` (3.6, 3.7) |

## 2. Local smoke (do this before every EC2 launch)

```bash
export SMOKE_DIR=/scratch/smoke                # any directory outside the repo
scripts/local/smoke.sh val build               # plan only; CONFIRM=1 to build (long)
CONFIRM=1 scripts/local/smoke.sh val build
CONFIRM=1 scripts/local/smoke.sh val run       # probe 180 s + collect + coverage + features + plots, 2 reps
scripts/local/smoke.sh val check               # run health + SUMMARY.md of the smoke
```
Same for `symcc`. It runs `run_experiment.sh` exactly as an instance does (local storage), and `check` uses the same
`summarize.py` as a real run. Tarball content is checked separately by `package.sh` with `DRY_RUN=1`.
It needs about COV_JOBS + FEATURE_JOBS x THREADS cores for the replay; do not run it next to timing runs
(pitfall 18). Tests of the experiment scripts themselves: `../experiment_scripts/README.md`.

## 3. A full run on EC2

Per target (validation, SymCC) there are TWO instances at the same time: a **probe** (no logging: its attempt count N
and timeline are the time axis) and a **collect** (logging; each rep stops at the probe's N; then cut, k-path analysis,
coverage replay, features, plots). Both targets can run at the same time, so a real run is four instances
(c7i.24xlarge to .48xlarge, sized by `launch.sh` from the number of jobs).

### 3.1 Package
```bash
export AWS_PROFILE=... BUCKET=... REGION=us-east-1
export SRC_PREFIX=bootstrap-$(date -u +%Y%m%d)          # new every time
DRY_RUN=1 LEAN_CACHE=0 scripts/aws/package.sh            # builds the tarball locally and verifies it
LEAN_CACHE=1 CONFIRM=1 scripts/aws/package.sh            # uploads src.tgz and lean_cache.tgz
```
The package snapshots the WORKING TREE (uncommitted changes included) of this checkout and of its `cedar` checkout
(the runbook goes with it, so the helpers exist on the instance). `LEAN_CACHE=1` needs
`cedar-lean/.lake/build/lib/libCedarFFIGen_all.a` (`cedar-lean-ffi/build_lean_lib_gen.sh`); rebuild it after ANY change on
the Lean side. `package.sh` refuses an existing `SRC_PREFIX` and checks the tarball for `corpus_cut.py`,
`run_experiment.sh`, `coverage_analyze.py`, the runbook, `repro_val1.rs` and every fuzz target of `APPROACHES_FILE`
(pitfall 1). Keep the working tree fixed between packaging and launching.

### 3.2 Network up (needed when instances have no internet)
```bash
export SUBNET_ID=<subnet to launch in>  NAT_SUBNET_ID=<subnet of the same VPC with an internet-gateway route>
export NET_TAG=$(date -u +%Y%m%d)
scripts/aws/net_up.sh                                     # plan
CONFIRM=1 scripts/aws/net_up.sh                           # Elastic IP, NAT gateway, route table, association, S3 gateway endpoint
```
Needed when the account has VPC Block Public Access (block-ingress): instances then have no route out, the user-data
bootstrap hangs silently and the instance never appears in SSM (pitfall 2). The S3 gateway endpoint is added to the same route
table so S3 traffic (hundreds of GB for the k-path analysis) does not go through the NAT (pitfall 6). The NAT costs
about 0.045 USD/hour plus 0.045 USD/GB through it: delete it when done (3.7). Ids are in `$RUNBOOK_STATE/net-$NET_TAG.env`.

### 3.3 Launch
```bash
export TAG=$(date -u +%Y%m%d)-30m REPS=15 RUN_SECS=1800 SRC_PREFIX=...    # SUBNET_ID as above
scripts/aws/launch_run.sh val        # prints the plan (instance type, jobs, waves, S3 paths); no AWS call
CONFIRM=1 scripts/aws/launch_run.sh val
CONFIRM=1 scripts/aws/launch_run.sh symcc
```
Each call launches the probe and the collect of one target through `experiment_scripts/aws/launch.sh` (which writes the
user-data, sizes the instance, calls `run-instances`). `FALSIFY=0` is set by default (pitfall 4; falsify separately, section 9);
other `launch.sh` variables pass through (`MAX_LEN`, `HYBRID_K1`, `INSTANCE_TYPE`, `EBS_GB`, `ON_FINISH`, ...). `APPROACHES_FILE`
selects the arms (for example one arm only: a file with one line). Instance ids: `$RUNBOOK_STATE/run-$TAG-<val|symcc>.ids`.
On finish an instance STOPS itself (`ON_FINISH=stop`).

### 3.4 Monitor
```bash
TAG=$TAG scripts/aws/status.sh val        # state, ssm, console tail, S3 counts (set BUCKET); SSM_TAIL=1 adds the instance log
```
Timeline of a 30-minute, 15-rep run: 10-30 min bootstrap (toolchains, builds), then the probe (30 min, in waves if
there are more jobs than cores), then, on the collect instance, the collect itself, the cut, the replay and features
(about 30-60 min) and the k-path analysis (hours for guided corpora; pitfall 6). The probe is done when
`<target>-$TAG-probe/results/<arm>/throughput/probe_final_rep_NN.json` exist for every arm and rep; the collect copies them into
its own results. A bootstrap that shows no progress for 15 minutes is the no-internet case (pitfall 2): read the console
(`status.sh` shows it; it works without SSM).

### 3.5 Post-process when the collect finished (or failed): section 4.

### 3.6 Stop the instances
```bash
TAG=$TAG scripts/aws/stop.sh all                       # plan
CONFIRM=1 TAG=$TAG scripts/aws/stop.sh all             # stop: EBS keeps billing (about 120 GB each)
CONFIRM=1 I_KNOW_TERMINATE_IS_FINAL=1 ACTION=terminate TAG=$TAG scripts/aws/stop.sh all   # delete them and their volumes
```
Download the results first (section 5): corpora and results are in S3, but the instance's `exp_ci_results/` (the raw
profiles, logs) is only there. Stopped instances are reusable (`START=1` in `recover_postprocess.sh`; the build is kept).

### 3.7 Network down
```bash
CONFIRM=1 NET_TAG=$NET_TAG scripts/aws/net_down.sh      # S3 endpoint, association, route table, NAT (waits), Elastic IP
```

## 4. Recover a failed post-processing

The collect instance has the corpora in S3 and the built binaries on its disk. Start it (`START=1`), then (each step prints its
plan without `CONFIRM=1`):
```bash
export INSTANCE_ID=<collect instance> SRC_PREFIX=<the run's package>
# 1. (optional) kill the leftovers of a failed attempt
CONFIRM=1 scripts/aws/recover_postprocess.sh kill
# 2. coverage pipeline: restore the scripts from the package, static credentials, then run_experiment.sh PHASES=collect
#    in REUSE mode: cut, replay + gate, features, manifests, levels, plots, upload.   NO k-path analysis, no falsification.
CONFIRM=1 START=1 RESTORE_SCRIPTS=1 COV_JOBS=32 FEATURE_JOBS=12 FALSIFY=0 scripts/aws/recover_postprocess.sh coverage
# 3. k-path analysis, one background process per arm, in parallel (hours for guided corpora)
CONFIRM=1 scripts/aws/analysis_bg.sh
# 4. WHEN BOTH FINISHED: re-plot on the instance and upload (PHASES=plot)
CONFIRM=1 scripts/aws/recover_postprocess.sh plot
# 5. look: scripts/aws/ssm_run.sh -c 'tail -n 20 /var/log/cedar-recover.log' $INSTANCE_ID     ("recovery complete" = step 2 done)
```
What each step does and why:
* The user-data of the instance holds the run's exports (`REPS RUN_SECS TARGET BUCKET S3ROOT RESULTS_PREFIX PROBE_S3ROOT ...`);
  `remote/env.sh` reads them back, so you do not pass them again, and sets the per-target coverage settings
  (`INSTRUMENT_CRATES`, `REPLAY_TARGET=rust-only` for validation, `COVERAGE_IGNORE_REGEX` for SymCC).
* `RESTORE_SCRIPTS=1` re-extracts `experiment_scripts/` from the package tarball: fixes a missing `corpus_cut.py` (pitfall 1)
  or a script damaged by an in-place patch (pitfall 9). Do NOT patch `run_experiment.sh` on the instance with `sed -i`.
* The reuse mode skips the k-path analysis BY DESIGN (it reads 600+ GB). That is why step 3 exists, and why the ORDER matters (pitfall 14).
* Static credentials (pitfall 3) are exported by the payload; they last about 6 hours (re-run the step for longer jobs).
* Results are uploaded to `s3://$BUCKET/$RESULTS_PREFIX/` (no `.profraw`); the log is `recover.log` there.
* Anything else on an instance: `scripts/aws/ssm_run.sh -f script.sh|-c 'cmd' <id>` (base64 over SSM; no ssh needed).

## 5. Download and summarise

```bash
export BUCKET=...
scripts/results/fetch_results.sh val-$TAG-collect runs/val summary timelines lines     # about 120 MB for 6 arms x 15 reps
scripts/results/fetch_results.sh symcc-$TAG-collect runs/symcc summary timelines lines
scripts/results/fetch_results.sh val-$TAG-collect runs/val features0                   # rep 0 feature windows (6 x 15 MB)
python3 scripts/results/summarize.py --root "val=runs/val:validation DRT" --root "symcc=runs/symcc:SymCC never-errors" \
   --title "EC2 run $TAG" --caveat "..." --out runs/SUMMARY.md
```
`fetch_results.sh` is read-only, threaded (boto3 if importable, otherwise `aws s3 sync` with the same filters), idempotent (same-size
files are skipped); `DRY_RUN=1` lists. Presets: `summary` (json/png/log, probe records, over-time series, cuts, k-path files),
`timelines` (the time axis of every over-time plot), `lines` (covered-line sets), `features`/`features0`, `profdata`, `plots`, `all`.

`summarize.py` builds, per target, the table: attempts and valid inputs (median over reps, from the probe's
`probe_final_rep_NN.json`), valid per second, probe violations (sum), scoped lines L3 / L0 / all (final point of
`coverage/rep_NN_over_time.json`, median), 3-paths / unique inputs / mean nodes (`analyze/summary.json`), plus the getTag
presence table (`features_summary.json`) and its trend over the run when the feature windows are there. It reproduces the
hand-built table of the 2026-12-18 run exactly (`reference/SUMMARY-2026-12-18.md`). Columns: "reps" counts reps with a coverage
file (invalid reps have none), the probe columns count every rep with a probe record (`--exclude-invalid` drops invalid ones).

## 6. Regenerate graphs

### 6.1 Everything at once
```bash
scripts/results/plots.sh runs/val val 15          # -> runs/val/replot/   (OUTDIR=... to change); needs summary timelines lines
```
It runs the plot step of `run_experiment.sh` plus the extras, on a symlink farm, so the downloaded results are never overwritten
(it needs the `summary timelines` presets and, for the treemaps, `coverage_compare.json`). Steps, each reported ok/FAIL/skip
(`SKIP=ci,symlog,...`, `STRICT=1`): run health; CI table and plot (`bootstrap_ci.{json,png}`); over-time curves
`over_time_{throughput,throughput_rate,cumulative_3paths,cumulative_2paths,unique_inputs,source_lines_covered}.png`;
symlog-x versions of `source_lines_covered` and `cumulative_3paths`; `levels_over_time.png`, `levels_final.png`, `levels_table.txt`
(and symlog); `coverage_early_zoom.png`; `coverage_compare.png`; treemaps (specimen union, handwritten union, diff); feature plots (only when the
per-input `rep_NN.tags.bin` files are present); `gettag_over_run.png`.

### 6.2 One graph
| file | script | needs |
|---|---|---|
| `over_time_*.png` | `experiment_scripts/plot_over_time.py --root R --metric M --reps N [--xscale symlog]` | `summary timelines` |
| `levels_*.png`, `levels_table.txt` | `experiment_scripts/plot_levels.py --root R --reps N`; with other masks `results/levels.sh R val\|symcc` | `summary timelines`; `lines` |
| `coverage_early_zoom.png` | `results/early_zoom.py --root R [--xmax 30 300] [--key covered_lines_L3]` | `summary timelines` |
| `gettag_over_run.png` | `results/gettag_over_run.py --root R --rep 0 [--arms ..] [--feature node:getTag]` | `features0` |
| `bootstrap_ci.{json,png}` | `bootstrap_ci.py`, `plot_ci.py` (via `plots.sh`) | analyze keys stamped (pitfall 14) |
| `features_*.png`, `features_summary.json` | `experiment_scripts/plot_features.py` | per-input tag files: run it on the instance (`recover_postprocess.sh plot`) |
| coverage compare, treemaps | `plot_coverage_compare.py`, `plot_coverage_treemap.py` | `coverage_compare.json` |

Units (they were mislabelled once; fixed): "valid inputs (cumulative)" and "valid inputs per second" (an input counts when it
is valid; discards are not in it; attempts are in the CI table); "covered lines in scope" (headline = L3 of the unfalsified masks).
Reading the early-zoom plot and the first seconds of any coverage curve: the replay samples coverage after 1k, 2k, 4k, ... inputs, so a
fast generator's FIRST real sample is already at several seconds and the segment from (0, 0) to it is **interpolated** (pitfall 12).

### 6.3 Lines only one side reaches
```bash
python3 scripts/results/only_hw_lines.py --root runs/val --side-a hw-guided,hw-unguided,hw-welltyped \
   --side-b derived-unguided,derived-guided-normalized,derived-hybrid-normalized --label-a handwritten --label-b derived \
   --target val --cedar-src /path/to/cedar --out only_lines.json --list-b-only --uncovered-scope
```
It takes each side's union of final covered lines (`coverage/rep_NN_lines.json.gz`), reports only-A / only-B, partitions
only-A by the feature masks and the scope (residual = in scope and in no mask), groups the residual by file and enclosing function,
and for the validator target sorts it into categories (error text, type equality, rbac, templates/slots, typechecker failure
branches, ...) with how many are reachable by a well-typed arm. `--pair X Y` lists the lines X covers and Y does not, as ranges.
2026-12-18 validation: 822 lines only handwritten (382 residual in scope: 266 only through ill-typed inputs; 332 error, 101 template
and 7 annotation candidate lines outside scope), 16 only derived.

## 7. DRT violations

A violation is a Rust-vs-Lean disagreement on an input; fuzz targets and the probe/collect SAVE the first inputs (default 100 per
process, distinct) under `<arm>/collect/rep_NN/violations/` (and S3 `<root>/<arm>/rep_NN/violations/`) as
`viol_*.{json,schema.bin,policies.bin,replay.bin}`; the input is an attempt, not valid, not in the corpus (so the coverage
replay never meets it) and the run goes on. Layout and samples: `scripts/drt/sample_violations/README.md`. The probe's count
is in `probe_final_rep_NN.json` (`violations`); the SUMMARY column sums it.

### 7.1 Validation: the action-spelling divergence and the filter
Known disagreement, NOT a harness bug: Lean's validator substitutes the request's action literal for the `action` variable before
typechecking (`substituteAction`); Rust keeps `action`. Capabilities (`hasTag`/`has` then `getTag`/`getAttr`) or `if` branches that
spell the same action once as `action` and once as the literal then typecheck differently: Lean accepts, Rust rejects
("unable to guarantee safety of access to tag", optional attribute, or "types are not compatible"). It needs the bare `action`
variable in a condition; the richer the policies (guided `-extend` arms, fundep generators: about 25x more), the more often it fires.
The fuzz targets and the experiment's binaries classify it (`run_val_test_classified`): Lean accepts AND Rust rejects AND Rust
accepts the policies with `action` replaced by each action literal => counted as the stat `known_action_spelling` (first 20 inputs
saved as `known_*`), the input stays an ordinary valid input. Anything else, and always the opposite direction, is a real violation.
```bash
scripts/drt/classify_violations.sh --selftest              # 10 cases, expects "selftest: 0 failures"
scripts/drt/classify_violations.sh runs/val/derived-guided-normalized/collect/rep_00/violations  # tally + list of REAL violations
python3 scripts/drt/bucket_violations.py <dir>             # quick look: Lean verdict x first Rust error, per arm, bare-`action` count
```
A saved `viol_*` that classifies `known_action_spelling` comes from a run that predates the filter: do not count it. Run the
selftest after any change to the filter. All 87 violations of the extend smoke (validation, 64 KB and 1 MiB) classified
this way. Look for real ones: any `violation` line, in particular Lean-rejects/Rust-accepts, or a disagreement without the `action` variable.
Build `repro_val1` first (the script builds it with the Lean library; `REPRO_BIN=` to use an existing one).

### 7.2 SymCC
```bash
scripts/drt/triage_symcc.sh <violations dir>              # per request environment: Lean vs Rust assertion sets, EQUAL/DIFFER
OUT_PREFIX=/tmp/m ALL=1 scripts/drt/triage_symcc.sh viol_0000.schema.bin   # also dump the two SMT-LIB problems for DIFFER pairs
```
`triage` (analysis/symcc_triage) compiles the policy for each request environment with the Rust compiler and the Lean one
and compares the never-errors assertion sets. The 2026-12-18 SymCC probes counted 21 hybrid and 1 unguided violations; the 7 saved inputs that were downloaded and triaged
(6 from hybrid rep 00, 1 from unguided rep 12) all showed DIFFER (Lean `false`, Rust a non-trivial term over tags/attributes): real
structural disagreements between the two compilers, not harness artefacts; the other saved inputs were not triaged.
Earlier false positives of this harness (fixed): the proto record-attribute order (Lean compiled wire order, Rust sorted order)
and a JSON depth limit of 128 in a serializer. The SymCC extend probe (2026-12-18, 433k attempts) counted 80 violations, all of them the action spelling (see section 7.1; Lean
substitutes the request's action literal first, Rust keeps `Var::Action`, so the two term sets differ syntactically): 63 were saved, and
cvc5 answers unsat for the disequality of Lean's and Rust's assertion sets on all 89 differing (environment, policy) pairs, i.e. the
terms are equivalent. The 21 hybrid and 1 unguided violations above were not re-triaged against this explanation.
Hand-written reproductions: pass `.cedarschema`/`.cedar` files instead of `.bin`.

## 8. Live counts and the nightly corpus

### 8.1 Live operator counts
"Live" = a node of the TYPED tree the strict validator builds, once per request environment (dead branches, e.g. after a constant `if`,
are not checked and not counted): what the validator really exercises, not what the text contains (the text counts overstate dead
operands (in earlier measurements about 75% of the derived nodes were dead); `getTag` is almost never live in valid policies).
```bash
scripts/analysis/livecount/run_livecount.sh runs/val val-$TAG-collect livecount-out 100     # fetch 100-batch windows, build, count, tables
python3 scripts/analysis/ext_function_tables.py livecount livecount-out/all_100.jsonl      # % valid policies with a live call per extension function
python3 scripts/analysis/ext_function_tables.py per1000   livecount-out/all_100.jsonl      # the same per 1000 checked nodes
python3 scripts/analysis/livecount/scripts/compact.py livecount-out/all_100.jsonl          # compact view
```
`tables_N.md` has per window (first N and last N batches of each rep): nodes per policy and environment, operators per 1000
checked nodes (all nodes, and body nodes without the scope constraints), share of valid policies with a live node, getTag detail
(guarded vs unguarded by syntactic dominance of a `hasTag` on the same receiver and key; live in Success vs Irrelevant
environments), rejected inputs, extension functions per 1000 nodes, per-rep spread. Reads several GB from S3 (18,000 batch objects for 6 arms x 15 reps x 2 windows x 100 batches); no Lean needed.

### 8.2 Nightly corpus
```bash
scripts/analysis/covcmp_live/run_covcmp_live.sh <corpus dir of the nightly campaign> nightly_live.tsv
python3 scripts/analysis/ext_function_tables.py nightly nightly_live.tsv
```
It replays the libFuzzer corpus bytes through the handwritten generator and the strict validator (`UNDIRECTED=1` for a
validation-DRT corpus) and counts the live nodes of the policies the validator ACCEPTS, per operator and per extension function.
To replay with the exact Cedar version of the campaign, edit the paths of `covcmp_live/Cargo.toml` to a checkout of that
commit. Findings on the 2026-12-18 nightly sample (3,652 valid policies, 15.6 checked nodes per policy per environment):
`getTag`, `isIpv6`, `isMulticast`, `toSeconds/Days/Hours/Minutes/Milliseconds` and decimal `lessThanOrEqual`/`greaterThan`
have zero live nodes in all valid policies; `containsAll/Any`, `isLoopback`, `lessThan`: 0.03%.
`analysis/iir_check` decodes the derived generator output and counts extension calls and `isInRange` arities (live vs dead).

## 9. Mask falsification

The levels L0..L3 subtract candidate lines that only one feature (annotations, templates, errors) can reach, found by static
call-graph analysis. A candidate is FALSIFIED (kept in the denominator) when some input WITHOUT the feature covers it.
```bash
export BUCKET=... REPLAY_BIN=<instrumented replay binary built like the run's: val = no Lean, symcc = symcc>
scripts/results/falsify.sh runs/val val val-$TAG-collect       # about 2 minutes per target; then recomputes the levels
CONTROL=assume-all-free scripts/results/falsify.sh runs/val val val-$TAG-collect        # positive control
```
`falsify_masks_parallel.py` is the experiment script with a parallel boto3 prefetch: all samples of all features are planned first,
the union of the needed batches is fetched ONCE (32 threads, about 260 MB/s; 20-22 GB for a 6-arm x 15-rep run) and cached
(`--cache-dir`); the original fetched each batch with a serial `aws s3 cp`, which is why falsification took HOURS (pitfall 4).
Findings on the 2026-12-18 run (both targets): **0 candidate lines falsified for every feature**, so the levels with falsified masks equal
those with the raw masks and the L3 ranking does not change (val L3: hw-guided 2594, hw-unguided 2556, hw-welltyped 2313,
derived-unguided 2248, derived-hybrid 2200, derived-guided 2182). 108 s (val) and 119 s (symcc) of wall clock. Evidence: reps whose inputs are
all feature-free are used in full (via the lines files, below), mixed reps by 20,000 sampled feature-free inputs per feature
(saturated at 0 from 5k). Controls show the method can falsify: `--assume-all-free` (every input counted as feature-free) falsifies
val 7/101/332 and symcc 0/0/2 lines (annotation/template/error); with `--force-sample` (sampling path only) val 7/101/309.
The sampling path misses 23 rare error lines, so the cap is a limitation (2 symcc error candidates `symcc.rs:725,728` are covered
only in mixed reps).
**The EC2 `rep_NN_final.profdata` cannot be read by a locally built toolchain when the rustc/LLVM versions differ** (the instance
builds with a different rustc than a typical workstation: "unsupported instrumentation profile format version", or 0 lines read back
because function hashes differ). The patched script therefore uses `coverage/rep_NN_lines.json.gz` (written on the instance by
`coverage_analyze.py` with the instance's binary) for all-feature-free reps: its last range is the whole used corpus, so
`covered & candidates` is exactly what the final profdata would give. `fetch_finals.py` still downloads the profdata (optional).
`results/compare_levels.py BEFORE AFTER` prints the before/after table. Without falsification (`FALSIFY=0`), `results/levels.sh R val`
records the levels of the raw masks (this is what was done on the EC2 instances in 2026-12-18; the result is identical).

## 10. PITFALLS (learned the hard way)

1. **`corpus_cut.py` missing from the package.** The tar exclude `*/corpus_*` (meant for corpus directories) silently dropped
   `experiment_scripts/corpus_cut.py`; the collect then failed at the cut (every rep invalid). `package_and_upload.sh` now adds it
   explicitly and `package.sh` verifies the tarball. Never reuse a package from before that fix.
2. **No internet in the default subnet.** With VPC Block Public Access the instance cannot reach the internet: user-data hangs (package
   install/rustup/elan), no SSM. The console (`status.sh`) shows cloud-init stuck. Use `net_up.sh` and launch with `SUBNET_ID`.
3. **IMDS credentials "dispatch failure" with 100+ processes.** 100+ concurrent replay/analysis processes each fetching role credentials
   from the instance metadata service failed. Export static credentials once in the shell that runs the pipeline
   (`remote/env.sh: static_creds`, done by the recovery payloads) and limit the fan-out: `COV_JOBS=32 FEATURE_JOBS=12`
   (`launch.sh` does not forward them; only `run_experiment.sh` reads them).
4. **Falsification on the instance took hours (serial S3 fetches).** Run the collect with `FALSIFY=0` (the default of `launch_run.sh`)
   and falsify afterwards with `results/falsify.sh` (parallel, minutes).
5. **K-path analysis of big guided corpora**: hours and 600+ GB of S3 reads for a 6-arm validation run. Run it separately and in parallel per
   arm (`analysis_bg.sh`) next to the coverage pipeline, and keep the S3 traffic off the NAT with the S3 gateway endpoint (`net_up.sh`).
   It is skipped in REUSE mode by design.
6. **Stopped instances still bill for EBS** (about 0.1 USD/GB-month, 120 GB per instance). A NAT gateway and an Elastic IP bill by the hour.
   `stop.sh` / `net_down.sh` at the end of the day; terminate instances you do not need to restart.
7. **A `sed` with an empty line number clobbered a script.** `L=$(grep -n ... | sed -n 2p | cut -d: -f1); sed -i "${L}s/.*/.../"` with an
   empty `L` became `sed -i "s/.*/.../"`, which rewrote EVERY line of `run_experiment.sh` on the instance. Never patch scripts in place;
   restore them from the package (`RESTORE_SCRIPTS=1`) and pass settings through environment variables. Validate any computed line number.
8. **`-max_len=0` is not unlimited** in libFuzzer (it means the larger of the starting corpus length and 4096). A large cap needs an explicit
   value, e.g. 1 MiB. In the local smoke the cap was not binding at all (the largest unit of a derived arm was 4 KB at 64 KB, 1 MiB and 16 MiB).
9. **A script patched on the instance, then the instance re-used for another attempt**: the next run executes the damaged copy.
   `recover_postprocess.sh ... RESTORE_SCRIPTS=1` re-extracts `experiment_scripts/` first.
10. **Guided derived inputs stay tiny** (about 3 policy nodes against 13 for the unguided derived generator). The normalizing mutator re-encodes
    each input as the canonical form of the draws that led to the result, and draws past the end of the buffer read ZERO (the simplest
    constructor), so growth is not rewarded. The `-extend` targets (`...-normalized-extend`, draws past the end read a fixed pseudo-random stream)
    are the alternative: about 10x slower per attempt (about 300 attempts/s against 3,400) but richer (mean policy nodes 8.8 vs 3.0, 3-paths
    2,288 vs 716, L3 about 2,260 vs 2,100-2,216 in the smoke). They expose the action-spelling divergence more (pitfall 11).
11. **The action-vs-literal Lean/Rust divergence** (section 7.1): without the filter an arm with rich policies fills its violation directory and
    inflates the violation count by hundreds (all 87 violations of the extend smoke were it). Package only AFTER the filter is in the working tree
    (`classify_violations.sh --selftest` passes) and read the `known_action_spelling` counter, not `violations`, for that divergence.
12. **Sparse early coverage points**: the replay ranges are geometric (1k, 2k, 4k, ..., then 64k), so the first real sample of a fast generator
    is at several seconds and everything before it is interpolated from (0, 0). Early-curve statements ("A rises faster than B in the first
    5 s") are therefore NOT measured unless the first range already resolves them; use `experiment_scripts/cov_early.py`/`plot_early30.py`
    (dense replay of small chunks) for the opening seconds, and mark samples (as `early_zoom.py` does).
13. **Hybrid-arm plots show artefacts.** The throughput rate has a dip to 0 around the end of the random phase (libFuzzer loading the seed
    corpus: those executions are neither counted nor logged, but their time is on the timeline) followed by a jump; the cumulative 3-path curve is a
    straight line over the random phase (inputs are placed evenly on the time axis) and flat after libFuzzer takes over with tiny inputs. Real, but caption it.
14. **Analyze-stamping order breaks the CI table.** `coverage_analyze.py` stamps `source_lines_covered`, `source_lines_covered_all`,
    `source_lines_L*` and `source_removed_*` into each rep's `analyze/rep_NN.json`, which the k-path analysis writes. If the analysis finishes
    after the stamping (or a rep file did not exist yet: "WARNING: ... is missing; the rep's coverage is not stamped into it"), the keys are lost and
    `bootstrap_ci.py` stops with `ERROR: metric 'source_lines_covered' is missing from <arm>/analyze/rep_NN.json`; no `bootstrap_ci.json/png`.
    This happened to BOTH 2026-12-18 runs (analysis started in parallel with the coverage pipeline). Fix without a replay:
    `python3 scripts/results/restamp_analyze.py --root runs/val` (idempotent; checked: reproduces the stamped values), then `results/plots.sh`.
    Prevention: finish the analysis before the coverage pipeline's stamping, or run the restamp afterwards.
15. **Plot scripts write into `--root`** and `apply_levels.py` rewrites `coverage/*_over_time.json`, `analyze/rep_NN.json`, `coverage_compare.json`
    and `masks_applied.json` in place. `plots.sh` uses a symlink farm; `levels.sh` makes a backup (`BACKUP=1`). Work on a copy when in doubt.
16. **`valid per s` and friends need `run_secs` from `manifest.json`**; the collect copies the probe's records, so a collect results tree is
    enough for the summary. A rep that failed the integrity gate has no coverage file: "reps" < 15 in the table, and its probe record is still counted
    unless `--exclude-invalid`. SymCC hw-guided rep 02 hit the collect guard (4 x RUN_SECS) in 2026-12-18.
17. **Package once, launch from that package.** The instances build from `s3://$BUCKET/$SRC_PREFIX/src.tgz` at boot: edits after packaging are not
    in the run, and a fix needs a new `SRC_PREFIX`. The Lean archive (`lean_cache.tgz`) must be rebuilt after any Lean change.
18. **Speed comparisons need a quiet machine.** Locally, probes of two generator versions must run one after the other on IDLE cores (other jobs on
    the box change throughput by 10-30%); the EC2 probe instance is the reference. Compare per-attempt rates only from probes that ran alone.
19. **Zsh vs bash**: the helper scripts are bash (`bash script.sh`); `source`-ing them from zsh fails (`BASH_SOURCE`).
20. `launch.sh` forwards only a fixed list of variables to the instance: to change anything else on an instance (core counts, `COV_JOBS`), use
    the recovery payloads or add it to the export block.

## 11. Known issues and open items (as of 2026-12-18)

* **Fundep generator** (proved, 11-26% slower per attempt, richer policies): not in the 2026-12-18 EC2 run; it exposes about 25x more of the
  action-spelling divergence.
* **21 SymCC hybrid probe violations untriaged**; the 7 saved inputs all show DIFFER (section 7.2): triage the rest and root-cause the Lean/Rust term differences.
* **Template slots**: the EC2 feature counts show none for the handwritten arms, but the nightly replay shows slots in about 22% of valid policies. Not reconciled.
* **Size-split starvation in the derived generators**: `isInRange` (variadic) is generated rarely and multi-range calls about 10x rarer than the type prior
  suggests; record `==`/`if` similar. Cause: floors understate the real minimum size (`getAttrPath` has floor 0 for every type), no retry after a failed premise,
  the size split is drawn before the premises are known. Needs a Specimen change (late split or correct floors). Rust `typecheck.rs` variadic branch is covered by handwritten inputs only.
* **Not done**: a rerun of hw-guided with the older libFuzzer settings; a 1 h run (the 2026-12-18 run is 30 min); the extend arm on EC2
  (launch plan: arms `derived-guided-normalized-extend`, `derived-guided-normalized`, `hw-guided`, `MAX_LEN=65536`, package after the filter).

## 12. What was tested

See `TESTED.md` (results of running these scripts against the 2026-12-18 results and in dry-run mode).
