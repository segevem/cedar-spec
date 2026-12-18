# Experiment scripts

Repeated runs of several generators against a differential-testing target (SymCC never-errors by
default), with bootstrap confidence intervals around the median and line coverage over time. The
SymCC comparison is `aws/approaches.symcc-derived-vs-hw.txt`: the generators derived by
Specimen/Basalt (unguided, under libFuzzer, and random-then-libFuzzer), and the handwritten generator
(unguided, under libFuzzer, and well-typed under libFuzzer). Six arms, the same six for validation
(`aws/approaches.validation-derived-vs-hw.txt`).

## What is measured

Every approach runs twice per rep:

| run | logging | length | what it gives |
|---|---|---|---|
| **probe** | none | `RUN_SECS` | the speed of the generator and the target; its timeline (attempts and valid inputs -> seconds) is the TIME AXIS of every result; and N, its attempt count |
| **collect** | every valid input is saved, with its attempt index | **N attempts** (no preset duration) | the corpus (streamed to S3), cut at attempt index <= N |

Both run the same property check. The unit is ATTEMPTS everywhere: an attempt is one input tried,
discards included (unguided: one generation attempt; guided: one execution of the fuzz target,
`guided_log::note_attempt`; libFuzzer runs whose input does not even decode into the target's input
type never reach the target and are not counted).

1. **The probe's completion record.** A probe that ran its full `RUN_SECS` and finished cleanly
   (restarts allowed, but not a crash at the end or the restarts running out) writes
   `<arm>/throughput/probe_final_rep_NN.json` `{arm, rep, attempts, valid, violations, elapsed_secs,
   restarts, ...}` after its timeline `rep_NN.json`; with `STORAGE=s3` both also go at once to
   `s3://$BUCKET/$RESULTS_PREFIX/<arm>/throughput/`. A probe that crashed or was cut short never
   writes it (a stale one is deleted when a probe starts).
2. **The collect stops at N.** It polls for its probe's record (every `PROBE_POLL_SECS`, default 5 s:
   the local file under `PROBE_LOCAL_ROOT`, or the S3 object under `PROBE_S3ROOT`'s results,
   `PROBE_RESULTS_PREFIX`), keeps running until it arrives (it presumes no time), then runs until its
   own attempt count reaches N; if it is already past N, it stops at once. Unguided: the loop stops at
   attempt N. Guided: the supervisor writes N to a stop file, and the fuzz target ends itself (exit 0)
   right after attempt N (`CEDAR_FUZZ_STOP_FILE`; or after the attempt in progress if past N). When
   the record arrives the collect copies it and the probe's timeline into its own `throughput/`.
3. **Every input carries its attempt index**: `corpus/batch_NNNNNN.bin` (1000 inputs) has a sidecar
   `attempts/batch_NNNNNN.bin` (one u64-le per input), and `collect/rep_NN/attempt_index.jsonl` has
   one line per durable batch (inputs, first/last attempt index, counters). Guided: the target names
   each logged file `in_<attempt:015>_<pid>_<n>.bin` (the attempt count continues over restarts via
   `CEDAR_FUZZ_ATTEMPT_OFFSET`). The coverage phase CUTS each rep's corpus at attempt index <= N
   (`corpus_cut.py` -> `<arm>/cut/rep_NN.json`: N, n_inputs_used, n_inputs_total,
   attempts_at_last_used_input, the cut batch, `points`); the replay, `feature_hist`, the k-path
   analysis and the manifests use exactly the first n_inputs_used inputs. Inputs past the cut stay in
   the corpus (and S3) unused.
4. **The time axis is the probe's**: corpus index -> attempt index (the cut's `points`, exact at every
   batch end and at the cut) -> the probe's seconds at that attempt count (interpolated in the probe's
   timeline; `rundata.time_map`; `rundata.time_map_valid` maps through the probe's valid count instead,
   a cross-check). A missing probe record or timeline makes the rep INVALID. The collect's own
   timeline (`throughput/collect_rep_NN.json`) is a diagnostic: `run_health.json` has its rate over
   the probe's (`rate_ratio_collect_over_probe`).
5. **Failure guard, not a stopping rule**: `COLLECT_GUARD_SECS` (default 4 x `RUN_SECS`) of
   wall-clock time; a collect that hits it is killed and INVALID
   (`throughput/collect_invalid_rep_NN.json` with the reason). A rep is DONE only when attempts >= N
   and its marker `throughput/collect_done_rep_NN.json` exists (written only on clean completion).
   A crashed collect is resumed for the remaining ATTEMPTS, `MAX_RESTARTS` times (default 50):
   guided, `run_supervised` restarts libFuzzer with the same working corpus and the attempt count
   continued; unguided, the collect runs as a child of a supervisor process and a restarted child
   continues from its last durable batch (its index line: attempts, inputs, counters; later batches
   are rewritten), from another part of the seed space. Restarts are counted in the marker.

**Valid input, for every SymCC arm:** an input (a schema and one policy) for which at least one
(policy, request environment) pair compiled for SymCC. Every arm also reports its attempts, and its
compiled (policy, env) pairs, per second (`bootstrap_ci.json`, from the probe's counters).

**Valid input, for every validation arm** (`TARGET=validation-drt`, `aws/approaches.validation-derived-vs-hw.txt`):
an input whose schema converted to a `cedar_policy::Schema` and for which the generator produced a policy set.
Ill-typed policies are valid inputs (the validator's error paths are part of what is covered). The Rust-vs-Lean
comparison runs on every such input; a mismatch is a violation (an attempt, not valid, not logged). Whether the
Rust strict validator accepted the policies (`is_well_typed`) is only a per-input property: tag bit 2 (`strict_valid`)
of `feature_hist`, and the counter `inputs_strict_valid` (unguided) / `strict_valid` (guided stats) beside
`no_schema` (guided) of the throughput counters. The well-typed arm filters on it: `validation-welltyped-drt`
(`Corpus::Reject`) for the guided one, `COLLECT_WELLTYPED_ONLY` (approaches named `*-filtered`) for the unguided.
The unguided arms (`ValidationDrt::run`) and the guided targets (`validation_drt::run_and_record`) apply the same rule.
The coverage of a validation run is the Rust
validator's (cedar-policy-core's `validator` module), and its replay goes through `--target rust-only`
(`REPLAY_TARGET`, set by `run_experiment.sh`; the replay binary is built without Lean).

## The hybrid arm (`derived-hybrid-normalized`)

Fuzz targets `symcc-term-drt-never-errors-specimen-hybrid-normalized` and
`validation-drt-specimen-hybrid-normalized`: the body and the mutator of the `-guided-normalized` /
`-normalized` targets, started from a RANDOM phase. `HYBRID_K1` (default 20000) is its length in ATTEMPTS.

How it runs, in one process (`cedar-drt/fuzz/src/hybrid.rs`, called from the target's
`LLVMFuzzerInitialize`, which libFuzzer runs before it loads the corpus directory):

1. **Random phase.** A seeded PRNG (SplitMix64, seeded by the process's libFuzzer seed, so by the rep)
   makes random byte strings of `HYBRID_LEN_MAX` (default `MAX_LEN`, 65536) uniform bytes each, all of the same length. A
   shorter buffer is not enough: the generators read a draw per choice, failed branches included, and
   past the buffer's end every draw reads zero (single-environment schemas, policies without a
   condition). Measured on the first 1000 valid inputs (SymCC target, size 8; `multi_env` = inputs
   whose schema has several request environments, `cond:none` = policies without a condition):

   | source | multi_env | cond:none | nodes | features present |
   |---|---|---|---|---|
   | seeded generator (`derived-unguided`) | 988 | 727 | 4047 | 236 |
   | random bytes, fixed length 256 | 700 | 994 | 26 | 116 |
   | 1024 | 976 | 850 | 1083 | 213 |
   | 4096 | 972 | 824 | 1771 | 215 |
   | 16384 | 972 | 756 | 2882 | 226 |
   | **65536** | 976 | 695 | 4067 | 235 |
   | log-uniform 16..4096 | 444 | 945 | 341 | 176 |

   At 65536 bytes the random-bytes inputs match the seeded generator's. Each string goes
   through the target's own body (the derived generators read their draws from the bytes, then the
   property check), so an attempt is counted, and a valid input logged with its attempt index, as in
   any other run. The phase ends when the global attempt count reaches K1: exactly K1 attempts (the
   policies of the last string that would pass K1 are not run).
2. **Seeds.** Each string's canonical form (`normalize_from_bytes`, flags 0: the draws that lead to
   its result) is written to the corpus directory as a seed file (named by its hash, so equal forms are
   one file).
3. **libFuzzer.** It loads the corpus directory, keeps the seeds that add coverage (its `INITED` line:
   `corp: kept/size`), and mutates from them. Those loading executions replay inputs that were already
   attempted, so they are NOT counted and NOT logged (`guided_log::begin_exec`): the attempt count is
   one count with no repeats, and the corpus holds no input twice. Their wall-clock time is on the
   timeline (the attempt count is flat while they run). libFuzzer's one start-up execution on the
   empty input is counted, as in the other guided arms.

(Normalizing a 64 KB string costs about as much as generating from it, 20 ms, since `normalizeFromBytes`
records its draws in place; it was a log copy per search before, seconds for some strings.)

The probe and the collect run this code with the same K1 and the same libFuzzer seed, so the random
phase makes the same strings in both; only the logging differs. The probe's wall-clock length is
enforced by the target itself (`CEDAR_FUZZ_DEADLINE_SECS`, set by the supervisor), because libFuzzer's
`-max_total_time` starts after the random phase. The collect stops at N as the other guided arms do.

After a crash the supervisor restarts the target with the attempt count continued
(`CEDAR_FUZZ_ATTEMPT_OFFSET`). If the offset is at least K1 the random phase is not redone; if it was
interrupted, only the remaining K1 - offset attempts are made (from another part of the PRNG stream).
The restarted libFuzzer reloads the corpus directory (all the seeds and what it found), again without
counting it.

What happened is in the stats of the run: `throughput/_fuzz_stats_rep_NN.json`,
`collect/_fuzz_stats_rep_NN.json`, keys `hybrid_procs` (per process: attempts, valid inputs and seeds of
the random phase, seconds, corpus files libFuzzer loaded) and `inited` (libFuzzer's `INITED` line per
process, with the number of seeds kept).

## Phases

`run_experiment.sh` takes `PHASES` (a name, or several joined by `+` or `,`):

| `PHASES` | does |
|---|---|
| `probe` | the probe only (and its completion records) |
| `collect` (alias `coverage`) | collect, CUT, k-path analysis, coverage replay with its integrity gate, plots of what it has |
| `plot` | only the CI table and plots, from an `OUT` that holds both (see below) |
| `all` (default) | all the probes, THEN all the collects (one after the other on one instance; each collect finds its record at once), then plots |

A real run puts the two phases on **two instances**, at the same time, each with its own `S3ROOT`, so
that the probes' timing does not share a machine with the logging runs. The collect on B polls S3 for
A's records; it finishes about when A does (later if logging makes it slower than the probe):

```bash
TAG=symcc-derived-vs-hw-$(date -u +%Y%m%d)
cd aws
LEAN_CACHE=1 ./package_and_upload.sh                 # once: the tree and the Lean archive
PHASES=probe   S3ROOT=$TAG-probe                          CONFIRM=1 ./launch.sh   # instance A: no logging
PHASES=collect S3ROOT=$TAG-collect PROBE_S3ROOT=$TAG-probe CONFIRM=1 ./launch.sh   # instance B: logging, cut, coverage
# when both are done:
cd ..; ./merge_results.sh s3://$BUCKET/$TAG-probe/results s3://$BUCKET/$TAG-collect/results /tmp/merged
PHASES=plot OUT=/tmp/merged REPS=15 APPROACHES_FILE=aws/approaches.symcc-derived-vs-hw.txt ./run_experiment.sh
```

The coverage part alone, on a collect's results that are already there (local test:
`KEEP_OUT=1 REUSE_CORPUS_S3ROOT=local PHASES=coverage`; S3: `REUSE_CORPUS_S3ROOT=<collect S3ROOT>
REUSE_RESULTS_PREFIX=<its results>`), re-runs the cut, the replay, `feature_hist` and the manifests.

`launch.sh` without `CONFIRM=1` only prints the plan (instance size, jobs, waves, S3 paths) and makes no
AWS call.

## Cores

One job (one rep of one approach) per **physical** core, at most `nproc/2` jobs, with the first core left
to the system. Each job is pinned (`taskset`) to all hardware threads of its core, so its helper
threads (the corpus drain, the S3 uploads) run on the sibling thread and not on another job's core.
Jobs start rep by rep across all approaches, so that no approach takes all the cores first.
`MAX_PARALLEL` can only lower the number. If there are more jobs than cores they run in waves (a
probe wave lasts `RUN_SECS`; a collect wave until its reps reach their N).

## Settings (environment variables)

| var | default | meaning |
|---|---|---|
| `PHASES` | `all` | see above |
| `REPS` | 5 (15 in `launch.sh`) | runs per approach, the CI sample size |
| `RUN_SECS` | required | the length of the probe (the collect has none: it stops at the probe's attempt count N) |
| `PROBE_LOCAL_ROOT`, `PROBE_S3ROOT`, `PROBE_RESULTS_PREFIX` | `$OUT` with PHASES=all | where the collect finds the probes' records: an OUT holding the probe, or the probe instance's S3ROOT (records under `$PROBE_RESULTS_PREFIX`, default `$PROBE_S3ROOT/results`) |
| `PROBE_POLL_SECS` | 5 | how often the collect polls for its probe's record |
| `COLLECT_GUARD_SECS` | 4 x `RUN_SECS` | failure guard of a collect (wall-clock): hitting it makes the rep INVALID |
| `MAX_RESTARTS` | 50 | restarts of a crashed probe/collect process per rep (more: INVALID) |
| `TARGET` | `symcc-term-never-errors` | also `validation-drt`, `rust-only`, `level-validation-drt` |
| `APPROACHES_FILE` | required | `name generator strategy lean_size [fuzz_target]` per line |
| `HYBRID_K1` | 20000 | the hybrid arm's random phase, in attempts (both the probe and the collect; recorded in `manifest.json`) |
| `MAX_LEN` | 65536 | libFuzzer `-max_len` of every guided arm, and the random buffer of `symcc-arbitrary` |
| `SEED_BASE`, `SEED_STRIDE` | 0, 1e9 | rep *i* starts the generators at `SEED_BASE + i*SEED_STRIDE`; libFuzzer's seed is `SEED_BASE + i + 1` (never 0, which means random) |
| `STORAGE` | `s3` | `s3` or `local` (a local test keeps the corpus on disk) |
| `OUT` | `../exp_ci_results` | output root; wiped at the start of a probe or collect unless `KEEP_OUT=1` |
| `FUZZ_BIN_DIR`, `FUZZ_FEATURES`, `FUZZ_TOOLCHAIN` | cargo target dir, empty, `+nightly` | where the built cargo-fuzz binaries are, with which features they were built, with which toolchain |
| `SANCOV_RESTRICT`, `SANCOV_CRATES` | 1, by `TARGET` | libFuzzer's coverage feedback only from the code under test (below); 0 = plain `cargo fuzz build` |
| `GUIDED_LEN_CONTROL` | 0 | guided arms run with `-len_control=0` (as the nightly campaign: full-size inputs from the start); 1 keeps libFuzzer's slow length ramp. The guided arms also get `-rss_limit_mb=8192` |
| `REPLAY_FIRST_INPUTS`, `REPLAY_CAP_INPUTS` | 1000, 64000 | the replay's range sizes (below) |
| `CEDAR_DERIVED_BUDGET`, `CEDAR_DERIVED_COUNT` | 8, 4 | request-environment budget and policies per schema of the unguided derived generator (the guided targets use the same fixed numbers) |

## Output layout

```
$OUT/
  manifest.json                    settings, per-rep seeds, git commit (run_secs is read by the plots)
  bootstrap_ci.{json,png}          median + 95% CI per approach and metric
  over_time_*.png                  per-metric curves; coverage_compare.*, treemaps
  invalid_reps.json                reps that failed the integrity gate, with the reason
  coverage_compare.json            per-approach union, and the overlap of EVERY pair of approaches
  <approach>/
    throughput/rep_NN.json              probe timeline (one point per second at most) + counters: THE time axis
    throughput/probe_final_rep_NN.json  probe completion record (N = attempts); only a completed probe has it
    throughput/_fuzz_stats_rep_NN.json  probe raw stats, guided arms
    throughput/collect_rep_NN.json      collect's own timeline (diagnostic), same format, every arm
    throughput/collect_done_rep_NN.json collect completion marker (N, attempts_at_stop, inputs, restarts, ...)
    throughput/collect_invalid_rep_NN.json  why a collect did not complete (guard, restarts)
    collect/_fuzz_stats_rep_NN.json     collect raw stats, guided arms
    collect/rep_NN/attempt_index.jsonl  one line per durable corpus batch (local corpus: collect/rep_NN/{corpus,attempts}/)
    cut/rep_NN.json                     the cut at attempt index <= N (corpus_cut.py)
    analyze/rep_NN.json                 k-paths, unique inputs, lines covered
    coverage/rep_NN_over_time.json      coverage at the end of each replay range
    coverage/rep_NN_gate.json           the integrity gate's numbers for the rep
```

`rundata.py` is the one reader of these files for the plots and the CI table. A missing file is an
error that names the file; there is no fallback to another rep, to the probe, or to a raw index.

## Feature incidence, per-input tags, per-rep manifests

In the coverage phase, next to the replay, `feature_hist` (`src/bin/feature_hist.rs`, built with the other
binaries; `FEATURES=0` turns it off, `FEATURE_JOBS`/`FEATURE_THREADS` size it) streams every rep's corpus (S3
or local) and writes `<arm>/features/rep_NN.json` (totals plus one block per 1000-input batch window: per
feature the number of policies, or inputs for schema/validity features, that have it, and the occurrences;
numeric distributions as sum/max/histogram) and `rep_NN.tags.bin`, one byte per input in corpus order
(bit 0 annotation-free, 1 static, 2 passes the strict validator, 3 some symcc pair compiled, 4 every pair
compiled, 6 analysis panicked, 7 decode failed). `plot_features.py` makes `features_*.png`,
`features_summary.json` (incl. the features each arm/side never produces) and `features_table.txt`.
`make_manifest.py` writes `<arm>/manifest/rep_NN.json` (corpus batch keys in order with counts, timeline,
feature and coverage files). Each rep's final merged coverage data is kept as
`<arm>/coverage/rep_NN_final.profdata` (+ `rep_NN_summary.json`, the llvm-cov summary export); reading the
profdata needs the replay binary whose hash is in `coverage_replay.json`. Common types are inlined in the corpus
schemas (the protobuf is the resolved schema) so they cannot be counted; template slots only show in
`i:has_template`/`p:template_linked` (linked policies have the slots filled).
`feature_hist --dump N` prints N decoded inputs with their features, for spot checks.

## In-scope coverage, feature masks and the stacked levels

Headline coverage counts only IN-SCOPE lines (`scope_masks.py`, files in `masks/`): `COVERAGE_SCOPE_FILE`
(default by TARGET: `masks/scope_symcc.tsv` for `symcc-*`, `masks/scope_validator.tsv` otherwise; empty turns
it off). `covered_lines` in `coverage/rep_NN_over_time.json` and `source_lines_covered` in the CI table are the
scoped counts; `covered_lines_all` / `source_lines_covered_all` keep the unscoped ones. Scope and mask files name
lines `<crate>/src/...`; llvm-cov's absolute names are normalized to that suffix (`scope_masks.norm_path`).

The scope excludes the CANDIDATE lines (`masks/M_{annotation,template,error}.tsv`: lines that, by static
call-graph analysis, only that feature can reach), so the stacked levels add them back: L0 = covered lines of
the scope plus the candidate lines of its files; L1 = L0 minus the annotation mask; L2 = L1 minus the template
mask; L3 = L2 minus the error mask (`covered_lines_L0..L3`, `source_lines_L0..L3`, `source_removed_<feature>`).
`falsify_masks.py` first removes from each candidate set the lines that some input WITHOUT the feature covers
(tags of `feature_hist`: annotation_free, static, strict_valid [+ symcc_all_compiled]); it uses the kept final
profdata of reps whose inputs are all feature-free and a replayed random sample (`--cap`, default 20000) of the
others, and writes `$OUT/masks/M_<feature>.falsified.tsv` (the mask) and `falsify_report.{json,txt}`.
`apply_levels.py` recomputes the levels with those masks from `coverage/rep_NN_lines.json.gz` (no replay).
`run_experiment.sh` does both after the manifests (`FALSIFY=0` skips them) and plots `levels_over_time.png`,
`levels_final.png`, `levels_table.txt` (`plot_levels.py`); `bootstrap_ci.json` has the levels, the masks' sizes.
`levels_from_final.py` gives the final levels of any run from its kept profdata (and lists the masked lines
covered, by function, for a spot check).

## Coverage replay, ranges and the integrity gate

The corpus is objects of 1000 inputs (S3, or local files of the same format). The replay covers the
first n_inputs_used inputs of the cut, in ranges of **1k, 2k, 4k, ... inputs, then a constant 64k**,
each replayed by its own process; the last range stops at the cut inside its batch (`--replay-take`).
Coverage after range *k* is the merge of ranges 0..*k*: a real sample at the corpus index where the
range ends, mapped to a time on the PROBE's clock through that input's attempt index. The plots draw
only these real samples as markers, and keep each rep's final point.

A rep is **valid** only if its cut is ok (the probe's record and timeline exist; the collect's marker
exists, names the same N, attempts_at_stop >= N; the attempt index is consecutive full batches and
matches the marker; the cut batch's sidecar has one strictly increasing index per input; the corpus
and attempts hold exactly the batches written), every range produced a profraw and decoded all its
entries, the replayed inputs equal n_inputs_used, and (`make_manifest.py`) the inputs analyzed by
`feature_hist` equal it too. Otherwise the rep is **INVALID**: it is left out of every result, listed
in the log and in `invalid_reps.json` (the cut's reasons too), counted in the legend of the plots, and
`coverage_analyze.py` / `make_manifest.py` exit with 3. Nothing is dropped silently.

`run_health.py` prints, per rep: N, the collect's attempts at its stop (and overshoot past N), inputs
used/logged, restarts (probe/collect), violations, and the collect/probe rate ratio. The CI table
(`bootstrap_ci.json`) also has the probe's attempts N, valid inputs and discards (attempts - valid -
violations).

## Prerequisites and building

```bash
cd cedar-lean && ../cedar-lean-ffi/build_lean_lib_gen.sh          # libCedarFFIGen_all.a (the derived generators)
source ../cedar-drt/set_env_vars.sh
cd ../cedar-drt/coverage
cargo build --release --features specimen-gen,symcc,s3            # probe + collect binary
RUSTC_WRAPPER=$PWD/experiment_scripts/instrument_cedar_only.sh INSTRUMENT_CRATES="cedar_policy_symcc cedar_drt_coverage" \
  cargo build --release --bin cedar-drt-coverage --features profraw,s3,specimen-gen,symcc --target-dir target_cov
cd ../fuzz && RUSTC_WRAPPER=$PWD/../coverage/experiment_scripts/sancov_wrapper.sh SANCOV_CRATES=cedar_policy_core,cedar_policy \
  cargo +nightly fuzz build -O -s none --features specimen-gen --target-dir target-sancov-cedar_policy_core-cedar_policy <target>
```

Plain `cargo fuzz build` instruments every crate of the fuzz binary for libFuzzer (sancov): the
handwritten generator, the harness, the FFI and the dependencies. Then libFuzzer keeps inputs that
are new for the generator or the harness, and the derived (Lean) generator, which is not
instrumented, gets no such feedback. So the guided targets are built through `sancov_wrapper.sh`
(a `RUSTC_WRAPPER`), which removes the sancov flags from every crate not in `SANCOV_CRATES`:
the validator crates `cedar_policy_core,cedar_policy` for the validation targets and
`cedar_policy_symcc` for `symcc-*` targets (`sancov_env.sh` picks them from `TARGET`). Both
generators are then guided by the same code. `SANCOV_RESTRICT=0` gives the plain build. The two
builds use different cargo target dirs (cargo does not see `SANCOV_CRATES`). Before the timed
phases `run_experiment.sh` runs `check_sancov.py` on each guided binary (counters per crate, from
the sancov PC table and the DWARF compile units), stops if a counter is outside `SANCOV_CRATES`,
and writes the table to `manifest.json` (`sancov_restrict`, `sancov_crates`, `sancov_check`).

`aws/user_data_body.sh` does all of this on the instance (from the prebuilt Lean archive, `LEAN_CACHE=1`
in `package_and_upload.sh`). The Specimen pin in `cedar-lean/lakefile.lean` is a local `file://` URL;
`package_and_upload.sh` has a `SPECIMEN_GIT_URL` placeholder to put the GitHub URL into the packaged copy
once the branch is pushed.

## Reproducibility and bugs

A rep starts the derived generators at a distinct seed (the Lean side scrambles it, so consecutive seeds
are independent), and `SEED_STRIDE` is much larger than the inputs a rep makes, so reps do not overlap. On a
Rust/Lean mismatch the target returns a violation instead of crashing (guided too: the target records
it and goes on); the collect saves the repro (`collect/rep_NN/violations/`, and S3), and the replay
counts mismatches in `coverage/rep_NN_gate.json`. A fuzzer that exits early anyway is restarted, and
the early exit is reported with its stderr (`collect/rep_NN_stderr.log`) and artifacts.
