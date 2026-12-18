#!/bin/bash
#
# The SymCC (or validation) generator-comparison experiment: REPS independent repetitions of each
# approach, a bootstrap CI around the median, and coverage over time.
#
# THE PHASES. Every approach is run twice per rep, on purpose:
#   probe    a run of RUN_SECS with NO logging (the same property check): the speed of the generator
#            and the target, and the timeline attempts/valid -> seconds. When, and only when, it
#            COMPLETED its full run cleanly, it publishes <arm>/throughput/probe_final_rep_NN.json
#            (attempts N, valid, violations, elapsed, restarts); with STORAGE=s3 also to
#            s3://$BUCKET/$RESULTS_PREFIX/<arm>/throughput/ (its timeline first, then the record).
#   collect  a run WITH logging and NO preset duration: it makes the corpus, each input tagged with the
#            attempt index at which it was made, and runs until it has made N attempts, N being the
#            probe's. It polls for the probe's record (every PROBE_POLL_SECS=5 s; the local file under
#            PROBE_LOCAL_ROOT, or the S3 object under PROBE_S3ROOT), keeps running until it arrives,
#            then stops at N attempts (at once if already past N). COLLECT_GUARD_SECS (default
#            4*RUN_SECS) is a failure guard only: a collect that hits it is INVALID. A crashed collect
#            is resumed for the remaining attempts (MAX_RESTARTS). Then: the CUT of every corpus at
#            attempt index <= N (corpus_cut.py), the k-path analysis, the line-coverage replay (with an
#            integrity gate per rep) and the plots, whose time axis is the PROBE's seconds (an input's
#            attempt index mapped through the probe's attempts->seconds timeline).
# The two phases can run on two instances at once (A: PHASES=probe; B: PHASES=collect with
# PROBE_S3ROOT=<A's S3ROOT>), or on one (PHASES=all: all the probes first, then all the collects,
# one after the other; each collect then finds its probe's record at once).
#
#   PHASES=probe       the probe only
#   PHASES=collect     collect + cut + analyze + coverage + plots (alias: coverage, collect+coverage)
#   PHASES=plot        only the plots and the CI table, from an $OUT that holds both (see merge_results.sh)
#   PHASES=all         probe, then collect (one after the other), then plots   [default]
#
# Every knob below is overridable from the environment, e.g.:
#   RUN_SECS=60 REPS=2 STORAGE=local PHASES=all ./run_experiment.sh
#
# A Rust-vs-Lean DISAGREEMENT (a "violation") never ends a run: the unguided arms and the guided fuzz
# targets record it (counted; the first distinct inputs saved under <arm>/collect/rep_NN/violations/,
# uploaded with the results), keep the input out of the corpus, and go on. A guided fuzzer that
# exits early anyway (crash, OOM, timeout) is restarted (MAX_RESTARTS, FUZZ_TIMEOUT_SECS): the probe
# for the time that remains, the collect for the ATTEMPTS that remain. Per rep, N, the attempts at
# the stop, the inputs used after the cut, the restarts and the violations are in run_health.json
# and in the CI table.
#
# The hybrid arm (`derived-hybrid-normalized`, fuzz target `*-specimen-hybrid-normalized`) runs
# HYBRID_K1 attempts (default 20000) of random generation first, writes their canonical byte strings as
# libFuzzer's seed corpus, then lets libFuzzer run from it, under one attempt count (see README).
#
# Reproducibility: the settings, the per-rep seeds and the git commit are written to $OUT/manifest.json.
set -u

# ------------------------------- settings ----------------------------------
# One config file drives everything. Precedence: environment > CONFIG > built-in defaults (the
# example config uses `: "${VAR:=...}"` so the environment still wins).
CONFIG="${CONFIG:-}"
[[ -n "$CONFIG" && -f "$CONFIG" ]] && { echo "sourcing config: $CONFIG"; source "$CONFIG"; }

COVERAGE_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
REPO_ROOT="$(cd "$COVERAGE_DIR/../.." && pwd)"
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export PYTHONPATH="$SCRIPT_DIR${PYTHONPATH:+:$PYTHONPATH}"   # the plots import rundata
# Two binaries: `$BIN` (cedar-experiment, uninstrumented) runs the probe and the collect;
# `$BIN_DRT_COV` (cedar-drt-coverage, instrument-coverage on the code under test only) replays the
# corpus for line coverage.
BIN="${BIN:-$COVERAGE_DIR/target/release/cedar-experiment}"
BIN_DRT_COV="${BIN_DRT_COV:-$COVERAGE_DIR/target_cov/release/cedar-drt-coverage}"
FUZZ_DIR="${FUZZ_DIR:-$REPO_ROOT/cedar-drt/fuzz}"
FUZZ_TOOLCHAIN="${FUZZ_TOOLCHAIN:-+nightly}"   # "" = the default toolchain
# sancov (libFuzzer's feedback) on the code under test only: SANCOV_RESTRICT (default 1) and
# SANCOV_CRATES (default by TARGET), and the cargo target dir of the fuzz build (sancov_env.sh).
TARGET="${TARGET:-symcc-term-never-errors}"
source "$SCRIPT_DIR/sancov_env.sh"
# Where `cargo fuzz build` puts the fuzz binaries. The guided runs execute them from here directly
# (which avoids cargo's build lock when many reps start together).
FUZZ_BIN_DIR="${FUZZ_BIN_DIR:-$FUZZ_CARGO_TARGET_DIR/x86_64-unknown-linux-gnu/release}"
FUZZ_FEATURES="${FUZZ_FEATURES:-}"             # e.g. specimen-gen (the targets on the derived generators)
# libFuzzer's -max_len, the same for every guided arm.
MAX_LEN="${MAX_LEN:-65536}"
# The hybrid arms (`*-hybrid-normalized` fuzz targets): attempts of RANDOM generation before libFuzzer
# takes over. The probe and the collect of an arm run the same schedule with the same K1 (both inherit
# this variable); the other arms ignore it.
HYBRID_K1="${HYBRID_K1:-20000}"
export FUZZ_BIN_DIR FUZZ_TOOLCHAIN FUZZ_FEATURES MAX_LEN HYBRID_K1

REPS="${REPS:-5}"                        # runs per approach (the CI sample size)
TARGET="${TARGET:-symcc-term-never-errors}"  # symcc-term-never-errors | validation-drt | rust-only | level-validation-drt
export TARGET                            # the oracle of the probe and the collect (--target)
# The oracle of the coverage replay (coverage_analyze.py, --target). A validation target replays through
# the Rust validator only (`rust-only`): the coverage measured is cedar-policy's validator, and the Lean
# half of validation-drt hangs the proto replay. Every other target replays through itself.
case "$TARGET" in
  validation-drt|level-validation-drt) REPLAY_TARGET="${REPLAY_TARGET:-rust-only}";;
  *) REPLAY_TARGET="${REPLAY_TARGET:-$TARGET}";;
esac
export REPLAY_TARGET
RUN_SECS="${RUN_SECS:-}"                 # the length of the PROBE in seconds (3600 = 1 h); the collect has no
                                         # length, it stops at the probe's attempt count
export COLLECT_GUARD_SECS="${COLLECT_GUARD_SECS:-}"   # failure guard of a collect (default 4*RUN_SECS)
SEED_BASE="${SEED_BASE:-0}"              # rep i starts the generators at SEED_BASE + i*SEED_STRIDE
                                         # (libFuzzer's seed is SEED_BASE + i + 1, never 0)
SEED_STRIDE="${SEED_STRIDE:-1000000000}" # spacing between the reps' seeds (so their inputs differ)
STORAGE="${STORAGE:-s3}"                 # s3 | local
BUCKET="${BUCKET:-__S3_BUCKET__}"
S3ROOT="${S3ROOT:-typecheck-ci-$(printf '%s' "${EXP_TAG:-run}")}"
RESULTS_PREFIX="${RESULTS_PREFIX:-$S3ROOT/results}"   # where this run's results go in S3 (the probe's records too)
OUT="${OUT:-$COVERAGE_DIR/exp_ci_results}"
CPU_PIN="${CPU_PIN:-1}"
BOOTSTRAP="${BOOTSTRAP:-10000}"          # bootstrap resamples (bootstrap_ci.py)
# The replay of a rep's corpus is cut into ranges of 1k, 2k, 4k, ... inputs, then a constant size.
REPLAY_FIRST_INPUTS="${REPLAY_FIRST_INPUTS:-1000}"
REPLAY_CAP_INPUTS="${REPLAY_CAP_INPUTS:-64000}"
AWS_PROFILE_NAME="${AWS_PROFILE:-default}"
PHASES="${PHASES:-all}"
# FEATURE INCIDENCE (feature_hist): per corpus, in the coverage phase, in parallel with the replay.
#   FEATURES=0 turns it off; FEATURE_JOBS reps at a time (default nproc/4), FEATURE_THREADS workers each.
FEATURES="${FEATURES:-1}"
FEATURE_JOBS="${FEATURE_JOBS:-$(( $(nproc 2>/dev/null || echo 8) / 4 > 0 ? $(nproc 2>/dev/null || echo 8) / 4 : 1 ))}"
FEATURE_THREADS="${FEATURE_THREADS:-2}"
BIN_FEATURES="${BIN_FEATURES:-$COVERAGE_DIR/target/release/feature_hist}"

NCORES="$(nproc 2>/dev/null || echo 8)"

# ------------------------------- phases ------------------------------------
PHASE_SET=",$(printf '%s' "$PHASES" | tr '+ ' ',,'),"
PHASE_SET="${PHASE_SET//,coverage,/,collect,}"
if [[ "$PHASE_SET" == *,all,* ]]; then PHASE_SET=",probe,collect,plot,"; fi
want() { [[ "$PHASE_SET" == *",$1,"* ]]; }
for p in ${PHASE_SET//,/ }; do
  case "$p" in probe|collect|plot) ;; *) echo "ERROR: unknown phase '$p' in PHASES=$PHASES (probe|collect|coverage|plot|all)" >&2; exit 1;; esac
done
# which metric groups this run can report (bootstrap_ci.py --groups)
GROUPS_LIST=""
if want plot && ! want probe && ! want collect; then GROUPS_LIST="probe,analyze,coverage"; else
  want probe && GROUPS_LIST="probe"
  want collect && GROUPS_LIST="${GROUPS_LIST:+$GROUPS_LIST,}analyze,coverage"
fi

# Approaches: "name generator strategy lean_size [fuzz_target]". `generator` is a cedar-experiment
# --generator value, `strategy` its variant (for lean-schema-typeof: derived), `lean_size` the
# generators' size. A fifth column (a cargo-fuzz target name) makes the approach GUIDED: libFuzzer runs
# that target, and the corpus is every input the target counted as valid. Omit it (or "-") for the
# unguided path (seeded generator + the target, in one process). Source order: APPROACHES_FILE (one
# entry per line, '#' comments ok), else a preset APPROACHES array.
if [[ -n "${APPROACHES_FILE:-}" && -f "${APPROACHES_FILE}" ]]; then
  APPROACHES=()
  while IFS= read -r line; do
    [[ -z "$line" || "$line" =~ ^[[:space:]]*# ]] && continue
    APPROACHES+=("$line")
  done < "$APPROACHES_FILE"
elif [[ -z "${APPROACHES_SET:-}" ]]; then
  echo "ERROR: no approaches: set APPROACHES_FILE (see aws/approaches.symcc-derived-vs-hw.txt) or APPROACHES+APPROACHES_SET" >&2
  exit 1
fi

# --------------------------- preconditions ---------------------------------
# On EC2 the box uses its INSTANCE ROLE and has no named profile, so USE_INSTANCE_ROLE=1 there.
if [[ "${USE_INSTANCE_ROLE:-0}" == "1" ]]; then unset AWS_PROFILE; else export AWS_PROFILE="$AWS_PROFILE_NAME"; fi
source "$REPO_ROOT/cedar-drt/set_env_vars.sh" >/dev/null 2>&1 || true

ts() { date -u +%H:%M:%S; }
log() { echo "[$(ts)] $*"; }
die() { echo "ERROR: $*" >&2; exit 1; }

if want probe || want collect; then
  [[ -x "$BIN" ]] || die "cedar-experiment not found at $BIN. Build it: (cd $COVERAGE_DIR && cargo build --release --features specimen-gen,symcc,s3)"
  [[ -n "$RUN_SECS" ]] || die "RUN_SECS is required: it is the length of the probe (and sets the collect's default guard)."
fi
# Where the collect finds the probe's completion records: PROBE_LOCAL_ROOT (an OUT holding the probe,
# e.g. this run's own with PHASES=all), or PROBE_S3ROOT (the S3ROOT of the probe instance; its results
# prefix is PROBE_RESULTS_PREFIX, default $PROBE_S3ROOT/results).
if want collect && [[ -z "${REUSE_CORPUS_S3ROOT:-}" ]]; then
  if [[ -z "${PROBE_LOCAL_ROOT:-}" && -z "${PROBE_S3ROOT:-}" ]]; then
    if want probe || [[ "${KEEP_OUT:-0}" == "1" ]]; then PROBE_LOCAL_ROOT="$OUT"
    else die "PHASES=$PHASES collects without a probe in this run: set PROBE_S3ROOT (the probe instance's S3ROOT) or PROBE_LOCAL_ROOT (an OUT that holds the probe)"; fi
  fi
fi
probe_final_loc() { # <arm> <rr>: where the probe of this arm and rep publishes its completion record
  if [[ -n "${PROBE_LOCAL_ROOT:-}" ]]; then echo "$PROBE_LOCAL_ROOT/$1/throughput/probe_final_rep_$2.json"
  else echo "s3://$BUCKET/${PROBE_RESULTS_PREFIX:-$PROBE_S3ROOT/results}/$1/throughput/probe_final_rep_$2.json"; fi
}
# After a probe: with STORAGE=s3, publish its timeline and then its completion record (if it wrote one)
# to the run's S3 results at once, so that a collect on another instance can see it.
probe_publish() { # <arm> <rr>
  [[ "$STORAGE" == "s3" ]] || return 0
  local d="$OUT/$1/throughput" dst="s3://$BUCKET/$RESULTS_PREFIX/$1/throughput"
  [[ -f "$d/probe_final_rep_$2.json" ]] || return 0
  [[ -f "$d/_fuzz_stats_rep_$2.json" ]] && aws s3 cp "$d/_fuzz_stats_rep_$2.json" "$dst/_fuzz_stats_rep_$2.json" --quiet
  aws s3 cp "$d/rep_$2.json" "$dst/rep_$2.json" --quiet && aws s3 cp "$d/probe_final_rep_$2.json" "$dst/probe_final_rep_$2.json" --quiet \
    || echo "WARNING: publishing the probe record of $1 rep $2 to S3 FAILED"
}
export -f probe_publish 2>/dev/null || true
is_guided() { [[ -n "${1:-}" && "${1:-}" != "-" ]]; }
if want collect && [[ "$STORAGE" != "s3" ]]; then
  log "STORAGE=$STORAGE: the corpus stays on local disk (a local test; the real run uses S3)"
fi

# Start from a CLEAN output dir, so that no stale file of another run is ever read as this run's.
# KEEP_OUT=1 keeps it (to add a phase to an earlier one). PHASES=plot never wipes.
if (want probe || want collect) && [[ "${KEEP_OUT:-0}" != "1" ]]; then rm -rf "$OUT"; fi
mkdir -p "$OUT"

# ------------------------------- cores --------------------------------------
# One job per PHYSICAL core, pinned to all the hardware threads of that core (a job's helper threads,
# such as the corpus drain, then run on the sibling thread, not on another job's core), and at most
# nproc/2 jobs, with the first core left to the system. MAX_PARALLEL can lower the count.
mapfile -t CPU_GROUPS < <(lscpu -p=CPU,CORE,SOCKET 2>/dev/null | grep -v '^#' | awk -F, '
  { k=$2","$3; if (!(k in g)) { o[++n]=k; g[k]=$1 } else g[k]=g[k]","$1 }
  END { for (i=1;i<=n;i++) print g[o[i]] }')
if (( ${#CPU_GROUPS[@]} == 0 )); then CPU_GROUPS=($(seq 0 $((NCORES-1)))); fi
(( ${#CPU_GROUPS[@]} > 2 )) && CPU_GROUPS=("${CPU_GROUPS[@]:1}")   # leave the first core to the system
NSLOTS=${#CPU_GROUPS[@]}
HALF=$(( NCORES / 2 > 0 ? NCORES / 2 : 1 ))
(( NSLOTS > HALF )) && NSLOTS=$HALF
MAX_PARALLEL="${MAX_PARALLEL:-$NSLOTS}"
(( MAX_PARALLEL > NSLOTS )) && { log "MAX_PARALLEL=$MAX_PARALLEL lowered to $NSLOTS (one job per physical core, at most nproc/2)"; MAX_PARALLEL=$NSLOTS; }
NSLOTS=$MAX_PARALLEL
declare -A SLOT_PID
# Start "$1" (a shell command) in a free slot, waiting for one. Slots, not a rotating counter: a job
# that ends early frees ITS core, and no two live jobs ever share a core.
launch() {
  local s
  while true; do
    for (( s=0; s<NSLOTS; s++ )); do
      local pid="${SLOT_PID[$s]:-}"
      if [[ -z "$pid" ]] || ! kill -0 "$pid" 2>/dev/null; then break 2; fi
    done
    wait -n 2>/dev/null || sleep 1
  done
  if [[ "$CPU_PIN" == "1" ]]; then taskset -c "${CPU_GROUPS[$s]}" bash -c "$1" & else bash -c "$1" & fi
  SLOT_PID[$s]=$!
}

# ------------------------------- manifest -----------------------------------
write_manifest() {
  {
    echo "{"
    echo "  \"reps\": $REPS,"
    echo "  \"target\": \"$TARGET\","
    echo "  \"storage\": \"$STORAGE\","
    echo "  \"run_secs\": ${RUN_SECS:-null},"
    echo "  \"phases\": \"$PHASES\","
    echo "  \"max_len\": $MAX_LEN,"
    echo "  \"hybrid_k1\": $HYBRID_K1,"
    echo "  \"sancov_restrict\": $SANCOV_RESTRICT,"
    echo "  \"sancov_crates\": \"$SANCOV_CRATES\","
    # The guided binaries' sancov counters per crate (GUIDED PREP below; check_sancov.py).
    local sc first_sc=1
    echo -n "  \"sancov_check\": {"
    for sc in "$OUT"/sancov/*.json; do
      [[ -f "$sc" ]] || continue
      [[ $first_sc == 0 ]] && echo -n ","; first_sc=0
      echo -n "\"$(basename "$sc" .json)\": $(tr -d '\n' < "$sc")"
    done
    echo "},"
    echo "  \"seed_base\": $SEED_BASE,"
    echo "  \"seed_stride\": $SEED_STRIDE,"
    echo "  \"bootstrap_resamples\": $BOOTSTRAP,"
    echo "  \"jobs_in_parallel\": $NSLOTS,"
    echo "  \"git_commit\": \"$(cd "$REPO_ROOT" && git rev-parse HEAD 2>/dev/null || echo unknown)\","
    echo "  \"approaches\": ["
    local first=1 a name gen strat size ftarget seeds fseeds ftj guidedj rep
    for a in "${APPROACHES[@]}"; do
      read -r name gen strat size ftarget <<<"$a"
      seeds="["; fseeds="["
      for (( rep=0; rep<REPS; rep++ )); do
        [[ $rep -gt 0 ]] && { seeds+=", "; fseeds+=", "; }
        seeds+=$(( SEED_BASE + rep * SEED_STRIDE )); fseeds+=$(( (SEED_BASE + rep) % 2147483646 + 1 ))
      done
      seeds+="]"; fseeds+="]"
      if is_guided "$ftarget"; then ftj="\"$ftarget\""; guidedj=true; else ftj="null"; guidedj=false; fi
      [[ $first == 0 ]] && echo ","; first=0
      printf '    {"name": "%s", "generator": "%s", "strategy": "%s", "lean_size": %s, "guided": %s, "fuzz_target": %s, "rep_seeds": %s, "libfuzzer_seeds": %s}' \
        "$name" "$gen" "$strat" "$size" "$guidedj" "$ftj" "$seeds" "$fseeds"
    done
    echo ""; echo "  ]"; echo "}"
  } > "$OUT/manifest.json"
}
if want probe || want collect; then write_manifest; log "manifest -> $OUT/manifest.json"; fi
if want plot && [[ ! -f "$OUT/manifest.json" ]]; then die "no $OUT/manifest.json: PHASES=plot needs the merged results (merge_results.sh)"; fi

# =========================== GUIDED PREP ===================================
# Build any missing cargo-fuzz binary before the timed phases, so that no run pays the compile.
if want probe || want collect; then
  declare -A _FT_SEEN
  for a in "${APPROACHES[@]}"; do
    read -r _ _ _ _ ftarget <<<"$a"
    is_guided "$ftarget" || continue
    [[ -n "${_FT_SEEN[$ftarget]:-}" ]] && continue
    _FT_SEEN[$ftarget]=1
    if [[ ! -x "$FUZZ_BIN_DIR/$ftarget" ]]; then
      log "building fuzz target '$ftarget' (cargo fuzz build, SANCOV_RESTRICT=$SANCOV_RESTRICT SANCOV_CRATES=$SANCOV_CRATES)"
      fuzz_build "$ftarget" "$FUZZ_FEATURES" > "$OUT/fuzz_build_${ftarget}.log" 2>&1 \
        || die "cargo fuzz build failed for $ftarget (see $OUT/fuzz_build_${ftarget}.log)"
    fi
    # Which crates give libFuzzer its feedback: the counters per crate, into the manifest. With
    # SANCOV_RESTRICT=1 a counter outside SANCOV_CRATES (e.g. a stale plain build) is fatal.
    mkdir -p "$OUT/sancov"
    sancov_check "$FUZZ_BIN_DIR/$ftarget" "$OUT/sancov/$ftarget.json" \
      || die "sancov check failed for $FUZZ_BIN_DIR/$ftarget (SANCOV_CRATES=$SANCOV_CRATES)"
  done
  write_manifest
fi

s3flags_for() { # <approach name>
  [[ "$STORAGE" == "s3" ]] && echo "--s3-bucket $BUCKET --s3-prefix $S3ROOT/$1"
}

# ================================ PROBE ======================================
# Every rep of every approach, a run of RUN_SECS with no logging. The jobs are started rep by rep
# across all approaches (not approach by approach), so that if there are more jobs than cores, no
# approach monopolises them.
if want probe; then
  log "PROBE: ${#APPROACHES[@]} approaches x $REPS reps x ${RUN_SECS}s, $NSLOTS jobs at a time, no logging"
  for (( rep=0; rep<REPS; rep++ )); do
    rr=$(printf '%02d' "$rep")
    for a in "${APPROACHES[@]}"; do
      read -r name gen strat size ftarget <<<"$a"; mkdir -p "$OUT/$name"
      pub="STORAGE=$STORAGE OUT='$OUT' BUCKET=$BUCKET RESULTS_PREFIX='$RESULTS_PREFIX' probe_publish $name $rr"
      if is_guided "$ftarget"; then
        launch "$BIN throughput --guided --fuzz-target $ftarget --target $TARGET \
          --duration $RUN_SECS --single-rep $rep --seed-base $SEED_BASE --seed-stride $SEED_STRIDE \
          --output-dir '$OUT/$name' --snapshot-interval 1 > '$OUT/$name/probe_rep$rr.log' 2>&1; $pub"
      else
        # PROBE_NO_KPATH: the probe measures the generator and the target only.
        launch "PROBE_NO_KPATH=1 $BIN throughput --generator $gen --strategy $strat --lean-size $size \
          --target $TARGET --buffer-size $MAX_LEN --duration $RUN_SECS --single-rep $rep --seed-base $SEED_BASE --seed-stride $SEED_STRIDE \
          --output-dir '$OUT/$name' --snapshot-interval 1 > '$OUT/$name/probe_rep$rr.log' 2>&1; $pub"
      fi
    done
  done
  wait
  log "PROBE done"
fi

# =============================== COLLECT =====================================
# Every rep of every approach, a run with logging until the probe's attempt count: the corpus.
if want collect; then
  if [[ -z "${REUSE_CORPUS_S3ROOT:-}" ]]; then
    log "COLLECT: ${#APPROACHES[@]} approaches x $REPS reps, each until its probe's attempt count (no time limit; guard ${COLLECT_GUARD_SECS:-$((4*RUN_SECS))}s), $NSLOTS jobs at a time, logging"
    log "  probe records from: $(probe_final_loc '<arm>' NN)"
    for (( rep=0; rep<REPS; rep++ )); do
      rr=$(printf '%02d' "$rep")
      for a in "${APPROACHES[@]}"; do
        read -r name gen strat size ftarget <<<"$a"; mkdir -p "$OUT/$name"
        s3flags="$(s3flags_for "$name")"
        pf="--probe-final '$(probe_final_loc "$name" "$rr")' --run-secs $RUN_SECS"
        if is_guided "$ftarget"; then
          launch "$BIN collect --guided --fuzz-target $ftarget --target $TARGET $pf \
            --single-rep $rep --seed-base $SEED_BASE --seed-stride $SEED_STRIDE \
            --output-dir '$OUT/$name' $s3flags > '$OUT/$name/collect_rep$rr.log' 2>&1"
        else
          # COLLECT_STREAM_ONLY: no k-path analysis in the loop (it is done after, in the analyze step).
          # An approach named `*-filtered` gets the well-typed reject gate (COLLECT_WELLTYPED_ONLY).
          filterenv=""; [[ "$name" == *-filtered ]] && filterenv="COLLECT_WELLTYPED_ONLY=1"
          launch "COLLECT_STREAM_ONLY=1 $filterenv $BIN collect --generator $gen --strategy $strat --lean-size $size \
            --target $TARGET --buffer-size $MAX_LEN $pf --single-rep $rep \
            --seed-base $SEED_BASE --seed-stride $SEED_STRIDE --output-dir '$OUT/$name' --snapshot-interval 1 \
            $s3flags > '$OUT/$name/collect_rep$rr.log' 2>&1"
        fi
      done
    done
    wait
    log "COLLECT done"
  fi

  # ---------------- the CUT: each rep's corpus at attempt index <= N (the probe's attempts) ----------------
  cut_s3=""; [[ "$STORAGE" == "s3" ]] && cut_s3="--s3-bucket $BUCKET --s3-root ${REUSE_CORPUS_S3ROOT:-$S3ROOT}"
  [[ "$STORAGE" == "s3" && -n "${REUSE_RESULTS_PREFIX:-}" ]] && cut_s3="$cut_s3 --results-root $REUSE_RESULTS_PREFIX"
  python3 "$SCRIPT_DIR/corpus_cut.py" --root "$OUT" --reps "$REPS" $cut_s3 2>&1 | tee "$OUT/corpus_cut.log" \
    || log "  corpus_cut.py: some reps are INVALID (see $OUT/corpus_cut.log)"
  # the cut's n_inputs_used of a rep, or empty if the rep is invalid
  cut_n() { python3 -c "import json,sys;d=json.load(open(sys.argv[1]));print(d['n_inputs_used'] if d.get('ok') else '')" "$OUT/$1/cut/rep_$2.json" 2>/dev/null; }

  if [[ -z "${REUSE_CORPUS_S3ROOT:-}" ]]; then
    # ---------------- analyze: k-paths, unique inputs, from the corpus (cut) ----------------
    # rayon-parallel over the corpus and all cores, so the approaches go one after the other.
    log "ANALYZE: k-path analysis of the corpus (${#APPROACHES[@]} approaches x $REPS reps)"
    for a in "${APPROACHES[@]}"; do
      read -r name _ _ _ _ <<<"$a"
      src=""; [[ "$STORAGE" == "s3" ]] && src="--s3-bucket $BUCKET --s3-prefix $S3ROOT/$name"
      "$BIN" analyze --format proto --use-cut --reps "$REPS" $src --output-dir "$OUT/$name" \
        > "$OUT/$name/analyze.log" 2>&1 || log "  analyze failed for $name (see $OUT/$name/analyze.log)"
    done
    log "ANALYZE done"
  else
    log "REUSE_CORPUS_S3ROOT=$REUSE_CORPUS_S3ROOT: skipping the collect and the analysis"
  fi

  # ---------------------------- feature incidence (feature_hist) ----------------------------
  # Per (arm, rep): the incidence of every AST node kind / operator / extension function / scope kind /
  # annotation / schema feature in the rep's corpus, per window of 1000 inputs (so it maps to time
  # through the collect timeline), plus one validity-tag byte per input (rep_NN.tags.bin: annotation-free,
  # static, passes the strict validator, compiles for symcc). It STREAMS the corpus (bounded memory) and
  # runs next to the replay below; results land in $OUT/<arm>/features/ (uploaded with the others).
  FEAT_PID=""
  FEAT_ROOT="${REUSE_CORPUS_S3ROOT:-$S3ROOT}"
  if [[ "$FEATURES" == "1" ]]; then
    if [[ ! -x "$BIN_FEATURES" ]]; then
      log "FEATURES: $BIN_FEATURES not found (cargo build --release --features specimen-gen,symcc,s3 builds it): skipped"
    else
      FEAT_JOBS_FILE="$OUT/.feature_jobs.txt"; : > "$FEAT_JOBS_FILE"
      FEAT_SYMCC=""; [[ "$TARGET" == symcc-* ]] && FEAT_SYMCC="--symcc"
      for a in "${APPROACHES[@]}"; do
        read -r name _ <<<"$a"; mkdir -p "$OUT/$name/features"
        for (( rep=0; rep<REPS; rep++ )); do
          rr=$(printf '%02d' "$rep")
          nc="$(cut_n "$name" "$rr")"
          [[ -z "$nc" ]] && { log "FEATURES: $name rep$rr is INVALID (no cut): skipped"; continue; }
          if [[ "$STORAGE" == "s3" ]]; then src="--s3-bucket $BUCKET --s3-prefix $FEAT_ROOT/$name/rep_$rr/corpus"
          else src="--local-dir $OUT/$name/collect/rep_$rr/corpus"; fi
          echo "'$BIN_FEATURES' $src --max-inputs $nc --out '$OUT/$name/features/rep_$rr' --threads $FEATURE_THREADS $FEAT_SYMCC > '$OUT/$name/features/rep_$rr.log' 2>&1 || echo 'feature_hist FAILED: $name rep$rr (see $OUT/$name/features/rep_$rr.log)'" >> "$FEAT_JOBS_FILE"
        done
      done
      log "FEATURES: ${#APPROACHES[@]} approaches x $REPS reps, $FEATURE_JOBS at a time (alongside the replay)"
      ( xargs -d '\n' -P "$FEATURE_JOBS" -I{} bash -c {} < "$FEAT_JOBS_FILE" ) > "$OUT/features_run.log" 2>&1 &
      FEAT_PID=$!
    fi
  fi

  # ---------------------------- line coverage (replay) ----------------------------
  # The replay binary: instrument-coverage on ONLY the code under test (RUSTC_WRAPPER), so its
  # counter array is small and nothing else pays the instrumentation. For a symcc target that is the
  # symbolic compiler, and the analyze filter keeps cedar-policy-symcc and drops the validator.
  COV_WRAPPER="$COVERAGE_DIR/experiment_scripts/instrument_cedar_only.sh"
  # A rust-only replay needs no Lean: the validator is instrumented (INSTRUMENT_CRATES default:
  # cedar_policy cedar_policy_core cedar_drt_coverage; the validator is cedar-policy-core's `validator`
  # module at this Cedar version), and a build without lean-gen cannot hang on the Lean runtime.
  if [[ "$REPLAY_TARGET" == "rust-only" ]]; then COV_FEATURES="${COV_FEATURES:-profraw,s3}"
  else COV_FEATURES="${COV_FEATURES:-profraw,s3,specimen-gen}"; fi
  if [[ "$TARGET" == symcc-* ]]; then
    COV_FEATURES="$COV_FEATURES,symcc"
    export INSTRUMENT_CRATES="cedar_policy_symcc cedar_drt_coverage"
    export COVERAGE_IGNORE_REGEX='/\.cargo/registry|/rustc/|/tests/|/test/|_test\.rs|/test\.rs|/kpath|/cedar-policy-generators/|/cedar-drt/|/cedar-lean-ffi/|cedar-policy-core|cedar-policy-validator'
  fi
  # IN-SCOPE lines and the feature masks (scope_masks.py, masks/): the headline counts only the scope's
  # lines, and L0..L3 are the stacked levels. The scope follows the TARGET; COVERAGE_SCOPE_FILE= (empty)
  # turns it off. The scope replaces the legacy elision below, unless COVERAGE_EXCLUDE_LINES is set.
  if [[ -z "${COVERAGE_SCOPE_FILE+x}" ]]; then
    case "$TARGET" in symcc-*) _scope=scope_symcc.tsv;; *) _scope=scope_validator.tsv;; esac
    [[ -f "$SCRIPT_DIR/masks/$_scope" ]] && export COVERAGE_SCOPE_FILE="$SCRIPT_DIR/masks/$_scope"
  fi
  if [[ -n "${COVERAGE_SCOPE_FILE:-}" ]]; then
    export COVERAGE_MASK_DIR="${COVERAGE_MASK_DIR:-$SCRIPT_DIR/masks}"
    [[ -z "${COVERAGE_EXCLUDE_LINES+x}" ]] && export COVERAGE_EXCLUDE_LINES=
    log "  coverage scope: $COVERAGE_SCOPE_FILE, masks: $COVERAGE_MASK_DIR"
  fi
  # Sound error-only line elision: drop these (file,line) from both covered and total. On by default
  # when the bundled file is present; COVERAGE_EXCLUDE_LINES= (empty) turns it off.
  if [[ -z "${COVERAGE_EXCLUDE_LINES+x}" && -f "$COVERAGE_DIR/spec_unreachable_exclude.txt" ]]; then
    export COVERAGE_EXCLUDE_LINES="$COVERAGE_DIR/spec_unreachable_exclude.txt"
  fi
  [[ -n "${COVERAGE_EXCLUDE_LINES:-}" && -f "${COVERAGE_EXCLUDE_LINES}" ]] && \
    log "  error-only elision ON: $COVERAGE_EXCLUDE_LINES ($(grep -vc '^#' "$COVERAGE_EXCLUDE_LINES") lines)"
  if [[ "${SOURCE_COV:-1}" == "1" && ! -x "$BIN_DRT_COV" ]]; then
    log "building the coverage replay binary cedar-drt-coverage (target_cov, features=$COV_FEATURES)"
    ( cd "$COVERAGE_DIR" && RUSTC_WRAPPER="$COV_WRAPPER" \
        cargo build --release --bin cedar-drt-coverage --features "$COV_FEATURES" --target-dir target_cov ) \
      >> "$OUT/coverage_build.log" 2>&1 || die "the instrumented replay build FAILED (see $OUT/coverage_build.log)"
  fi
  COV_STATUS=0
  if [[ "${SOURCE_COV:-1}" == "1" ]]; then
    s3args=""
    if [[ "$STORAGE" == "s3" ]]; then
      s3args="--s3-bucket $BUCKET --s3-root ${REUSE_CORPUS_S3ROOT:-$S3ROOT}"
      [[ -n "${REUSE_RESULTS_PREFIX:-}" ]] && s3args="$s3args --s3-results-root $REUSE_RESULTS_PREFIX"
    fi
    log "COVERAGE: replay of every rep's corpus, in ranges of growing size, with the integrity gate"
    python3 "$SCRIPT_DIR/coverage_analyze.py" --root "$OUT" --manifest "$OUT/manifest.json" \
      --binary "$BIN_DRT_COV" --reps "$REPS" --jobs "${COV_JOBS:-$NCORES}" \
      --first-range-inputs "$REPLAY_FIRST_INPUTS" --range-cap-inputs "$REPLAY_CAP_INPUTS" $s3args \
      2>&1 | tee "$OUT/coverage_analyze.log" | grep -E "INVALID|WARNING|!!!|wrote|union covered|replaying|NO valid"
    COV_STATUS=${PIPESTATUS[0]}
    (( COV_STATUS == 0 )) && log "  coverage -> $OUT/coverage_compare.json" \
      || log "  coverage_analyze.py exited $COV_STATUS (3 = some reps are INVALID: see $OUT/invalid_reps.json)"
  fi
  if [[ -n "$FEAT_PID" ]]; then
    log "FEATURES: waiting for feature_hist to finish"
    wait "$FEAT_PID"
    grep -h "FAILED" "$OUT/features_run.log" | head -20
    log "FEATURES done -> $OUT/<arm>/features/rep_NN.{json,tags.bin}"
  fi
  # one manifest per rep: the corpus batch keys in order, counts, timeline, feature and coverage outputs
  MANIFEST_S3=""; [[ "$STORAGE" == "s3" ]] && MANIFEST_S3="--s3-bucket $BUCKET --s3-root ${REUSE_CORPUS_S3ROOT:-$S3ROOT}"
  # make_manifest.py is also the last integrity gate: for every valid rep, inputs analyzed == replayed
  # == the cut's n_inputs_used, and the corpus has the batches the collect wrote (exit 3 otherwise).
  python3 "$SCRIPT_DIR/make_manifest.py" --root "$OUT" --reps "$REPS" $MANIFEST_S3 ${RESULTS_PREFIX:+--results-prefix "$RESULTS_PREFIX"}
  MAN_STATUS=$?
  (( MAN_STATUS == 0 )) || { log "make_manifest.py: INTEGRITY check failed (exit $MAN_STATUS)"; COV_STATUS=${COV_STATUS:-0}; (( COV_STATUS == 0 )) && COV_STATUS=$MAN_STATUS; }
  # FALSIFICATION of the candidate masks with the feature-free inputs (needs the tags of feature_hist),
  # then the levels L0..L3 with the kept masks. FALSIFY=0 keeps the levels of the unfalsified masks.
  if [[ -n "${COVERAGE_SCOPE_FILE:-}" && "${SOURCE_COV:-1}" == "1" && "${FALSIFY:-1}" == "1" ]]; then
    FALS_S3=""; [[ "$STORAGE" == "s3" ]] && FALS_S3="--s3-bucket $BUCKET --s3-root ${REUSE_CORPUS_S3ROOT:-$S3ROOT}"
    log "FALSIFY: candidate masks against the feature-free inputs -> $OUT/masks"
    python3 "$SCRIPT_DIR/falsify_masks.py" --root "$OUT" --mask-dir "$COVERAGE_MASK_DIR" --scope "$COVERAGE_SCOPE_FILE" \
      --out-dir "$OUT/masks" --reps "$REPS" --jobs "${COV_JOBS:-$NCORES}" $FALS_S3 > "$OUT/falsify_masks.log" 2>&1 \
      && python3 "$SCRIPT_DIR/apply_levels.py" --root "$OUT" --scope "$COVERAGE_SCOPE_FILE" --mask-dir "$OUT/masks" --reps "$REPS" \
      || log "  falsify_masks.py / apply_levels.py FAILED (see $OUT/falsify_masks.log): the levels use the unfalsified masks"
    grep -E "^(annotation|template|error):" "$OUT/falsify_masks.log"
  fi
fi

# ================================ PLOTS ======================================
# The CI table and the plots of every metric whose phase ran (or all of them, for PHASES=plot).
if want plot || want collect; then
  log "PLOTS: bootstrap CI table (metric groups: $GROUPS_LIST)"
  NAMES=(); for a in "${APPROACHES[@]:-}"; do [[ -n "$a" ]] && { read -r name _ <<<"$a"; NAMES+=("$name"); }; done
  if (( ${#NAMES[@]} == 0 )); then
    mapfile -t NAMES < <(python3 -c "import json,sys;print('\n'.join(a['name'] for a in json.load(open('$OUT/manifest.json'))['approaches']))")
  fi
  python3 "$SCRIPT_DIR/run_health.py" --root "$OUT" --reps "$REPS" || echo "run_health.py failed"
  python3 "$SCRIPT_DIR/bootstrap_ci.py" --root "$OUT" --reps "$REPS" --resamples "$BOOTSTRAP" \
    --groups "$GROUPS_LIST" --names "${NAMES[@]}" || echo "bootstrap_ci.py FAILED (see the message above)"
  python3 "$SCRIPT_DIR/plot_ci.py" --root "$OUT" || echo "plot_ci.py failed"
  OT_METRICS=""
  [[ ",$GROUPS_LIST," == *,probe,* ]] && OT_METRICS="throughput throughput_rate"
  [[ ",$GROUPS_LIST," == *,analyze,* ]] && OT_METRICS="$OT_METRICS cumulative_3paths cumulative_2paths unique_inputs"
  [[ ",$GROUPS_LIST," == *,coverage,* && "${SOURCE_COV:-1}" == "1" ]] && OT_METRICS="$OT_METRICS source_lines_covered"
  for m in $OT_METRICS; do
    python3 "$SCRIPT_DIR/plot_over_time.py" --root "$OUT" --metric "$m" --reps "$REPS" || echo "over-time plot ($m) FAILED"
  done
  if [[ ",$GROUPS_LIST," == *,coverage,* && "${FEATURES:-1}" == "1" && -d "$OUT/${NAMES[0]}/features" ]]; then
    python3 "$SCRIPT_DIR/plot_features.py" --root "$OUT" --reps "$REPS" || echo "plot_features.py failed"
  fi
  if [[ ",$GROUPS_LIST," == *,coverage,* && "${SOURCE_COV:-1}" == "1" ]]; then
    if [[ -n "${COVERAGE_SCOPE_FILE:-}" || -f "$OUT/masks_applied.json" ]]; then
      python3 "$SCRIPT_DIR/plot_levels.py" --root "$OUT" --reps "$REPS" || echo "coverage levels plot FAILED"
    else
      python3 "$SCRIPT_DIR/plot_over_time_excl.py" --root "$OUT" --reps "$REPS" || echo "excluded-lines overlay FAILED"
    fi
    python3 "$SCRIPT_DIR/plot_coverage_compare.py" --root "$OUT" || echo "coverage_compare plot failed"
    for which in specimen_union handwritten_union; do
      python3 "$SCRIPT_DIR/plot_coverage_treemap.py" --root "$OUT" --which "$which" || echo "coverage_treemap ($which) failed"
    done
    python3 "$SCRIPT_DIR/plot_coverage_treemap.py" --root "$OUT" --mode diff || echo "coverage_treemap (diff) failed"
  fi
fi

log "DONE. Results in $OUT"
exit "${COV_STATUS:-0}"
