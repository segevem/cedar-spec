use std::path::PathBuf;
use std::time::Duration;

use clap::{Parser, Subcommand, ValueEnum};

use cedar_drt_coverage::experiment::config::{GeneratorParams, ThroughputResult};
use cedar_drt_coverage::experiment::attempts;
use cedar_drt_coverage::experiment::collect::{run_collection_session, AttemptPlan};
use cedar_drt_coverage::experiment::orchestrator::{core_for_rep, mean_stddev, num_cores};
use cedar_drt_coverage::experiment::output::{write_throughput_result, write_throughput_summary, write_timeline};
use cedar_drt_coverage::experiment::throughput::run_throughput_rep;
use cedar_drt_coverage::generators::{ABACGenerator, RetryABACGenerator};
use cedar_drt_coverage::target::{self, Target};
use cedar_drt_coverage::ValidationGenerator;

#[derive(Clone, Debug, ValueEnum)]
enum GeneratorArg {
    TypeDirected,
    Undirected,
    RetryTypeDirected,
    RetryUndirected,
    /// The derived generators (`--strategy derived`).
    #[cfg(feature = "specimen-gen")]
    LeanSchemaTypeof,
    /// The handwritten generator of the SymCC fuzz targets, seeded (the unguided twin of the guided arm).
    #[cfg(feature = "symcc")]
    SymccArbitrary,
}

impl GeneratorArg {
    fn as_str(&self) -> &'static str {
        match self {
            Self::TypeDirected => "type-directed",
            Self::Undirected => "undirected",
            Self::RetryTypeDirected => "retry-type-directed",
            Self::RetryUndirected => "retry-undirected",
            #[cfg(feature = "specimen-gen")]
            Self::LeanSchemaTypeof => "lean-schema-typeof",
            #[cfg(feature = "symcc")]
            Self::SymccArbitrary => "symcc-arbitrary",
        }
    }
}

#[derive(Clone, Debug, ValueEnum)]
enum TargetArg {
    RustOnly,
    #[cfg(feature = "lean-gen")]
    ValidationDrt,
    #[cfg(feature = "lean-gen")]
    LevelValidationDrt,
    #[cfg(feature = "symcc")]
    SymccTermAlwaysAllows,
    #[cfg(feature = "symcc")]
    SymccTermAlwaysDenies,
    #[cfg(feature = "symcc")]
    SymccTermNeverErrors,
}

impl TargetArg {
    fn as_str(&self) -> &'static str {
        match self {
            Self::RustOnly => "rust-only",
            #[cfg(feature = "lean-gen")]
            Self::ValidationDrt => "validation-drt",
            #[cfg(feature = "lean-gen")]
            Self::LevelValidationDrt => "level-validation-drt",
            #[cfg(feature = "symcc")]
            Self::SymccTermAlwaysAllows => "symcc-term-always-allows",
            #[cfg(feature = "symcc")]
            Self::SymccTermAlwaysDenies => "symcc-term-always-denies",
            #[cfg(feature = "symcc")]
            Self::SymccTermNeverErrors => "symcc-term-never-errors",
        }
    }
}

#[derive(Parser)]
#[command(name = "cedar-experiment", about = "Orchestrate phased Cedar DRT experiments")]
struct Cli {
    #[command(subcommand)]
    command: Commands,
}

#[derive(Subcommand)]
enum Commands {
    /// Phase 1: Measure throughput with minimal instrumentation
    Throughput(ThroughputArgs),
    /// Phase 2: Collect N valid inputs, saving all to corpus
    Collect(CollectArgs),
    /// Phase 3: Analyze collected corpus (metrics from per_input.jsonl)
    Analyze(AnalyzeArgs),
    /// Run all phases sequentially
    RunAll(RunAllArgs),
}

#[derive(Parser)]
struct ThroughputArgs {
    // Defaulted so guided runs (which use --fuzz-target and ignore the generator) need
    // not pass it; non-guided callers always pass --generator explicitly.
    #[arg(long, value_enum, default_value = "type-directed")]
    generator: GeneratorArg,

    #[arg(long, value_enum, default_value = "rust-only")]
    target: TargetArg,

    /// Use coverage-guided fuzzing (cargo fuzz) instead of unguided generation
    #[arg(long)]
    guided: bool,

    /// Fuzz target name for guided mode (e.g. validation-drt-type-directed)
    #[arg(long, default_value = "validation-drt-type-directed")]
    fuzz_target: String,

    /// Duration in seconds for each repetition
    #[arg(long)]
    duration: u64,

    /// Number of repetitions
    #[arg(long, default_value = "5")]
    reps: u32,

    /// Base seed (each rep adds its rep_id)
    #[arg(long, default_value = "0")]
    seed_base: u64,

    /// Per-rep seed stride: rep i starts at seed_base + i*seed_stride. Must exceed
    /// the per-rep input count N so reps draw disjoint, independent samples
    /// (the old hardcoded 1e6 was < N, so reps overlapped -> invalid CIs).
    #[arg(long, default_value = "1000000000")]
    seed_stride: u64,

    /// Output directory for results
    #[arg(long)]
    output_dir: String,

    /// Pin each repetition to a CPU core
    #[arg(long)]
    cpu_pin: bool,

    /// PRNG buffer size for ABAC generators
    #[arg(long, default_value = "65536")]
    buffer_size: usize,

    /// Specimen size budget for Lean generators
    #[arg(long, default_value = "20")]
    lean_size: u32,

    /// Specimen strategy variant (budget-aware, graded-uniform, default, flat)
    #[arg(long, default_value = "budget-aware")]
    strategy: String,

    /// Snapshot interval in seconds (for time-series recording)
    #[arg(long, default_value = "1")]
    snapshot_interval: u64,

    /// Single-rep mode (used internally by orchestrator)
    #[arg(long, hide = true)]
    single_rep: Option<u32>,
}

#[derive(Parser)]
struct CollectArgs {
    // Defaulted so guided runs (which use --fuzz-target and ignore the generator) need
    // not pass it; non-guided callers always pass --generator explicitly.
    #[arg(long, value_enum, default_value = "type-directed")]
    generator: GeneratorArg,

    #[arg(long, value_enum, default_value = "rust-only")]
    target: TargetArg,

    /// Use coverage-guided fuzzing (cargo fuzz) instead of unguided generation
    #[arg(long)]
    guided: bool,

    /// Fuzz target name for guided mode
    #[arg(long, default_value = "validation-drt-type-directed")]
    fuzz_target: String,

    /// Also stop an unguided collect after this many valid inputs (default: no such limit; the
    /// stop is the probe's attempt count). Not used by a guided collect.
    #[arg(long, default_value_t = u64::MAX)]
    valid_count: u64,

    /// Where the PROBE of this arm and rep publishes its completion record
    /// (`probe_final_rep_NN.json`): a local path or `s3://bucket/key`. The collect has NO time
    /// limit: it polls this until it arrives, then stops at the probe's attempt count N.
    #[arg(long)]
    probe_final: Option<String>,

    /// The probe's run length (only for the default failure guard, 4 x this; COLLECT_GUARD_SECS
    /// overrides it). It is not a stopping rule.
    #[arg(long, default_value_t = 3600)]
    run_secs: u64,

    /// Number of repetitions
    #[arg(long, default_value = "5")]
    reps: u32,

    /// Base seed
    #[arg(long, default_value = "0")]
    seed_base: u64,

    /// Per-rep seed stride: rep i starts at seed_base + i*seed_stride. Must exceed
    /// the per-rep input count N so reps draw disjoint, independent samples
    /// (the old hardcoded 1e6 was < N, so reps overlapped -> invalid CIs).
    #[arg(long, default_value = "1000000000")]
    seed_stride: u64,

    /// Output directory
    #[arg(long)]
    output_dir: String,

    /// Pin each repetition to a CPU core
    #[arg(long)]
    cpu_pin: bool,

    /// PRNG buffer size for ABAC generators
    #[arg(long, default_value = "65536")]
    buffer_size: usize,

    /// Specimen size budget
    #[arg(long, default_value = "20")]
    lean_size: u32,

    /// Specimen strategy variant (budget-aware, graded-uniform, default, flat)
    #[arg(long, default_value = "budget-aware")]
    strategy: String,

    /// Snapshot interval in seconds
    #[arg(long, default_value = "10")]
    snapshot_interval: u64,

    /// Single-rep mode (used internally)
    #[arg(long, hide = true)]
    single_rep: Option<u32>,

    /// Upload results to S3 bucket
    #[cfg(feature = "s3")]
    #[arg(long)]
    s3_bucket: Option<String>,

    /// S3 key prefix
    #[cfg(feature = "s3")]
    #[arg(long)]
    s3_prefix: Option<String>,
}

#[derive(Parser)]
struct AnalyzeArgs {
    /// Output directory for writing results (always required)
    #[arg(long)]
    output_dir: String,

    /// Corpus format: "fuzz" (raw libfuzzer buffers), "proto" (protobuf PolicySet), or "jsonl"
    #[arg(long, default_value = "fuzz")]
    format: String,

    /// Number of repetitions to analyze (reads collect/rep_00..rep_N)
    #[arg(long, default_value = "5")]
    reps: u32,

    /// Read corpus from S3 instead of local disk (bucket name)
    #[cfg(feature = "s3")]
    #[arg(long)]
    s3_bucket: Option<String>,

    /// S3 key prefix for reading corpus (e.g. "experiment/td-10min/collect/rep_00/corpus")
    #[cfg(feature = "s3")]
    #[arg(long)]
    s3_prefix: Option<String>,

    /// Cut each rep's corpus at the probe's attempt count: read `<output_dir>/cut/rep_NN.json`
    /// (corpus_cut.py) and analyze only its first `n_inputs_used` inputs. A rep whose cut is
    /// missing or not ok is skipped (it is INVALID).
    #[arg(long)]
    use_cut: bool,

    /// Upload analysis results to S3
    #[cfg(feature = "s3")]
    #[arg(long)]
    s3_upload_bucket: Option<String>,

    /// S3 prefix for uploading results
    #[cfg(feature = "s3")]
    #[arg(long)]
    s3_upload_prefix: Option<String>,
}

#[derive(Parser)]
struct RunAllArgs {
    // Defaulted so guided runs (which use --fuzz-target and ignore the generator) need
    // not pass it; non-guided callers always pass --generator explicitly.
    #[arg(long, value_enum, default_value = "type-directed")]
    generator: GeneratorArg,

    #[arg(long, value_enum, default_value = "rust-only")]
    target: TargetArg,

    /// Duration in seconds for throughput phase
    #[arg(long)]
    duration: u64,

    /// Number of repetitions for each phase
    #[arg(long, default_value = "5")]
    reps: u32,

    /// Base seed
    #[arg(long, default_value = "0")]
    seed_base: u64,

    /// Per-rep seed stride: rep i starts at seed_base + i*seed_stride. Must exceed
    /// the per-rep input count N so reps draw disjoint, independent samples
    /// (the old hardcoded 1e6 was < N, so reps overlapped -> invalid CIs).
    #[arg(long, default_value = "1000000000")]
    seed_stride: u64,

    /// Output directory
    #[arg(long)]
    output_dir: String,

    /// Pin repetitions to CPU cores
    #[arg(long)]
    cpu_pin: bool,

    /// PRNG buffer size
    #[arg(long, default_value = "65536")]
    buffer_size: usize,

    /// Specimen size budget
    #[arg(long, default_value = "20")]
    lean_size: u32,

    /// Specimen strategy variant (budget-aware, graded-uniform, default, flat)
    #[arg(long, default_value = "budget-aware")]
    strategy: String,
}

fn make_generator(kind: &GeneratorArg, params: &GeneratorParams) -> Box<dyn ValidationGenerator> {
    match kind {
        GeneratorArg::TypeDirected => {
            let mut gen = ABACGenerator::type_directed();
            gen.buffer_size = params.buffer_size;
            Box::new(gen)
        }
        GeneratorArg::Undirected => {
            let mut gen = ABACGenerator::undirected();
            gen.buffer_size = params.buffer_size;
            Box::new(gen)
        }
        GeneratorArg::RetryTypeDirected => {
            let mut gen = RetryABACGenerator::type_directed();
            gen.inner.buffer_size = params.buffer_size;
            Box::new(gen)
        }
        GeneratorArg::RetryUndirected => {
            let mut gen = RetryABACGenerator::undirected();
            gen.inner.buffer_size = params.buffer_size;
            Box::new(gen)
        }
        #[cfg(feature = "symcc")]
        GeneratorArg::SymccArbitrary => Box::new(cedar_drt_coverage::symcc_gen::SymccArbitraryGenerator {
            buffer_size: params.buffer_size,
        }),
        #[cfg(feature = "specimen-gen")]
        GeneratorArg::LeanSchemaTypeof => {
            // `--lean-size` is the generators' size. The request-environment budget and the
            // policies per schema are CEDAR_DERIVED_BUDGET and CEDAR_DERIVED_COUNT (see
            // `DerivedGenerator::new`).
            let strategy = params.scoring.as_deref().unwrap_or(cedar_drt_coverage::lean_gen::DERIVED_STRATEGY);
            assert_eq!(
                strategy,
                cedar_drt_coverage::lean_gen::DERIVED_STRATEGY,
                "this tree has one Lean generator, the derived one: use --strategy derived",
            );
            Box::new(cedar_drt_coverage::lean_gen::DerivedGenerator::new(
                params.lean_size,
                params.start_seed,
            ))
        }
    }
}

fn make_target(kind: &TargetArg) -> Box<dyn Target> {
    match kind {
        TargetArg::RustOnly => Box::new(target::RustValidation),
        #[cfg(feature = "lean-gen")]
        TargetArg::ValidationDrt => Box::new(target::ValidationDrt::new()),
        #[cfg(feature = "lean-gen")]
        TargetArg::LevelValidationDrt => Box::new(target::LevelValidationDrt::new(3)),
        #[cfg(feature = "symcc")]
        TargetArg::SymccTermAlwaysAllows => {
            Box::new(target::SymccTermDrt::new(target::SymccCheck::AlwaysAllows))
        }
        #[cfg(feature = "symcc")]
        TargetArg::SymccTermAlwaysDenies => {
            Box::new(target::SymccTermDrt::new(target::SymccCheck::AlwaysDenies))
        }
        #[cfg(feature = "symcc")]
        TargetArg::SymccTermNeverErrors => {
            Box::new(target::SymccTermDrt::new(target::SymccCheck::NeverErrors))
        }
    }
}

fn main() {
    let cli = Cli::parse();

    match cli.command {
        Commands::Throughput(args) => cmd_throughput(args),
        Commands::Collect(args) => cmd_collect(args),
        Commands::Analyze(args) => cmd_analyze(args),
        Commands::RunAll(args) => cmd_run_all(args),
    }
}

fn cmd_throughput(args: ThroughputArgs) {
    let mut params = GeneratorParams {
        buffer_size: args.buffer_size,
        lean_size: args.lean_size,
        scoring: Some(args.strategy.clone()),
        ..Default::default()
    };

    // Single-rep mode: run one rep and write result
    if let Some(rep_id) = args.single_rep {
        let seed = args.seed_base.wrapping_add(rep_id as u64 * args.seed_stride);
        // Distinct start seed per rep -> disjoint, independent Lean corpora.
        params.start_seed = seed;
        let duration = Duration::from_secs(args.duration);
        let output_dir = std::path::absolute(&args.output_dir).expect("the output dir");

        // A probe that crashed or was cut short never publishes its completion record: a stale
        // one of an earlier run must not stand for it either.
        let _ = std::fs::remove_file(attempts::probe_final_path(&output_dir, rep_id));
        let (result, completed) = if args.guided {
            use cedar_drt_coverage::experiment::guided;
            // libFuzzer's own seed: never 0 (which means random), and distinct per rep.
            let fuzz_seed = guided::fuzz_seed(args.seed_base, rep_id);
            eprintln!("Rep {}: running guided:{} for {}s (libFuzzer seed={})",
                rep_id, args.fuzz_target, args.duration, fuzz_seed);
            guided::run_guided_throughput(
                &args.fuzz_target, duration, rep_id, fuzz_seed, &output_dir, &params,
            )
        } else {
            let generator = make_generator(&args.generator, &params);
            let target = make_target(&args.target);
            eprintln!("Rep {}: running {} -> {} for {}s (seed={})",
                rep_id, generator.name(), target.name(), args.duration, seed);
            let snap_interval = Duration::from_secs(args.snapshot_interval);
            // In one process: it completed if it returned, having run its whole duration.
            let r = run_throughput_rep(&*generator, &*target, rep_id, seed, duration, snap_interval, &params);
            let full = r.elapsed_secs + 1.0 >= duration.as_secs_f64();
            (r, full)
        };

        eprintln!("Rep {}: {} valid from {} attempts ({:.1} valid/sec)",
            rep_id, result.valid_count, result.attempt_count, result.throughput_valid_per_sec);

        // The timeline first, then the completion record (whoever sees the record finds the timeline).
        write_throughput_result(&output_dir, &result);
        if completed {
            attempts::write_probe_final(&output_dir, &attempts::ProbeFinal {
                arm: attempts::arm_of(&output_dir),
                rep: rep_id,
                attempts: result.attempt_count,
                valid: result.valid_count,
                violations: result.counters.get("violations").copied().unwrap_or(0),
                elapsed_secs: result.elapsed_secs,
                restarts: result.counters.get("restarts").copied().unwrap_or(0),
                run_secs: args.duration,
                generator: result.generator.clone(),
                target: result.target.clone(),
            });
        } else {
            eprintln!("Rep {rep_id}: the probe did NOT complete its run: no completion record (the collect of this rep will not stop by itself)");
            std::process::exit(4);
        }
        return;
    }

    // Orchestrator mode: spawn R child processes
    let output_dir = PathBuf::from(&args.output_dir);
    std::fs::create_dir_all(output_dir.join("throughput")).ok();

    let exe = std::env::current_exe().expect("failed to get current exe path");
    let cores = num_cores();
    let mut children = Vec::new();

    eprintln!("Launching {} throughput reps ({} cores available, cpu_pin={})",
        args.reps, cores, args.cpu_pin);

    for rep in 0..args.reps {
        let cmd_args: Vec<String> = vec![
            "throughput".to_string(),
            "--generator".to_string(), args.generator.as_str().to_string(),
            "--target".to_string(), args.target.as_str().to_string(),
            "--duration".to_string(), args.duration.to_string(),
            "--seed-base".to_string(), args.seed_base.to_string(),
            "--seed-stride".to_string(), args.seed_stride.to_string(),
            "--output-dir".to_string(), args.output_dir.clone(),
            "--buffer-size".to_string(), args.buffer_size.to_string(),
            "--lean-size".to_string(), args.lean_size.to_string(),
            "--strategy".to_string(), args.strategy.clone(),
            "--snapshot-interval".to_string(), args.snapshot_interval.to_string(),
            "--single-rep".to_string(), rep.to_string(),
        ];

        let core = if args.cpu_pin { Some(core_for_rep(rep, cores)) } else { None };

        let child = if let Some(c) = core {
            std::process::Command::new("taskset")
                .arg("-c")
                .arg(c.to_string())
                .arg(&exe)
                .args(&cmd_args)
                .spawn()
        } else {
            std::process::Command::new(&exe)
                .args(&cmd_args)
                .spawn()
        };

        match child {
            Ok(c) => children.push((rep, c)),
            Err(e) => eprintln!("Failed to spawn rep {}: {}", rep, e),
        }
    }

    // Wait for all children
    for (rep, mut child) in children {
        match child.wait() {
            Ok(status) if status.success() => {}
            Ok(status) => eprintln!("Rep {} exited with {}", rep, status),
            Err(e) => eprintln!("Rep {} wait error: {}", rep, e),
        }
    }

    // Collect results and write summary
    let results = cedar_drt_coverage::experiment::orchestrator::collect_throughput_results(
        &output_dir, args.reps,
    );

    if results.is_empty() {
        eprintln!("No results collected!");
        return;
    }

    write_throughput_summary(&output_dir, &results);

    let throughputs: Vec<f64> = results.iter().map(|r| r.throughput_valid_per_sec).collect();
    let (mean_tp, stddev_tp) = mean_stddev(&throughputs);
    let valid_counts: Vec<f64> = results.iter().map(|r| r.valid_count as f64).collect();
    let (mean_n, _) = mean_stddev(&valid_counts);

    eprintln!("\nThroughput summary ({} reps):", results.len());
    eprintln!("  Mean throughput: {:.1} +/- {:.1} valid/sec", mean_tp, stddev_tp);
    eprintln!("  Mean valid count (N): {:.0}", mean_n);
    eprintln!("  Results written to: {}", output_dir.join("throughput").display());
}

fn cmd_collect(args: CollectArgs) {
    let mut params = GeneratorParams {
        buffer_size: args.buffer_size,
        lean_size: args.lean_size,
        scoring: Some(args.strategy.clone()),
        ..Default::default()
    };

    // Single-rep mode
    if let Some(rep_id) = args.single_rep {
        let seed = args.seed_base.wrapping_add(rep_id as u64 * args.seed_stride);
        // Distinct start seed per rep -> disjoint, independent Lean corpora.
        params.start_seed = seed;
        let output_dir = std::path::absolute(&args.output_dir).expect("the output dir");
        let rep_dir = output_dir.join(format!("collect/rep_{:02}", rep_id));
        let arm = attempts::arm_of(&output_dir);
        let probe_final = args.probe_final.clone().expect(
            "a collect needs --probe-final (where the probe of this arm and rep publishes its completion record)");
        let guard = attempts::guard_secs(args.run_secs);
        #[cfg(feature = "s3")]
        let s3 = args.s3_bucket.clone().map(|b| (b, args.s3_prefix.clone().unwrap_or_default()));
        #[cfg(not(feature = "s3"))]
        let s3: Option<(String, String)> = None;

        if args.guided {
            use cedar_drt_coverage::experiment::guided;
            let fuzz_seed = guided::fuzz_seed(args.seed_base, rep_id);
            let _ = std::fs::remove_file(attempts::collect_done_path(&output_dir, rep_id));
            let _ = std::fs::remove_file(attempts::collect_invalid_path(&output_dir, rep_id));
            eprintln!(
                "Rep {rep_id}: guided collection until the probe's attempt count (libFuzzer seed={fuzz_seed}, guard {guard}s)"
            );
            let (sink, _) = attempts::CorpusSink::open(
                attempts::sink_backend(&output_dir, rep_id, s3.clone()), attempts::index_path(&output_dir, rep_id), false);
            let watcher = attempts::SignalWatcher::spawn(
                attempts::SignalLoc::parse(&probe_final), rep_id, output_dir.join("throughput"), arm.clone());
            let collected = guided::run_guided_collection_with_drain(
                &args.fuzz_target, rep_id, fuzz_seed, &output_dir, sink, &watcher, guard,
            );
            eprintln!(
                "Rep {}: done. {} valid inputs collected ({} attempts, N = {:?}, {:.1}s, completed: {})",
                rep_id, collected.drained, collected.stats.total_count, collected.n_target,
                collected.stats.wall_ms as f64 / 1000.0, collected.completed
            );
            // The saved disagreements go to S3 next to the unguided arms' (`<prefix>/rep_NN/violations`).
            #[cfg(feature = "s3")]
            if let Some(bucket) = args.s3_bucket.as_ref() {
                if let Ok(rd) = std::fs::read_dir(&collected.violations_dir) {
                    let prefix = args.s3_prefix.clone().unwrap_or_default();
                    let u = cedar_drt_coverage::experiment::s3::StreamingUploader::new(
                        bucket.clone(), format!("{}/rep_{:02}/violations", prefix, rep_id));
                    for e in rd.filter_map(|e| e.ok()) {
                        if let Ok(bytes) = std::fs::read(e.path()) {
                            u.put(e.file_name().to_string_lossy().into_owned(), bytes);
                        }
                    }
                    let n = u.finish();
                    if n > 0 { eprintln!("  Rep {}: uploaded {} violation objects to S3", rep_id, n); }
                }
            }
            // The rep's own timeline (a diagnostic: the time axis of the results is the probe's).
            let el = (collected.stats.wall_ms as f64 / 1000.0).max(1e-9);
            write_timeline(&output_dir, &ThroughputResult {
                rep_id,
                generator: format!("guided:{}", args.fuzz_target),
                target: args.fuzz_target.clone(),
                duration_secs: el,
                seed: fuzz_seed,
                valid_count: collected.stats.valid_count,
                attempt_count: collected.stats.total_count,
                throughput_valid_per_sec: collected.stats.valid_count as f64 / el,
                throughput_attempts_per_sec: collected.stats.total_count as f64 / el,
                elapsed_secs: el,
                params: params.clone(),
                snapshots: guided::snapshots_of(&collected.stats),
                counters: guided::counters_of(&collected.stats),
            }, "collect_rep");
            let sig = watcher.signal();
            let doc = serde_json::json!({
                "arm": arm, "rep": rep_id, "guided": true,
                "n_target": collected.n_target,
                "attempts_at_stop": collected.stats.total_count,
                "overshoot": collected.n_target.map(|n| collected.stats.total_count as i64 - n as i64),
                "valid": collected.drained, "inputs_logged": collected.drained, "batches": collected.batches,
                "last_logged_attempt": collected.last_logged_attempt,
                "violations": collected.stats.violations, "restarts": collected.stats.restarts,
                "wall_secs": el, "guard_secs": guard, "stopped_by": "attempts", "preset_duration": null,
                "signal_source": sig.as_ref().map(|s| s.source.clone()),
                "signal_arrived_secs": sig.as_ref().map(|s| s.arrived_secs),
            });
            if collected.completed {
                attempts::write_collect_done(&output_dir, rep_id, doc);
            } else {
                attempts::write_collect_invalid(&output_dir, rep_id,
                    collected.failure.as_deref().unwrap_or("the collect did not complete"), doc);
            }
            return;
        }

        // UNGUIDED: this process is the SUPERVISOR; the collect runs in a child process (itself,
        // with COLLECT_CHILD=1), which is restarted after a crash and resumes from the last durable
        // batch for the attempts that remain, until the completion marker exists.
        if std::env::var_os("COLLECT_CHILD").is_none() {
            supervise_unguided_collect(&output_dir, rep_id, guard);
            return;
        }
        let restart: u64 = std::env::var("COLLECT_RESTART").ok().and_then(|s| s.parse().ok()).unwrap_or(0);
        let t0_ms: u64 = std::env::var("COLLECT_T0_UNIX_MS").ok().and_then(|s| s.parse().ok()).unwrap_or(0);
        let since_t0 = if t0_ms > 0 { (unix_ms().saturating_sub(t0_ms)) as f64 / 1000.0 } else { 0.0 };

        let (mut sink, resume) = attempts::CorpusSink::open(
            attempts::sink_backend(&output_dir, rep_id, s3.clone()), attempts::index_path(&output_dir, rep_id), restart > 0);
        let watcher = attempts::SignalWatcher::spawn(
            attempts::SignalLoc::parse(&probe_final), rep_id, output_dir.join("throughput"), arm.clone());
        let plan = AttemptPlan {
            start_attempts: resume.as_ref().map(|l| l.state.attempts).unwrap_or(0),
            start_valid: resume.as_ref().map(|l| l.inputs_total).unwrap_or(0),
            start_violations: resume.as_ref().map(|l| l.state.violations).unwrap_or(0),
            stop_at: watcher.n_atomic(),
        };
        // A restart draws from another part of the seed space (1 << 40 per restart, far from every
        // rep's own range), so that an input that crashed the process is not made again.
        let run_seed = seed.wrapping_add(restart << 40);
        params.start_seed = run_seed;
        let generator = make_generator(&args.generator, &params);
        let target = make_target(&args.target);
        eprintln!(
            "Rep {rep_id}: collecting until the probe's attempt count (seed={run_seed}, restart {restart}, resuming at attempt {} with {} inputs)",
            plan.start_attempts, plan.start_valid
        );

        let snapshot_interval = Some(Duration::from_secs(args.snapshot_interval));

        // Stop the rep at the first DRT mismatch, or keep going (default) to
        // collect coverage data + find more bugs. `ON_VIOLATION=stop` to halt.
        let stop_on_violation = std::env::var("ON_VIOLATION")
            .map(|v| v.eq_ignore_ascii_case("stop"))
            .unwrap_or(false);

        // Violations are streamed to S3 immediately (one object each) so an
        // interrupted / self-terminating instance never loses a bug repro.
        #[cfg(feature = "s3")]
        let viol_uploader = args.s3_bucket.as_ref().map(|bucket| {
            let prefix = args.s3_prefix.clone().unwrap_or_default();
            cedar_drt_coverage::experiment::s3::StreamingUploader::new(
                bucket.clone(),
                format!("{}/rep_{:02}/violations", prefix, rep_id),
            )
        });

        let violations_dir = rep_dir.join("violations");
        // Every violation is COUNTED (`result.violation_count`); the saved ones are the first
        // `VIOLATION_MAX` (default 200) DISTINCT inputs, so that a deterministic disagreement that
        // recurs every few seconds does not fill the disk and S3 with copies.
        let violation_max: u64 = std::env::var("VIOLATION_MAX").ok().and_then(|v| v.parse().ok()).unwrap_or(200);
        let mut violations_saved = std::fs::read_dir(&violations_dir)
            .map(|rd| rd.filter_map(|e| e.ok()).filter(|e| e.file_name().to_string_lossy().ends_with(".json")).count() as u64)
            .unwrap_or(0);
        let mut violations_seen: std::collections::HashSet<u64> = std::collections::HashSet::new();
        let scratch_root = std::env::temp_dir().join(format!("cedar-collect-{}-{}-{:02}", std::process::id(), arm, rep_id));
        let corpus_scratch = scratch_root.join("corpus");

        let result = run_collection_session(
            &*generator, &*target, run_seed, args.valid_count,
            snapshot_interval, &corpus_scratch, false, stop_on_violation, &plan,
            |attempts, valid| {
                if attempts % 10000 == 0 {
                    eprintln!("  Rep {}: {} valid / {} attempts", rep_id, valid, attempts);
                }
            },
            |_filename, bytes, attempt, violations| {
                sink.push(bytes.to_vec(), attempt, || attempts::RunState {
                    attempts: attempt, violations, ..Default::default()
                });
            },
            |index, message, input| {
                // Capture a reproducible repro: proto (round-trippable) + Cedar
                // text + generation provenance (the real seed, not the loop counter).
                use cedar_policy::proto::traits::Protobuf;
                let prov = input.provenance.as_ref();
                let repro = serde_json::json!({
                    "index": index,
                    "message": message,
                    "target": args.target.as_str(),
                    "base_seed": prov.map(|p| p.base_seed),
                    "prov_index": prov.map(|p| p.index),
                    "size": prov.map(|p| p.size),
                    "schema_size": prov.map(|p| p.schema_size),
                    "strategy": prov.map(|p| p.strategy.clone()),
                    "policies_cedar": input.policies.to_string(),
                });
                let json = serde_json::to_vec_pretty(&repro).unwrap_or_default();
                let sbytes = input.schema.encode().expect("schema encodes");
                let pbytes = input.policies.encode().expect("policies encode");
                let key = {
                    use std::hash::{Hash, Hasher};
                    let mut h = std::collections::hash_map::DefaultHasher::new();
                    sbytes.hash(&mut h);
                    pbytes.hash(&mut h);
                    h.finish()
                };
                if violations_saved >= violation_max || !violations_seen.insert(key) {
                    return;
                }
                violations_saved += 1;
                // The same framing as a corpus entry, so that `cedar-drt-coverage --replay-proto`
                // can run it.
                let mut replay = Vec::with_capacity(4 + sbytes.len() + pbytes.len());
                replay.extend_from_slice(&(sbytes.len() as u32).to_le_bytes());
                replay.extend_from_slice(&sbytes);
                replay.extend_from_slice(&pbytes);
                std::fs::create_dir_all(&violations_dir).ok();
                std::fs::write(violations_dir.join(format!("viol_{:04}.replay.bin", index)), &replay).ok();
                std::fs::write(violations_dir.join(format!("viol_{:04}.json", index)), &json).ok();
                std::fs::write(violations_dir.join(format!("viol_{:04}.schema.bin", index)), &sbytes).ok();
                std::fs::write(violations_dir.join(format!("viol_{:04}.policies.bin", index)), &pbytes).ok();
                #[cfg(feature = "s3")]
                if let Some(ref u) = viol_uploader {
                    u.put(format!("viol_{:04}.json", index), json.clone());
                    u.put(format!("viol_{:04}.schema.bin", index), sbytes.clone());
                    u.put(format!("viol_{:04}.policies.bin", index), pbytes.clone());
                    u.put(format!("viol_{:04}.replay.bin", index), replay.clone());
                }
                eprintln!("  Rep {}: DRT VIOLATION #{} captured (base_seed={:?})",
                    rep_id, index, prov.map(|p| p.base_seed));
            },
        );
        let _ = std::fs::remove_dir_all(&scratch_root);
        let batches = sink.batches();
        let last_logged = sink.last_attempt();
        let durable = sink.finish(attempts::RunState {
            attempts: result.stats.attempts, violations: result.violation_count,
            violations_saved, ..Default::default()
        });

        #[cfg(feature = "s3")]
        if let Some(u) = viol_uploader {
            let n = u.finish();
            if n > 0 { eprintln!("  Rep {}: uploaded {} violation objects to S3", rep_id, n); }
        }

        // The rep's own timeline (a diagnostic: the time axis of the results is the probe's), in the
        // format of the probe's `throughput/rep_NN.json`. Its clock starts with the supervisor.
        let el = (result.stats.elapsed_secs + since_t0).max(1e-9);
        write_timeline(&output_dir, &ThroughputResult {
            rep_id,
            generator: generator.name().to_string(),
            target: target.name().to_string(),
            duration_secs: el,
            seed: run_seed,
            valid_count: result.stats.valid,
            attempt_count: result.stats.attempts,
            throughput_valid_per_sec: result.stats.valid as f64 / el,
            throughput_attempts_per_sec: result.stats.attempts as f64 / el,
            elapsed_secs: el,
            params: params.clone(),
            snapshots: result.stats.snapshots.iter().map(|e| {
                cedar_drt_coverage::experiment::config::ThroughputSnapshot {
                    elapsed_secs: e.elapsed_secs + since_t0, valid_count: e.valid, attempt_count: e.attempts,
                }
            }).collect(),
            counters: {
                let mut c: std::collections::BTreeMap<String, u64> =
                    result.counters.iter().map(|(k, v)| (k.to_string(), *v)).collect();
                // The run's findings and restarts, named as the guided arms' are (`guided::counters_of`).
                c.insert("violations".to_string(), result.violation_count);
                c.insert("violations_saved".to_string(), violations_saved);
                c.insert("restarts".to_string(), restart);
                c.insert("wall_ms".to_string(), (el * 1000.0) as u64);
                c
            },
        }, "collect_rep");

        let n_target = watcher.n();
        let sig = watcher.signal();
        let doc = serde_json::json!({
            "arm": arm, "rep": rep_id, "guided": false,
            "n_target": n_target, "attempts_at_stop": result.stats.attempts,
            "overshoot": n_target.map(|n| result.stats.attempts as i64 - n as i64),
            "valid": result.stats.valid, "inputs_logged": result.stats.valid, "batches": batches,
            "last_logged_attempt": last_logged,
            "violations": result.violation_count, "restarts": restart,
            "wall_secs": el, "guard_secs": guard, "stopped_by": "attempts", "preset_duration": null,
            "signal_source": sig.as_ref().map(|s| s.source.clone()),
            "signal_arrived_secs": sig.as_ref().map(|s| s.arrived_secs + since_t0),
        });
        let reached = n_target.map(|n| result.stats.attempts >= n).unwrap_or(false);
        eprintln!("Rep {}: done. {} valid from {} attempts (N = {:?}) in {:.1}s ({} violations, restart {})",
            rep_id, result.stats.valid, result.stats.attempts, n_target, el, result.violation_count, restart);
        if reached && durable {
            attempts::write_collect_done(&output_dir, rep_id, doc);
        } else if !durable {
            attempts::write_collect_invalid(&output_dir, rep_id, "some corpus batches could not be written", doc);
        } else {
            // Stopped for another reason (ON_VIOLATION=stop, --valid-count): not a completed rep.
            attempts::write_collect_invalid(&output_dir, rep_id, "the collect stopped before the probe's attempt count", doc);
        }
        return;
    }

    // Orchestrator mode
    let output_dir = PathBuf::from(&args.output_dir);
    let exe = std::env::current_exe().expect("failed to get current exe path");
    let cores = num_cores();
    let mut children = Vec::new();

    eprintln!("Launching {} collection reps (target: {} valid inputs each)",
        args.reps, args.valid_count);

    for rep in 0..args.reps {
        let cmd_args: Vec<String> = vec![
            "collect".to_string(),
            "--generator".to_string(), args.generator.as_str().to_string(),
            "--target".to_string(), args.target.as_str().to_string(),
            "--valid-count".to_string(), args.valid_count.to_string(),
            "--seed-base".to_string(), args.seed_base.to_string(),
            "--seed-stride".to_string(), args.seed_stride.to_string(),
            "--output-dir".to_string(), args.output_dir.clone(),
            "--buffer-size".to_string(), args.buffer_size.to_string(),
            "--lean-size".to_string(), args.lean_size.to_string(),
            "--strategy".to_string(), args.strategy.clone(),
            "--snapshot-interval".to_string(), args.snapshot_interval.to_string(),
            "--single-rep".to_string(), rep.to_string(),
        ];

        let core = if args.cpu_pin { Some(core_for_rep(rep, cores)) } else { None };

        let child = if let Some(c) = core {
            std::process::Command::new("taskset")
                .arg("-c")
                .arg(c.to_string())
                .arg(&exe)
                .args(&cmd_args)
                .spawn()
        } else {
            std::process::Command::new(&exe)
                .args(&cmd_args)
                .spawn()
        };

        match child {
            Ok(c) => children.push((rep, c)),
            Err(e) => eprintln!("Failed to spawn rep {}: {}", rep, e),
        }
    }

    for (rep, mut child) in children {
        match child.wait() {
            Ok(status) if status.success() => {}
            Ok(status) => eprintln!("Rep {} exited with {}", rep, status),
            Err(e) => eprintln!("Rep {} wait error: {}", rep, e),
        }
    }

    eprintln!("Collection complete. Results in: {}", output_dir.join("collect").display());
}

fn unix_ms() -> u64 {
    std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_millis() as u64).unwrap_or(0)
}

/// The supervisor of an unguided collect: run this binary again as the collect (COLLECT_CHILD=1),
/// restart it after a crash (it resumes from its last durable batch, for the attempts that remain,
/// with the corpus and the counters of the run so far), and stop when the completion marker exists.
/// The guard (`guard_secs` of wall-clock time over all the restarts) and `MAX_RESTARTS` end it
/// with the rep INVALID.
fn supervise_unguided_collect(output_dir: &std::path::Path, rep_id: u32, guard_secs: u64) {
    let done = attempts::collect_done_path(output_dir, rep_id);
    let _ = std::fs::remove_file(&done);
    let _ = std::fs::remove_file(attempts::collect_invalid_path(output_dir, rep_id));
    let _ = std::fs::remove_file(attempts::index_path(output_dir, rep_id));
    let max_restarts = cedar_drt_coverage::experiment::guided::max_restarts();
    let t0 = std::time::Instant::now();
    let t0_ms = unix_ms();
    let exe = std::env::current_exe().expect("current exe");
    let argv: Vec<std::ffi::OsString> = std::env::args_os().skip(1).collect();
    let mut exits: Vec<String> = Vec::new();
    let mut k = 0u64;
    loop {
        let mut cmd = std::process::Command::new(&exe);
        cmd.args(&argv).env("COLLECT_CHILD", "1").env("COLLECT_RESTART", k.to_string())
            .env("COLLECT_T0_UNIX_MS", t0_ms.to_string());
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt;
            cmd.process_group(0);
        }
        let mut child = cmd.spawn().expect("cannot start the collect");
        let status = loop {
            if let Ok(Some(st)) = child.try_wait() {
                break Some(st);
            }
            if t0.elapsed().as_secs() >= guard_secs {
                #[cfg(unix)]
                unsafe {
                    libc::killpg(child.id() as i32, libc::SIGKILL);
                }
                let _ = child.kill();
                let _ = child.wait();
                exits.push(format!("killed by the guard at {:.0}s", t0.elapsed().as_secs_f64()));
                let have_n = std::fs::read_to_string(output_dir.join(format!("throughput/probe_final_rep_{rep_id:02}.json"))).is_ok();
                attempts::write_collect_invalid(output_dir, rep_id,
                    &format!("the collect guard ({guard_secs}s, COLLECT_GUARD_SECS) was hit{}",
                        if have_n { "" } else { ", the probe signal never arrived" }),
                    serde_json::json!({"restarts": k, "exits": exits, "wall_secs": t0.elapsed().as_secs_f64(), "guard_secs": guard_secs}));
                return;
            }
            std::thread::sleep(std::time::Duration::from_millis(200));
        };
        exits.push(format!("{:?} at {:.0}s", status, t0.elapsed().as_secs_f64()));
        if done.is_file() {
            if k > 0 {
                eprintln!("Rep {rep_id}: the collect completed after {k} restart(s) ({exits:?})");
            }
            return;
        }
        if attempts::collect_invalid_path(output_dir, rep_id).is_file() {
            return; // the child itself declared the rep invalid
        }
        if k >= max_restarts {
            attempts::write_collect_invalid(output_dir, rep_id,
                &format!("{k} restarts used (MAX_RESTARTS) and the collect exited again"),
                serde_json::json!({"restarts": k, "exits": exits, "wall_secs": t0.elapsed().as_secs_f64()}));
            return;
        }
        eprintln!("WARNING: Rep {rep_id}: the collect exited before completing ({:?}) after {:.0}s; restarting it from its last durable batch",
            status, t0.elapsed().as_secs_f64());
        k += 1;
    }
}

fn cmd_analyze(args: AnalyzeArgs) {
    use cedar_drt_coverage::experiment::analyze;

    let output_dir = PathBuf::from(&args.output_dir);
    let analyze_dir = output_dir.join("analyze");
    std::fs::create_dir_all(&analyze_dir).ok();

    let mut all_results = Vec::new();
    // The cut of each rep (None: no cut asked; Some(None): the rep is invalid, skip it).
    let cut_of = |rep: u32| -> Option<Option<usize>> {
        if !args.use_cut {
            return None;
        }
        let p = output_dir.join(format!("cut/rep_{rep:02}.json"));
        let doc: Option<serde_json::Value> = std::fs::read_to_string(&p).ok().and_then(|t| serde_json::from_str(&t).ok());
        match doc {
            Some(d) if d["ok"].as_bool() == Some(true) => Some(d["n_inputs_used"].as_u64().map(|n| n as usize)),
            _ => {
                eprintln!("Rep {rep}: no valid cut at {} (the rep is INVALID): not analyzed", p.display());
                Some(None)
            }
        }
    };

    // S3 source: stream corpus directly from S3
    #[cfg(feature = "s3")]
    if let (Some(bucket), Some(prefix)) = (&args.s3_bucket, &args.s3_prefix) {
        let rt = tokio::runtime::Runtime::new().unwrap();
        for rep in 0..args.reps {
            let rep_prefix = format!("{}/rep_{:02}/corpus", prefix, rep);
            let limit = match cut_of(rep) { Some(None) => continue, Some(Some(n)) => Some(n), None => None };
            eprintln!("Analyzing rep {} from s3://{}/{} (cut: {:?})...", rep, bucket, rep_prefix, limit);

            let result = rt.block_on(async {
                let client = cedar_drt_coverage::experiment::s3::make_client().await;
                analyze::replay_and_analyze_from_s3(&client, bucket, &rep_prefix, &args.format, limit).await
            });

            let result_path = analyze_dir.join(format!("rep_{:02}.json", rep));
            let json = serde_json::to_string_pretty(&result).unwrap();
            std::fs::write(&result_path, &json).unwrap();
            eprintln!("  corpus_size={} unique={} mean_nodes={:.1} 3-paths={}",
                result.corpus_size, result.unique_inputs, result.mean_node_count,
                result.cumulative_3paths);

            all_results.push(result);
        }
    } else {
        // Local source
        for rep in 0..args.reps {
            let rep_dir = output_dir.join(format!("collect/rep_{:02}", rep));
            if !rep_dir.exists() {
                eprintln!("Warning: {} does not exist, skipping", rep_dir.display());
                continue;
            }

            let limit = match cut_of(rep) { Some(None) => continue, Some(Some(n)) => Some(n), None => None };
            eprintln!("Analyzing rep {} (cut: {:?})...", rep, limit);
            let result = if args.format == "jsonl" {
                analyze::analyze_collection_dir(&rep_dir)
            } else {
                analyze::replay_and_analyze(&rep_dir, &args.format, limit)
            };

            let result_path = analyze_dir.join(format!("rep_{:02}.json", rep));
            let json = serde_json::to_string_pretty(&result).unwrap();
            std::fs::write(&result_path, &json).unwrap();
            eprintln!("  corpus_size={} unique={} mean_nodes={:.1} 3-paths={}",
                result.corpus_size, result.unique_inputs, result.mean_node_count,
                result.cumulative_3paths);

            all_results.push(result);
        }
    }

    #[cfg(not(feature = "s3"))]
    {
        for rep in 0..args.reps {
            let rep_dir = output_dir.join(format!("collect/rep_{:02}", rep));
            if !rep_dir.exists() {
                eprintln!("Warning: {} does not exist, skipping", rep_dir.display());
                continue;
            }

            let limit = match cut_of(rep) { Some(None) => continue, Some(Some(n)) => Some(n), None => None };
            eprintln!("Analyzing rep {} (cut: {:?})...", rep, limit);
            let result = if args.format == "jsonl" {
                analyze::analyze_collection_dir(&rep_dir)
            } else {
                analyze::replay_and_analyze(&rep_dir, &args.format, limit)
            };

            let result_path = analyze_dir.join(format!("rep_{:02}.json", rep));
            let json = serde_json::to_string_pretty(&result).unwrap();
            std::fs::write(&result_path, &json).unwrap();
            eprintln!("  corpus_size={} unique={} mean_nodes={:.1} 3-paths={}",
                result.corpus_size, result.unique_inputs, result.mean_node_count,
                result.cumulative_3paths);

            all_results.push(result);
        }
    }

    if all_results.is_empty() {
        eprintln!("No results to summarize.");
        return;
    }

    // Aggregate summary
    let n = all_results.len() as f64;
    let mean_corpus: f64 = all_results.iter().map(|r| r.corpus_size as f64).sum::<f64>() / n;
    let mean_unique: f64 = all_results.iter().map(|r| r.unique_inputs as f64).sum::<f64>() / n;
    let mean_nodes: f64 = all_results.iter().map(|r| r.mean_node_count).sum::<f64>() / n;
    let mean_2paths: f64 = all_results.iter().map(|r| r.cumulative_2paths as f64).sum::<f64>() / n;
    let mean_3paths: f64 = all_results.iter().map(|r| r.cumulative_3paths as f64).sum::<f64>() / n;

    let summary = serde_json::json!({
        "reps": all_results.len(),
        "mean_corpus_size": mean_corpus,
        "mean_unique_inputs": mean_unique,
        "mean_node_count": mean_nodes,
        "mean_2paths": mean_2paths,
        "mean_3paths": mean_3paths,
        "per_rep": all_results,
    });

    let summary_path = analyze_dir.join("summary.json");
    let json = serde_json::to_string_pretty(&summary).unwrap();
    std::fs::write(&summary_path, &json).unwrap();
    eprintln!("\nSummary written to {}", summary_path.display());
    eprintln!("  mean_corpus={:.0} mean_unique={:.0} mean_nodes={:.1} mean_3paths={:.0}",
        mean_corpus, mean_unique, mean_nodes, mean_3paths);

    // S3 result upload
    #[cfg(feature = "s3")]
    {
        if let (Some(bucket), Some(prefix)) = (&args.s3_upload_bucket, &args.s3_upload_prefix) {
            eprintln!("Uploading analyze results to s3://{}/{}/", bucket, prefix);
            let rt = tokio::runtime::Runtime::new().unwrap();
            rt.block_on(async {
                let client = cedar_drt_coverage::experiment::s3::make_client().await;
                cedar_drt_coverage::experiment::s3::upload_directory(
                    &client, bucket, prefix, &analyze_dir,
                ).await.unwrap();
            });
            eprintln!("Upload complete.");
        }
    }
}

fn cmd_run_all(args: RunAllArgs) {
    eprintln!("=== Phase 1: Throughput ===");
    let tp_args = ThroughputArgs {
        generator: args.generator.clone(),
        target: args.target.clone(),
        guided: false,
        fuzz_target: "validation-drt-type-directed".to_string(),
        duration: args.duration,
        reps: args.reps,
        seed_base: args.seed_base,
        seed_stride: args.seed_stride,
        output_dir: args.output_dir.clone(),
        cpu_pin: args.cpu_pin,
        buffer_size: args.buffer_size,
        lean_size: args.lean_size,
        strategy: args.strategy.clone(),
        snapshot_interval: 1,
        single_rep: None,
    };
    cmd_throughput(tp_args);

    // Read summary to get mean N
    let output_dir = PathBuf::from(&args.output_dir);
    let summary_path = output_dir.join("throughput/summary.json");
    let mean_n = if let Ok(data) = std::fs::read_to_string(&summary_path) {
        if let Ok(summary) = serde_json::from_str::<serde_json::Value>(&data) {
            summary["mean_valid_count"].as_f64().unwrap_or(1000.0) as u64
        } else {
            1000
        }
    } else {
        eprintln!("Warning: could not read throughput summary, using N=1000");
        1000
    };

    eprintln!("\n=== Phase 2: Collection (N={}) ===", mean_n);
    let collect_args = CollectArgs {
        generator: args.generator.clone(),
        target: args.target.clone(),
        guided: false,
        fuzz_target: "validation-drt-type-directed".to_string(),
        probe_final: None,
        run_secs: args.duration,
        valid_count: mean_n,
        reps: args.reps,
        seed_base: args.seed_base,
        seed_stride: args.seed_stride,
        output_dir: args.output_dir.clone(),
        cpu_pin: args.cpu_pin,
        buffer_size: args.buffer_size,
        lean_size: args.lean_size,
        strategy: args.strategy.clone(),
        snapshot_interval: 10,
        single_rep: None,
        #[cfg(feature = "s3")]
        s3_bucket: None,
        #[cfg(feature = "s3")]
        s3_prefix: None,
    };
    cmd_collect(collect_args);

    eprintln!("\n=== Done ===");
    eprintln!("Results in: {}", args.output_dir);
}
