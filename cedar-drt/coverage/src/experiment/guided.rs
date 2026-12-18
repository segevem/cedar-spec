use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use serde::{Deserialize, Serialize};

use crate::experiment::config::{ThroughputResult, ThroughputSnapshot, GeneratorParams};


/// A filesystem-safe token identifying an approach, derived from its (approach-specific)
/// output directory's final component. Used to make per-rep scratch dirs (libFuzzer corpus,
/// the drain log dir) unique PER APPROACH, so approaches running the same rep in parallel
/// don't collide in `/dev/shm` (which would race-split their logged inputs into each other's
/// corpus). Falls back to a hash of the full path if the component isn't usable.
fn approach_tag(output_dir: &Path) -> String {
    let raw = output_dir
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("approach");
    let cleaned: String = raw
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '-' || c == '_' { c } else { '_' })
        .collect();
    if cleaned.is_empty() { "approach".to_string() } else { cleaned }
}

/// Stats JSON written by `guided_log::write_stats` in the fuzz crate (every snapshot, and at exit).
#[derive(Debug, Serialize, Deserialize)]
pub struct FuzzStats {
    pub valid_count: u64,
    pub total_count: u64,
    pub elapsed_ms: u64,
    pub snapshots: Vec<(u64, u64, u64)>, // (elapsed_ms, valid, total)
    /// (policy, request environment) pairs tried and compiled (SymCC targets; else 0).
    #[serde(default)]
    pub pairs_total: u64,
    #[serde(default)]
    pub pairs_compiled: u64,
    /// Validation targets: attempts whose schema did not convert, and inputs the Rust strict
    /// validator accepted (the other valid inputs are ill-typed).
    #[serde(default)]
    pub no_schema: u64,
    #[serde(default)]
    pub strict_valid: u64,
    /// Rust-vs-Lean disagreements the fuzz target recorded (all counted, the first distinct ones
    /// saved: `violations_saved`). A disagreement does not stop the fuzzer.
    #[serde(default)]
    pub violations: u64,
    #[serde(default)]
    pub violations_saved: u64,
    /// Validation targets: disagreements explained by the known `action` spelling divergence
    /// (Lean substitutes the action literal for `action`, Rust does not), counted apart from
    /// `violations`; `known_action_spelling_saved` of them were saved (`known_*` files).
    #[serde(default)]
    pub known_action_spelling: u64,
    #[serde(default)]
    pub known_action_spelling_saved: u64,
    /// Written by the supervisor ([`run_supervised`]), not by the fuzz target: how many times the
    /// fuzzer was RESTARTED after it exited before the time limit (a crash, an out-of-memory, a
    /// timeout), the wall-clock length of the whole rep, and how each process exited.
    #[serde(default)]
    pub restarts: u64,
    #[serde(default)]
    pub wall_ms: u64,
    #[serde(default)]
    pub exits: Vec<String>,
    /// Hybrid targets: what each process's random phase did (the target's `hybrid` stats entry).
    #[serde(default, rename = "hybrid_procs")]
    pub hybrid: Vec<serde_json::Value>,
    /// libFuzzer's `INITED` line of each process (after its initial corpus load: `corp: kept/size`).
    #[serde(default)]
    pub inited: Vec<String>,
    /// The target's own `hybrid` entry (one process's stats file only; [`run_supervised`] joins them).
    #[serde(default, rename = "hybrid")]
    pub hybrid_entry: Option<serde_json::Value>,
}

/// The libFuzzer settings that every guided arm gets alike.
///
/// * `MAX_LEN` (default 65536): `-max_len`, the longest input libFuzzer makes. A guided arm that
///   reads its draws from the input (the derived generators) and one that feeds `arbitrary` both
///   see the same limit.
/// * the seed: libFuzzer treats `-seed=0` as "pick a random seed", so a rep's libFuzzer seed is
///   `SEED_BASE + rep + 1`, which is never 0 and differs between reps (see [`fuzz_seed`]).
fn max_len() -> u64 {
    std::env::var("MAX_LEN").ok().and_then(|s| s.parse().ok()).filter(|&n| n > 0).unwrap_or(65536)
}

/// The libFuzzer seed of a rep: `seed_base + rep + 1`, kept in `1..=2^31-1` (libFuzzer's seed is an
/// `int`, and 0 means random).
pub fn fuzz_seed(seed_base: u64, rep_id: u32) -> u64 {
    (seed_base.wrapping_add(rep_id as u64) % 2_147_483_646) + 1
}

/// How to start the fuzz target. With `FUZZ_BIN_DIR` set to the directory of the built fuzz
/// binaries (`cargo fuzz build`) and the binary there, the binary runs directly: that does not
/// take cargo's build lock, so reps starting together do not queue on it. Otherwise `cargo fuzz
/// run` is used, with `FUZZ_TOOLCHAIN` (default `+nightly`; empty for the default toolchain) and
/// `FUZZ_FEATURES` (for example `specimen-gen`).
fn fuzz_command(fuzz_target: &str, corpus: &Path, libfuzzer_args: &[String]) -> Command {
    if let Some(dir) = std::env::var_os("FUZZ_BIN_DIR") {
        let bin = PathBuf::from(dir).join(fuzz_target);
        if bin.is_file() {
            let mut cmd = Command::new(bin);
            cmd.arg(corpus).args(libfuzzer_args);
            return cmd;
        }
    }
    let mut cmd = Command::new("cargo");
    let toolchain = std::env::var("FUZZ_TOOLCHAIN").unwrap_or_else(|_| "+nightly".to_string());
    if !toolchain.is_empty() {
        cmd.arg(toolchain);
    }
    cmd.args(["fuzz", "run", "-s", "none"]);
    if let Some(f) = std::env::var("FUZZ_FEATURES").ok().filter(|f| !f.is_empty()) {
        cmd.args(["--features", &f]);
    }
    cmd.arg(fuzz_target).arg(corpus).arg("--").args(libfuzzer_args);
    cmd
}

/// How a supervised fuzzer run ended.
pub struct Supervised {
    /// The stats of the whole run: the processes' stats joined (see [`run_supervised`]).
    pub stats: FuzzStats,
    /// Whether the LAST process exited by itself, successfully.
    pub clean_exit: bool,
    /// Whether any process exited early (and so was restarted, or the restarts ran out).
    pub any_unclean: bool,
    /// Whether the run reached its stop: [`StopRule::Time`], the full duration; [`StopRule::Attempts`],
    /// attempts >= N with N known. False after the restarts ran out or the guard hit.
    pub completed: bool,
    /// Why the run did not complete (None if it did).
    pub failure: Option<String>,
    /// The collect's N (attempts mode), once known.
    pub n_target: Option<u64>,
}

/// When a supervised fuzzer run stops.
pub enum StopRule<'a> {
    /// The probe: after this many seconds of wall-clock time (libFuzzer's `-max_total_time`).
    Time(u64),
    /// The collect: after N attempts, N being the probe's count, which arrives through `signal`
    /// at some point while the run goes on. `guard_secs` is the failure guard (not a stopping
    /// rule): past it the fuzzer is killed and the rep is INVALID. `log_dir` and
    /// `max_logged_attempt` let a restart wait for the drain and start its attempt count after the
    /// last logged input.
    Attempts {
        signal: &'a crate::experiment::attempts::SignalWatcher,
        guard_secs: u64,
        log_dir: PathBuf,
        max_logged_attempt: std::sync::Arc<std::sync::atomic::AtomicU64>,
    },
}

/// libFuzzer's per-input `-timeout` in seconds (`FUZZ_TIMEOUT_SECS`, default 300).
fn fuzz_timeout_secs() -> u64 {
    std::env::var("FUZZ_TIMEOUT_SECS").ok().and_then(|s| s.parse().ok()).filter(|&n| n > 0).unwrap_or(300)
}

/// The most times a rep's fuzzer is restarted (`MAX_RESTARTS`, default 50).
pub fn max_restarts() -> u64 {
    std::env::var("MAX_RESTARTS").ok().and_then(|s| s.parse().ok()).unwrap_or(50)
}

fn pending_logged(dir: &Path) -> usize {
    std::fs::read_dir(dir)
        .map(|rd| rd.filter_map(|e| e.ok()).filter(|e| !e.file_name().to_string_lossy().starts_with('.')).count())
        .unwrap_or(0)
}

/// Run the fuzz target until its stop ([`StopRule`]), and RESTART it when it exits before that.
///
/// A disagreement between Rust and Lean does not end the fuzzer (the target records it and goes
/// on, see `guided_log::record_violation`), but a crash, an out-of-memory, a timeout or a bug in
/// the generators can still end a process. So, until the stop (or `MAX_RESTARTS` restarts), a
/// process that exits early is restarted with a different libFuzzer seed, the SAME working corpus
/// (`<work_dir>/corpus`: the fuzzer resumes from what it had found; libFuzzer runs those inputs
/// again at start-up, and they count as attempts like any other execution) and the attempt count
/// continued: process k gets `CEDAR_FUZZ_ATTEMPT_OFFSET` = the attempts before it (in attempts
/// mode, at least the attempt index of the last input it logged, after the drain has taken them
/// all, so that attempt indexes never go back). The exit is kept in `exits`, the artifact libFuzzer
/// wrote (`crash-*`, `oom-*`, `timeout-*`) stays in `artifact_dir`, and every process's stderr goes
/// to `stderr_path`.
///
/// In ATTEMPTS mode no time limit is given to libFuzzer. As soon as N is known it is written to
/// `<work_dir>/stop_at` (`CEDAR_FUZZ_STOP_FILE`), and the target ends itself right after attempt N
/// (or at once if it is past N). The rep is complete when attempts >= N.
///
/// The processes' stats files are joined into `stats_path`: counts are summed (attempts: the
/// continued count), the timeline is continued (the n-th process's snapshots are shifted by the
/// wall-clock time at which it started and by the counts before it), `restarts` is the number of
/// restarts and `wall_ms` the length of the whole run. `env` is added to every process's environment.
#[allow(clippy::too_many_arguments)]
pub fn run_supervised(
    fuzz_target: &str,
    stop: StopRule<'_>,
    seed: u64,
    max_len_arg: &str,
    work_dir: &Path,
    stats_path: &Path,
    artifact_dir: &Path,
    stderr_path: &Path,
    env: &[(&str, std::ffi::OsString)],
) -> Supervised {
    use std::sync::atomic::Ordering;
    let t0 = std::time::Instant::now();
    let _ = std::fs::remove_file(stderr_path);
    let corpus = work_dir.join("corpus");
    let _ = std::fs::remove_dir_all(work_dir);
    std::fs::create_dir_all(&corpus).ok();
    let stop_file = work_dir.join("stop_at");
    // (start ms, stats file, exit, attempt offset of the process)
    let mut procs: Vec<(u64, PathBuf, Option<std::process::ExitStatus>, u64)> = Vec::new();
    let mut k = 0u64;
    let mut offset = 0u64;
    let mut completed = false;
    let mut failure: Option<String> = None;
    let mut stop_written = false;
    let mut inited: Vec<String> = Vec::new();
    let write_stop = |n: u64, written: &mut bool| {
        if !*written {
            let tmp = work_dir.join(".stop_at.tmp");
            if std::fs::write(&tmp, n.to_string()).is_ok() && std::fs::rename(&tmp, &stop_file).is_ok() {
                *written = true;
            }
        }
    };
    loop {
        let mut libfuzzer_args = vec![
            format!("-seed={}", if k == 0 { seed } else { (seed + 7919 * k) % 2_147_483_646 + 1 }),
            // A larger RSS limit than libFuzzer's default (8 GB; the default is
            // 2 GB, too low for the Lean-linked targets).
            "-rss_limit_mb=8192".to_string(),
            format!("-max_len={max_len_arg}"),
            // A hung input (a generator that does not return) ends the process after this many
            // seconds with a `timeout-*` artifact, and the supervisor restarts it; libFuzzer's
            // default (1200 s) would let one input eat a third of a one-hour rep.
            format!("-timeout={}", fuzz_timeout_secs()),
            format!("-artifact_prefix={}/", artifact_dir.display()),
        ];
        // As the nightly campaign: `-len_control=0`, inputs up to -max_len from the start, instead
        // of libFuzzer's slow ramp of the length limit. GUIDED_LEN_CONTROL=1 keeps the ramp.
        if std::env::var("GUIDED_LEN_CONTROL").ok().as_deref() != Some("1") {
            libfuzzer_args.push("-len_control=0".to_string());
        }
        match &stop {
            StopRule::Time(total_secs) => {
                let remaining = total_secs.saturating_sub(t0.elapsed().as_secs());
                if k > 0 && remaining < 2 {
                    completed = true; // the time is up: the run did last its full length
                    break;
                }
                libfuzzer_args.insert(0, format!("-max_total_time={remaining}"));
            }
            StopRule::Attempts { signal, .. } => {
                if let Some(n) = signal.n() {
                    if offset >= n {
                        completed = true;
                        break;
                    }
                    write_stop(n, &mut stop_written);
                }
            }
        }
        let proc_seed = if k == 0 { seed } else { (seed + 7919 * k) % 2_147_483_646 + 1 };
        let proc_stats = stats_path.with_extension(format!("proc{k}.json"));
        let _ = std::fs::remove_file(&proc_stats);
        let stderr_file = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(stderr_path)
            .map(std::process::Stdio::from)
            .unwrap_or_else(|_| std::process::Stdio::null());
        let mut cmd = fuzz_command(fuzz_target, &corpus, &libfuzzer_args);
        cmd.env("CEDAR_FUZZ_STATS", &proc_stats)
            // A timeline point per second (the fuzz target writes it).
            .env("CEDAR_FUZZ_SNAPSHOT_MS", "1000")
            .env("CEDAR_FUZZ_ATTEMPT_OFFSET", offset.to_string())
            // For the hybrid targets: this process's libFuzzer seed (the random phase's PRNG).
            .env("CEDAR_FUZZ_SEED", proc_seed.to_string())
            .current_dir(fuzz_dir())
            .stdout(std::process::Stdio::null())
            .stderr(stderr_file);
        if matches!(stop, StopRule::Attempts { .. }) {
            cmd.env("CEDAR_FUZZ_STOP_FILE", &stop_file);
        }
        // The probe's wall-clock length, for the hybrid targets: their random phase runs before
        // libFuzzer's `-max_total_time` starts, so they end themselves at the deadline.
        if let StopRule::Time(total_secs) = &stop {
            cmd.env("CEDAR_FUZZ_DEADLINE_SECS", total_secs.saturating_sub(t0.elapsed().as_secs()).to_string());
        }
        let stderr_before = std::fs::metadata(stderr_path).map(|m| m.len()).unwrap_or(0);
        for (key, val) in env {
            cmd.env(key, val);
        }
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt;
            cmd.process_group(0); // the child leads its own group, so a kill takes cargo and the fuzzer
        }
        let start_ms = t0.elapsed().as_millis() as u64;
        let mut guard_hit = false;
        let status = match cmd.spawn() {
            Ok(mut child) => loop {
                match child.try_wait() {
                    Ok(Some(st)) => break Some(st),
                    Ok(None) => {}
                    Err(_) => break child.wait().ok(),
                }
                if let StopRule::Attempts { signal, guard_secs, .. } = &stop {
                    if let Some(n) = signal.n() {
                        write_stop(n, &mut stop_written);
                    }
                    if t0.elapsed().as_secs() >= *guard_secs {
                        guard_hit = true;
                        #[cfg(unix)]
                        unsafe {
                            libc::killpg(child.id() as i32, libc::SIGKILL);
                        }
                        let _ = child.kill();
                        break child.wait().ok();
                    }
                }
                std::thread::sleep(std::time::Duration::from_millis(100));
            },
            Err(e) => {
                eprintln!("WARNING: failed to spawn the fuzz target: {e}");
                None
            }
        };
        let ok = matches!(&status, Some(st) if st.success());
        inited.push(inited_line(stderr_path, stderr_before));
        // The attempts this process made: its stats (exact after a clean exit; a process that
        // died loses up to one snapshot interval), and, in attempts mode, at least the attempt
        // index of its last logged input, once the drain has taken everything it logged.
        let made = read_fuzz_stats(&proc_stats).map(|s| s.total_count).unwrap_or(0);
        let mut next = offset + made;
        if let StopRule::Attempts { log_dir, max_logged_attempt, .. } = &stop {
            let w0 = std::time::Instant::now();
            while pending_logged(log_dir) > 0 && w0.elapsed().as_secs() < 120 {
                std::thread::sleep(std::time::Duration::from_millis(100));
            }
            next = next.max(max_logged_attempt.load(Ordering::SeqCst));
        }
        procs.push((start_ms, proc_stats, status, offset));
        offset = next;
        if guard_hit {
            failure = Some(format!(
                "the collect guard ({}s, COLLECT_GUARD_SECS) was hit after {} attempts{}",
                if let StopRule::Attempts { guard_secs, .. } = &stop { *guard_secs } else { 0 },
                offset,
                match &stop { StopRule::Attempts { signal, .. } if signal.n().is_none() => ", the probe signal never arrived".to_string(),
                              StopRule::Attempts { signal, .. } => format!(", N = {}", signal.n().unwrap()), _ => String::new() }
            ));
            break;
        }
        match &stop {
            StopRule::Time(_) => {
                if ok {
                    completed = true;
                    break;
                }
            }
            StopRule::Attempts { signal, .. } => {
                if let Some(n) = signal.n() {
                    if offset >= n {
                        completed = true;
                        break;
                    }
                }
            }
        }
        if k >= max_restarts() {
            failure = Some(format!("{k} restarts used (MAX_RESTARTS), the fuzzer exited again after {offset} attempts"));
            eprintln!("WARNING: {fuzz_target}: {k} restarts used, not restarting again");
            break;
        }
        eprintln!(
            "WARNING: {fuzz_target}: the fuzzer exited before its stop (status={:?}) after {:.0}s, {} attempts; restarting",
            status, t0.elapsed().as_secs_f64(), offset
        );
        k += 1;
    }
    let wall_ms = t0.elapsed().as_millis() as u64;
    let _ = std::fs::remove_dir_all(work_dir);

    // Join the processes' stats.
    let mut joined = FuzzStats {
        valid_count: 0, total_count: 0, elapsed_ms: 0, snapshots: Vec::new(), pairs_total: 0,
        pairs_compiled: 0, no_schema: 0, strict_valid: 0, violations: 0, violations_saved: 0, known_action_spelling: 0, known_action_spelling_saved: 0, restarts: procs.len().saturating_sub(1) as u64,
        wall_ms, exits: Vec::new(), hybrid: Vec::new(), inited: inited.into_iter().filter(|l| !l.is_empty()).collect(),
        hybrid_entry: None,
    };
    let mut any_unclean = false;
    let mut last_clean = false;
    for (start_ms, path, status, off) in &procs {
        let ok = matches!(status, Some(st) if st.success());
        any_unclean |= !ok;
        last_clean = ok;
        joined.exits.push(match status {
            Some(st) => format!("{st} at {:.0}s", *start_ms as f64 / 1000.0),
            None => format!("not started/waited at {:.0}s", *start_ms as f64 / 1000.0),
        });
        let Some(st) = read_fuzz_stats(path) else { continue };
        if let Some(h) = &st.hybrid_entry {
            joined.hybrid.push(h.clone());
        }
        for (el, v, t) in &st.snapshots {
            joined.snapshots.push((el + start_ms, v + joined.valid_count, t + off));
        }
        joined.elapsed_ms = joined.elapsed_ms.max(start_ms + st.elapsed_ms);
        joined.valid_count += st.valid_count;
        joined.pairs_total += st.pairs_total;
        joined.pairs_compiled += st.pairs_compiled;
        joined.no_schema += st.no_schema;
        joined.strict_valid += st.strict_valid;
        joined.violations += st.violations;
        joined.violations_saved += st.violations_saved;
        joined.known_action_spelling += st.known_action_spelling;
        joined.known_action_spelling_saved += st.known_action_spelling_saved;
        let _ = std::fs::remove_file(path);
    }
    joined.total_count = offset;
    if let Ok(json) = serde_json::to_string(&joined) {
        let _ = std::fs::write(stats_path, json);
    }
    let n_target = match &stop { StopRule::Attempts { signal, .. } => signal.n(), _ => None };
    if !completed && failure.is_none() {
        failure = Some("the run did not reach its stop".to_string());
    }
    Supervised { stats: joined, clean_exit: last_clean, any_unclean, completed, failure, n_target }
}

/// The `INITED` line libFuzzer printed (once it had loaded its corpus directory) to the part of
/// the stderr file that starts at `from`, or "".
fn inited_line(stderr_path: &Path, from: u64) -> String {
    let Ok(bytes) = std::fs::read(stderr_path) else { return String::new() };
    let tail = String::from_utf8_lossy(bytes.get(from as usize..).unwrap_or(&[])).into_owned();
    tail.lines().rev().find(|l| l.contains("INITED cov")).unwrap_or("").to_string()
}

/// Result of a guided fuzzing session.
#[derive(Debug, Serialize)]
pub struct GuidedResult {
    pub stats: FuzzStats,
    pub log_dir: PathBuf,
}

/// Run a single guided throughput repetition.
///
/// Uses `cargo fuzz run` — the canonical way a guided campaign runs — with a fresh empty
/// corpus, `-max_total_time`, and `-seed`. This is IDENTICAL to how
/// [`run_guided_collection_with_drain`] invokes the fuzzer; the only difference is that
/// throughput does NOT set `CEDAR_FUZZ_LOG_DIR`, so it measures the rate unburdened by
/// input logging/draining (via `CEDAR_FUZZ_STATS`).
pub fn run_guided_throughput(
    fuzz_target: &str,
    duration: Duration,
    rep_id: u32,
    seed: u64,
    output_dir: &Path,
    params: &GeneratorParams,
) -> (ThroughputResult, bool) {
    let stats_path = output_dir.join(format!("throughput/_fuzz_stats_rep_{:02}.json", rep_id));
    std::fs::create_dir_all(stats_path.parent().unwrap()).ok();

    // Use a fresh empty corpus for cold-start measurement. Keyed by APPROACH (derived
    // from the approach-specific `output_dir`) as well as rep, so approaches running the
    // same rep in parallel don't share libFuzzer's working corpus.
    let tag = approach_tag(output_dir);
    let empty_corpus =
        std::env::temp_dir().join(format!("cedar-fuzz-empty-corpus-{}-{}", tag, rep_id));
    let _ = std::fs::remove_dir_all(&empty_corpus);
    std::fs::create_dir_all(&empty_corpus).ok();

    // stderr goes to a file so that an early exit (a crash, an out-of-memory) can be diagnosed; it
    // is deleted after a run that needed no restart.
    let stderr_path = output_dir.join(format!("throughput/_fuzz_stderr_rep_{:02}.log", rep_id));
    let artifact_dir = output_dir.join(format!("throughput/rep_{:02}_artifacts", rep_id));
    let _ = std::fs::remove_dir_all(&artifact_dir);
    std::fs::create_dir_all(&artifact_dir).ok();
    // The probe saves the disagreements it meets, like the collect (they do not stop it).
    let violations_dir = output_dir.join(format!("throughput/rep_{:02}_violations", rep_id));
    let sup = run_supervised(
        fuzz_target,
        StopRule::Time(duration.as_secs()),
        seed,
        &max_len().to_string(),
        &empty_corpus,
        &stats_path,
        &artifact_dir,
        &stderr_path,
        &[("CEDAR_FUZZ_VIOLATION_DIR", violations_dir.clone().into_os_string())],
    );
    if sup.any_unclean {
        eprintln!(
            "WARNING: guided probe rep {rep_id}: the fuzzer exited early {} time(s) ({:?}); stderr kept at {}, artifacts at {}",
            sup.stats.restarts + if sup.clean_exit { 0 } else { 1 }, sup.stats.exits,
            stderr_path.display(), artifact_dir.display()
        );
    } else {
        let _ = std::fs::remove_file(&stderr_path);
        let _ = std::fs::remove_dir_all(&artifact_dir);
    }

    let _ = std::fs::remove_dir_all(&empty_corpus);

    // No stats file is an error to report, not a run with zero inputs.
    let stats = read_fuzz_stats(&stats_path).unwrap_or_else(|| {
        panic!(
            "guided probe rep {rep_id}: no readable stats at {} (did the fuzz target install \
             `guided_log::install_stats_at_exit` and call `note_attempt`?)",
            stats_path.display()
        )
    });

    let elapsed_secs = stats.elapsed_ms as f64 / 1000.0;

    let result = ThroughputResult {
        rep_id,
        generator: format!("guided:{}", fuzz_target),
        target: fuzz_target.to_string(),
        duration_secs: duration.as_secs_f64(),
        seed,
        valid_count: stats.valid_count,
        attempt_count: stats.total_count,
        throughput_valid_per_sec: stats.valid_count as f64 / elapsed_secs,
        throughput_attempts_per_sec: stats.total_count as f64 / elapsed_secs,
        elapsed_secs,
        params: params.clone(),
        snapshots: snapshots_of(&stats),
        counters: counters_of(&stats),
    };
    (result, sup.completed)
}

/// A fuzz run's snapshots in the experiment's timeline format (one point per second).
pub fn snapshots_of(stats: &FuzzStats) -> Vec<ThroughputSnapshot> {
    stats
        .snapshots
        .iter()
        .map(|(ms, valid, total)| ThroughputSnapshot {
            elapsed_secs: *ms as f64 / 1000.0,
            valid_count: *valid,
            attempt_count: *total,
        })
        .collect()
}

/// The counters of a guided run, named as the unguided target's (`Target::counters`) are.
pub fn counters_of(stats: &FuzzStats) -> std::collections::BTreeMap<String, u64> {
    [
        ("inputs_run", stats.total_count),
        ("inputs_compiled", stats.valid_count),
        ("inputs_valid", stats.valid_count),
        ("pairs_tried", stats.pairs_total),
        ("pairs_compiled", stats.pairs_compiled),
        ("no_schema", stats.no_schema),
        ("strict_valid", stats.strict_valid),
        ("violations", stats.violations),
        ("violations_saved", stats.violations_saved),
        ("known_action_spelling", stats.known_action_spelling),
        ("known_action_spelling_saved", stats.known_action_spelling_saved),
        ("restarts", stats.restarts),
        ("wall_ms", stats.wall_ms),
    ]
    .into_iter()
    .map(|(k, v)| (k.to_string(), v))
    .collect()
}

/// What a guided collection run produced.
#[derive(Debug)]
pub struct GuidedCollection {
    /// Inputs the drain took from the fuzz target's log directory (the corpus entries).
    pub drained: u64,
    /// The fuzz target's own stats (joined over restarts; `total_count` is the attempt count).
    pub stats: FuzzStats,
    /// Whether the fuzzer never exited before its stop (no restart).
    pub clean_exit: bool,
    /// Whether the rep is DONE: attempts >= N, N known, and every batch durable.
    pub completed: bool,
    /// Why not, if not.
    pub failure: Option<String>,
    pub n_target: Option<u64>,
    /// The attempt index of the last input logged.
    pub last_logged_attempt: u64,
    /// Corpus batches written.
    pub batches: u64,
    /// Where the fuzz target saved the Rust/Lean disagreements it met (may not exist).
    pub violations_dir: PathBuf,
}

/// Run one guided collection repetition, with logging on, until it has made N attempts, N being
/// the probe's attempt count that `signal` delivers at some point (there is no time limit; the
/// guard `guard_secs` only catches a run that never ends, and makes it INVALID). The fuzz target
/// logs every valid input (`CEDAR_FUZZ_LOG_DIR`) under a name that carries its attempt index, and
/// a drain thread moves them out of the tmpfs log directory into `sink` (corpus batches + attempt
/// sidecars), so that disk use stays bounded. The rep's timeline is its stats (see
/// [`snapshots_of`]); it is only a diagnostic, the time axis of the results is the probe's.
pub fn run_guided_collection_with_drain(
    fuzz_target: &str,
    rep_id: u32,
    seed: u64,
    output_dir: &Path,
    sink: crate::experiment::attempts::CorpusSink,
    signal: &crate::experiment::attempts::SignalWatcher,
    guard_secs: u64,
) -> GuidedCollection {
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
    use std::sync::Arc;

    // Keyed by APPROACH (from the approach-specific `output_dir`) AND rep: approaches
    // running the same rep in parallel MUST NOT share this drain dir, or the drain would
    // interleave both targets' logged inputs into each other's corpus (a race-split mix).
    let tag = approach_tag(output_dir);
    let log_dir = PathBuf::from(format!("/dev/shm/cedar-fuzz-{}-rep-{:02}", tag, rep_id));
    let _ = std::fs::remove_dir_all(&log_dir);
    std::fs::create_dir_all(&log_dir).ok();

    let stats_path = output_dir.join(format!("collect/_fuzz_stats_rep_{:02}.json", rep_id));
    std::fs::create_dir_all(stats_path.parent().unwrap()).ok();

    // libFuzzer's working corpus (kept over restarts), approach-keyed.
    let fuzz_work_dir = log_dir.with_file_name(format!("cedar-fuzz-corpus-{}-{:02}", tag, rep_id));

    // Preserve crash evidence: libFuzzer writes `crash-*`/`oom-*`/`timeout-*` artifacts to
    // `-artifact_prefix`, and the fuzzer's stderr (panic backtraces, libFuzzer "ERROR: ..." lines)
    // goes to a file. Both live under the approach's output dir, so the results sync ships them to
    // S3. If a run stops before its time limit, these tell why (panic or mismatch, OOM, timeout).
    let artifact_dir = output_dir.join(format!("collect/rep_{:02}_artifacts", rep_id));
    let _ = std::fs::remove_dir_all(&artifact_dir);
    std::fs::create_dir_all(&artifact_dir).ok();
    let stderr_path = output_dir.join(format!("collect/rep_{:02}_stderr.log", rep_id));

    // The disagreements that the fuzz target records (it does not stop on them) go to
    // `collect/rep_NN/violations`, next to where the unguided arms keep theirs.
    let violations_dir = output_dir.join(format!("collect/rep_{:02}/violations", rep_id));
    let _ = std::fs::remove_dir_all(&violations_dir);

    // Drain thread: move the files out of `log_dir`, in name order (= attempt order). Names
    // starting with a dot are files still being written (`guided_log::log_input` writes `.wip_*`,
    // then renames); they are left alone. A file is deleted only after it was handed to the sink.
    let max_logged = Arc::new(AtomicU64::new(0));
    let drain_dir = log_dir.clone();
    let done = Arc::new(AtomicBool::new(false));
    let (done_clone, max_clone) = (done.clone(), max_logged.clone());
    let drain_handle = std::thread::spawn(move || {
        let mut sink = sink;
        let mut count = 0u64;
        let mut bad_names = 0u64;
        loop {
            let mut found_any = false;
            if let Ok(entries) = std::fs::read_dir(&drain_dir) {
                let mut files: Vec<_> = entries
                    .filter_map(|e| e.ok())
                    .filter(|e| !e.file_name().to_string_lossy().starts_with('.'))
                    .collect();
                files.sort_by_key(|e| e.file_name());
                for entry in files {
                    let name = entry.file_name().to_string_lossy().to_string();
                    let Some(att) = crate::experiment::attempts::attempt_of_log_name(&name) else {
                        bad_names += 1;
                        eprintln!("ERROR: a logged input without an attempt index: {name} (dropped)");
                        std::fs::remove_file(entry.path()).ok();
                        continue;
                    };
                    if let Ok(bytes) = std::fs::read(entry.path()) {
                        sink.push(bytes, att, || crate::experiment::attempts::RunState {
                            attempts: att, ..Default::default()
                        });
                        max_clone.fetch_max(att, Ordering::SeqCst);
                        count += 1;
                        found_any = true;
                        std::fs::remove_file(entry.path()).ok();
                    }
                }
            }
            if done_clone.load(Ordering::Relaxed) && !found_any {
                break;
            }
            if !found_any {
                std::thread::sleep(std::time::Duration::from_millis(200));
            }
        }
        (count, sink, bad_names)
    });

    let sup = run_supervised(
        fuzz_target,
        StopRule::Attempts { signal, guard_secs, log_dir: log_dir.clone(), max_logged_attempt: max_logged.clone() },
        seed, &max_len().to_string(), &fuzz_work_dir, &stats_path, &artifact_dir, &stderr_path,
        &[
            ("CEDAR_FUZZ_LOG_DIR", log_dir.clone().into_os_string()),
            ("CEDAR_FUZZ_VIOLATION_DIR", violations_dir.clone().into_os_string()),
        ],
    );
    done.store(true, Ordering::Relaxed);
    let (drained, sink, bad_names) = drain_handle.join().expect("the drain thread panicked");
    let mut stats = sup.stats;
    let last_logged_attempt = sink.last_attempt();
    let batches = sink.batches();
    let durable = sink.finish(crate::experiment::attempts::RunState {
        attempts: stats.total_count, violations: stats.violations, violations_saved: stats.violations_saved,
        ..Default::default()
    });

    let clean_exit = sup.clean_exit && !sup.any_unclean;
    if sup.any_unclean {
        // A process that exited early was restarted (or the restarts ran out): keep the evidence.
        let artifacts: Vec<String> = std::fs::read_dir(&artifact_dir)
            .into_iter()
            .flatten()
            .filter_map(|e| e.ok())
            .map(|e| e.file_name().to_string_lossy().into_owned())
            .filter(|n| n.starts_with("crash-") || n.starts_with("oom-") || n.starts_with("timeout-"))
            .collect();
        eprintln!(
            "WARNING: collect rep {rep_id}: the fuzzer EXITED EARLY and was restarted {} time(s) \
             (exits: {:?}); {} attempts, {} valid inputs. artifacts={:?} stderr={}",
            stats.restarts, stats.exits, stats.total_count, drained, artifacts, stderr_path.display()
        );
    } else {
        let _ = std::fs::remove_dir_all(&artifact_dir);
        let _ = std::fs::remove_file(&stderr_path);
    }
    // The stats of a process that died are those of its last snapshot (at most 1 s old), while its
    // logged inputs were drained: the corpus is the truth, so the valid count follows it.
    if drained != stats.valid_count {
        eprintln!(
            "NOTE: collect rep {rep_id}: valid count {} from the stats, {drained} drained; using {drained}",
            stats.valid_count
        );
        stats.valid_count = drained;
        if let Ok(json) = serde_json::to_string(&stats) {
            let _ = std::fs::write(&stats_path, json);
        }
    }
    if stats.violations > 0 {
        eprintln!(
            "NOTE: collect rep {rep_id}: {} Rust/Lean DISAGREEMENTS recorded ({} distinct inputs saved in {}); \
             the run went on, and these inputs are not in the corpus",
            stats.violations, stats.violations_saved, violations_dir.display()
        );
    }
    let mut failure = sup.failure.clone();
    if failure.is_none() && !durable {
        failure = Some("some corpus batches could not be written".to_string());
    }
    if failure.is_none() && bad_names > 0 {
        failure = Some(format!("{bad_names} logged inputs had no attempt index"));
    }
    std::fs::remove_dir_all(&log_dir).ok();

    GuidedCollection {
        drained, stats, clean_exit, completed: sup.completed && failure.is_none(), failure,
        n_target: sup.n_target, last_logged_attempt, batches, violations_dir,
    }
}

/// Read the stats JSON written by the fuzz target macro.
fn read_fuzz_stats(path: &Path) -> Option<FuzzStats> {
    let data = std::fs::read_to_string(path).ok()?;
    serde_json::from_str(&data).ok()
}

/// Get the fuzz directory path (relative to the worktree root).
fn fuzz_dir() -> PathBuf {
    let mut dir = std::env::current_exe()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    // Walk up from target/debug/ to find the fuzz dir
    for _ in 0..5 {
        let candidate = dir.join("cedar-drt/fuzz");
        if candidate.exists() {
            return candidate;
        }
        let candidate2 = dir.join("fuzz");
        if candidate2.exists() {
            return candidate2;
        }
        dir = dir.parent().unwrap_or(&dir).to_path_buf();
    }
    PathBuf::from("../fuzz")
}
