/*
 * Copyright Cedar Contributors
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *      https://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

pub use libfuzzer_sys::fuzz_target;

/// Guided-collection logging for the coverage experiment. It captures EVERY input a cargo-fuzz
/// run counts as valid (not libFuzzer's minimized corpus), so that the experiment can replay the
/// whole stream through the coverage-instrumented binary.
///
/// With `CEDAR_FUZZ_LOG_DIR` set, `log_input` writes each valid input's replayable bytes (the
/// framing `[schema_len:u32-le | schema-proto | policies-proto]`, see
/// `validation_drt::encode_replayable`) to a uniquely named file in that directory. The
/// experiment's drain thread streams those files to S3 and deletes them, which keeps disk use
/// bounded. `note_attempt` and the pair counters keep the counts and a snapshot every
/// `CEDAR_FUZZ_SNAPSHOT_MS` (default 1000 ms), and write them to `CEDAR_FUZZ_STATS` (the JSON
/// that `experiment/guided.rs` reads). With neither variable set, nothing is written.
///
/// ATTEMPTS AND THE STOP AT N (the collect of the experiment). Every logged input carries the
/// index of the attempt that made it (1-based, counted over the whole rep, restarts included):
/// `CEDAR_FUZZ_ATTEMPT_OFFSET` is the number of attempts the processes before this one made, and
/// the file name is `in_<attempt:015>_<pid:08>_<n:012>.bin`, so that a name sort is attempt order
/// across restarts. With `CEDAR_FUZZ_STOP_FILE` set, a thread reads that file every 200 ms; once it
/// holds a number N, the process ends (exit status 0, stats written) right after the attempt whose
/// global index reaches N, or at once (after the attempt in progress) if it is already past N.
///
/// HYBRID TARGETS (`hybrid`, random phase then libFuzzer). A hybrid target's attempt counter is one
/// continuous count over the random phase and libFuzzer's executions. libFuzzer's initial load of
/// the corpus directory (the seeds the random phase wrote, or what an earlier process of the rep
/// left there) runs the target on inputs that were already attempted: those executions (the first
/// `replay_left` calls of `begin_exec`) are SUPPRESSED, they count and log nothing, so the attempt
/// count has no repeats and the corpus no duplicates.
///
/// What the counts mean (the same for every SymCC arm):
///   * `total_count`   - candidate inputs: one per call of `note_attempt`.
///   * `valid_count`   - inputs passed to `log_input`: for SymCC, those for which at least one
///                       (policy, request environment) pair compiled.
///   * `pairs_total`, `pairs_compiled` - (policy, request environment) pairs tried and compiled
///                       (`note_pairs`).
pub mod guided_log {
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::{Mutex, OnceLock};
    use std::time::{Duration, Instant};

    static COUNTER: AtomicU64 = AtomicU64::new(0);
    static VALID: AtomicU64 = AtomicU64::new(0);
    static TOTAL: AtomicU64 = AtomicU64::new(0);
    static PAIRS_TOTAL: AtomicU64 = AtomicU64::new(0);
    static PAIRS_COMPILED: AtomicU64 = AtomicU64::new(0);
    /// Validation targets: attempts whose schema did not convert (`no_schema`), and valid inputs
    /// the Rust strict validator accepted (`strict_valid`; the rest of the valid inputs are
    /// ill-typed).
    static NO_SCHEMA: AtomicU64 = AtomicU64::new(0);
    static STRICT_VALID: AtomicU64 = AtomicU64::new(0);
    /// Rust-vs-Lean disagreements seen (every one counted), and how many of them were saved.
    static VIOLATIONS: AtomicU64 = AtomicU64::new(0);
    static VIOLATIONS_SAVED: AtomicU64 = AtomicU64::new(0);
    static VIOLATIONS_SEEN: Mutex<Vec<u64>> = Mutex::new(Vec::new());
    /// Disagreements explained by the known "action spelling" divergence (not violations): every
    /// one counted, and how many of them were saved (`known_*` files, at most 20 distinct).
    static KNOWN_ACTION_SPELLING: AtomicU64 = AtomicU64::new(0);
    static KNOWN_SAVED: AtomicU64 = AtomicU64::new(0);
    static KNOWN_SEEN: Mutex<Vec<u64>> = Mutex::new(Vec::new());
    static START: OnceLock<Instant> = OnceLock::new();
    static SNAPS: Mutex<Vec<(u64, u64, u64)>> = Mutex::new(Vec::new());
    static SINCE_CHECK: AtomicU64 = AtomicU64::new(0);
    /// The global attempt index at which this process stops (u64::MAX: not known yet).
    static CAP: AtomicU64 = AtomicU64::new(u64::MAX);
    static OFFSET: OnceLock<u64> = OnceLock::new();
    /// Hybrid targets: the global attempt index at which the random phase ends (u64::MAX: no
    /// random phase is running), and the executions of libFuzzer's initial corpus load left.
    static RANDOM_END: AtomicU64 = AtomicU64::new(u64::MAX);
    static REPLAY_LEFT: AtomicU64 = AtomicU64::new(0);
    static REPLAYED: AtomicU64 = AtomicU64::new(0);
    static REPORTED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
    static INSTALLED: std::sync::Once = std::sync::Once::new();
    static HYBRID_INFO: Mutex<Option<serde_json::Value>> = Mutex::new(None);

    /// Hybrid: what the random phase did, kept in the stats file (key `hybrid`).
    pub fn set_hybrid_info(v: serde_json::Value) {
        if let Ok(mut h) = HYBRID_INFO.lock() {
            *h = Some(v);
        }
    }

    thread_local! {
        /// Whether the execution in progress replays an input that was already attempted (hybrid
        /// targets, libFuzzer's initial corpus load): its attempts, valid inputs, pair counts and
        /// disagreements are not counted.
        static SUPPRESS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    }

    fn suppressed() -> bool {
        SUPPRESS.with(|s| s.get())
    }

    /// Call at the start of every execution of a hybrid target, with the input's length. The first
    /// `replay_left` executions (libFuzzer's initial load of the corpus directory) are suppressed.
    /// The one execution on the EMPTY input that libFuzzer makes at start-up (to test the callback)
    /// is not a replay of anything, so it is an attempt like any other.
    pub fn begin_exec(len: usize) {
        let left = REPLAY_LEFT.load(Ordering::Relaxed);
        if left > 0 && len > 0 {
            REPLAY_LEFT.store(left - 1, Ordering::Relaxed);
            REPLAYED.fetch_add(1, Ordering::Relaxed);
            SUPPRESS.with(|s| s.set(true));
        } else if suppressed() || REPLAYED.load(Ordering::Relaxed) > 0 {
            SUPPRESS.with(|s| s.set(false));
            if !REPORTED.swap(true, Ordering::Relaxed) {
                eprintln!(
                    "HYBRID: libFuzzer's initial corpus load is over: {} executions replayed (not counted)",
                    REPLAYED.load(Ordering::Relaxed)
                );
            }
        } else {
            SUPPRESS.with(|s| s.set(false));
        }
    }

    /// Hybrid: the number of executions that libFuzzer's initial corpus load will make.
    pub fn set_replay_left(n: u64) {
        REPLAY_LEFT.store(n, Ordering::Relaxed);
    }

    /// Hybrid: the random phase ends when the global attempt count reaches `end`; `u64::MAX` for none.
    pub fn set_random_end(end: u64) {
        RANDOM_END.store(end, Ordering::Relaxed);
    }

    /// Hybrid: whether the random phase has made all its attempts (the loops over the policies of
    /// one generated schema stop at once, so that it makes exactly K1).
    pub fn random_phase_spent() -> bool {
        offset() + TOTAL.load(Ordering::Relaxed) >= RANDOM_END.load(Ordering::Relaxed)
    }

    /// The attempts, valid inputs and violations counted so far by this process.
    pub fn counts() -> (u64, u64, u64) {
        (TOTAL.load(Ordering::Relaxed), VALID.load(Ordering::Relaxed), VIOLATIONS.load(Ordering::Relaxed))
    }

    /// Seconds since the process started its stats clock.
    pub fn elapsed_secs() -> f64 {
        start().elapsed().as_secs_f64()
    }

    /// Hybrid, probe: end the process (status 0, stats written) `secs` seconds after it started
    /// its stats clock. libFuzzer's `-max_total_time` starts only after the random phase, so the
    /// probe's wall-clock length is enforced here.
    pub fn exit_after_secs(secs: u64) {
        std::thread::spawn(move || loop {
            if start().elapsed().as_secs() >= secs {
                write_stats();
                unsafe { libc::_exit(0) };
            }
            std::thread::sleep(Duration::from_millis(100));
        });
    }

    /// Attempts made by the processes of this rep before this one (`CEDAR_FUZZ_ATTEMPT_OFFSET`).
    pub fn offset() -> u64 {
        *OFFSET.get_or_init(|| env_u64("CEDAR_FUZZ_ATTEMPT_OFFSET", 0))
    }

    /// The global index of the attempt in progress (1-based): the attempts before it, plus one.
    pub fn current_attempt_index() -> u64 {
        offset() + TOTAL.load(Ordering::Relaxed) + 1
    }

    fn start() -> &'static Instant {
        START.get_or_init(Instant::now)
    }

    fn env_u64(key: &str, default: u64) -> u64 {
        std::env::var(key).ok().and_then(|s| s.parse().ok()).unwrap_or(default)
    }

    /// The number of input files waiting in the log directory. A file whose name starts with a
    /// dot is one still being written (`.wip_*`); the drain does not touch it, so neither do we
    /// count it.
    fn pending_count(dir: &str) -> usize {
        std::fs::read_dir(dir)
            .map(|rd| {
                rd.filter_map(|e| e.ok())
                    .filter(|e| !e.file_name().to_string_lossy().starts_with('.'))
                    .count()
            })
            .unwrap_or(0)
    }

    /// Record one valid input: count it and, if `CEDAR_FUZZ_LOG_DIR` is set, write its replayable
    /// bytes for the drain to stream to S3.
    ///
    /// No input is lost. If the fuzzer is faster than the drain, the backlog in the log directory
    /// (tmpfs) would grow until writes fail. So, before writing, if the backlog is above a high
    /// mark, we wait until the drain brings it below a low mark. That slows the fuzzer to the
    /// drain's speed, keeps the disk use bounded, and means the corpus has exactly as many entries
    /// as the valid count. The write itself is also retried rather than dropped. The marks come
    /// from `CEDAR_FUZZ_DRAIN_HIGH` and `CEDAR_FUZZ_DRAIN_LOW`.
    pub fn log_input(bytes: &[u8]) {
        if suppressed() {
            return;
        }
        VALID.fetch_add(1, Ordering::Relaxed);
        if let Ok(dir) = std::env::var("CEDAR_FUZZ_LOG_DIR") {
            // Check the backlog every 256 inputs. That bounds the cost of listing the directory,
            // and the backlog cannot grow by much in between.
            if SINCE_CHECK.fetch_add(1, Ordering::Relaxed) % 256 == 0 {
                let high = env_u64("CEDAR_FUZZ_DRAIN_HIGH", 8000) as usize;
                let low = env_u64("CEDAR_FUZZ_DRAIN_LOW", 2000) as usize;
                if pending_count(&dir) > high {
                    while pending_count(&dir) > low {
                        std::thread::sleep(Duration::from_millis(5));
                    }
                }
            }
            let n = COUNTER.fetch_add(1, Ordering::Relaxed);
            // Write under a dot name, then rename, so the drain never reads a half-written file.
            // The process id is in the name so that a restarted fuzzer (after a crash) does not
            // overwrite the files of the one before it.
            let pid = std::process::id();
            // The attempt index first: a name sort is attempt order, across restarts too.
            let att = current_attempt_index();
            let final_path = format!("{dir}/in_{att:015}_{pid:08}_{n:012}.bin");
            let tmp_path = format!("{dir}/.wip_{n:012}.bin");
            // Retry rather than drop (for example after a short ENOSPC). The backlog limit means
            // this almost never loops; the cap keeps a dead drain from hanging the fuzzer.
            for _ in 0..2000 {
                if std::fs::write(&tmp_path, bytes).is_ok() {
                    let _ = std::fs::rename(&tmp_path, &final_path);
                    return;
                }
                std::thread::sleep(Duration::from_millis(5));
            }
        }
    }

    /// Record a Rust-vs-Lean DISAGREEMENT (a finding) without ending the run. Every call is
    /// counted (`violations` in the stats). With `CEDAR_FUZZ_VIOLATION_DIR` set, the first
    /// `CEDAR_FUZZ_VIOLATION_MAX` (default 100) DISTINCT inputs of the process are saved there:
    /// `viol_p<pid>_<k>.{json,schema.bin,policies.bin}` plus `viol_p<pid>_<k>.replay.bin`, in the
    /// framing of the experiment's corpus (so that `cedar-drt-coverage --replay-proto` can run it).
    /// The caller must NOT pass the input to `log_input`: a violating input is kept out of the
    /// corpus, so that the coverage replay of the corpus never meets it.
    pub fn record_violation(message: &str, schema_bytes: &[u8], policies_bytes: &[u8]) {
        if suppressed() {
            return;
        }
        let n = VIOLATIONS.fetch_add(1, Ordering::Relaxed) + 1;
        let max = env_u64("CEDAR_FUZZ_VIOLATION_MAX", 100);
        save_finding("viol", n, max, &VIOLATIONS_SEEN, &VIOLATIONS_SAVED, message, schema_bytes, policies_bytes);
    }

    /// Record a disagreement that the "action spelling" check explains (Lean substitutes the
    /// `action` variable by the request's action literal before typechecking, Rust does not; Rust
    /// accepts every action-substituted variant of the policies). It is NOT a violation: it is
    /// counted apart (`known_action_spelling` in the stats), and with `CEDAR_FUZZ_VIOLATION_DIR`
    /// set the first 20 distinct inputs are saved there as `known_p<pid>_<k>.*`. As for a
    /// violation, the caller must NOT pass the input to `log_input`.
    pub fn record_known_action_spelling(message: &str, schema_bytes: &[u8], policies_bytes: &[u8]) {
        if suppressed() {
            return;
        }
        let n = KNOWN_ACTION_SPELLING.fetch_add(1, Ordering::Relaxed) + 1;
        save_finding("known", n, 20, &KNOWN_SEEN, &KNOWN_SAVED, message, schema_bytes, policies_bytes);
    }

    /// Save one finding's input as `<dir>/<prefix>_p<pid>_<k>.{json,schema.bin,policies.bin,replay.bin}`
    /// (`dir` is `CEDAR_FUZZ_VIOLATION_DIR`): only the first `max` DISTINCT inputs of the process.
    #[allow(clippy::too_many_arguments)]
    fn save_finding(
        prefix: &str,
        n: u64,
        max: u64,
        seen_list: &Mutex<Vec<u64>>,
        saved_count: &AtomicU64,
        message: &str,
        schema_bytes: &[u8],
        policies_bytes: &[u8],
    ) {
        let dir = match std::env::var("CEDAR_FUZZ_VIOLATION_DIR") {
            Ok(d) if !d.is_empty() => d,
            _ => return,
        };
        // Distinct inputs only: a deterministic disagreement recurs every few seconds.
        let mut h = std::collections::hash_map::DefaultHasher::new();
        std::hash::Hash::hash(schema_bytes, &mut h);
        std::hash::Hash::hash(policies_bytes, &mut h);
        let key = std::hash::Hasher::finish(&h);
        let k = {
            let mut seen = match seen_list.lock() {
                Ok(s) => s,
                Err(e) => e.into_inner(),
            };
            if seen.contains(&key) || seen.len() as u64 >= max {
                return;
            }
            seen.push(key);
            seen.len() - 1
        };
        saved_count.fetch_add(1, Ordering::Relaxed);
        let _ = std::fs::create_dir_all(&dir);
        let pid = std::process::id();
        let base = format!("{dir}/{prefix}_p{pid}_{k:04}");
        let mut msg = message.to_string();
        if msg.len() > 65536 {
            let mut cut = 65536;
            while !msg.is_char_boundary(cut) {
                cut -= 1;
            }
            msg.truncate(cut);
            msg.push_str("\n...[truncated]");
        }
        let doc = serde_json::json!({
            "message": msg, "pid": pid, "violation_number": n,
            "elapsed_ms": start().elapsed().as_millis() as u64,
            "target": std::env::args().next().unwrap_or_default().rsplit('/').next().unwrap_or("").to_string(),
        });
        let mut replay = Vec::with_capacity(4 + schema_bytes.len() + policies_bytes.len());
        replay.extend_from_slice(&(schema_bytes.len() as u32).to_le_bytes());
        replay.extend_from_slice(schema_bytes);
        replay.extend_from_slice(policies_bytes);
        let _ = std::fs::write(format!("{base}.schema.bin"), schema_bytes);
        let _ = std::fs::write(format!("{base}.policies.bin"), policies_bytes);
        let _ = std::fs::write(format!("{base}.replay.bin"), &replay);
        let _ = std::fs::write(format!("{base}.json"), doc.to_string());
        if k < 5 {
            eprintln!("DRT {} #{n} saved as {base}.* (the run continues)", if prefix == "viol" { "VIOLATION" } else { "KNOWN ACTION-SPELLING" });
        }
    }

    /// Count the (policy, request environment) pairs one input tried (`total`) and compiled
    /// (`compiled`).
    pub fn note_pairs(total: u64, compiled: u64) {
        if suppressed() {
            return;
        }
        PAIRS_TOTAL.fetch_add(total, Ordering::Relaxed);
        PAIRS_COMPILED.fetch_add(compiled, Ordering::Relaxed);
    }

    /// Validation targets: this attempt's schema did not convert (call before `note_attempt`).
    pub fn note_no_schema() {
        if !suppressed() {
            NO_SCHEMA.fetch_add(1, Ordering::Relaxed);
        }
    }

    /// Validation targets: the Rust strict validator accepted this attempt's policies (call before
    /// `note_attempt`).
    pub fn note_strict_valid() {
        if !suppressed() {
            STRICT_VALID.fetch_add(1, Ordering::Relaxed);
        }
    }

    /// Count one candidate input. (The snapshots are taken by the thread that
    /// `install_stats_at_exit` starts, so that the timeline has a point every interval even while
    /// one slow input is being run.)
    pub fn note_attempt() {
        let _ = start();
        if suppressed() {
            return;
        }
        let t = TOTAL.fetch_add(1, Ordering::Relaxed) + 1;
        // The stop at N: this attempt is complete (its input, if valid, is logged), so ending here
        // loses nothing. `_exit` skips libFuzzer's at-exit hook (which would call an exit inside
        // the callback a crash); the stats are written first.
        if offset() + t >= CAP.load(Ordering::Relaxed) {
            write_stats();
            unsafe { libc::_exit(0) };
        }
    }

    /// Write `CEDAR_FUZZ_STATS` (if set): the JSON that `experiment/guided.rs` reads.
    pub fn write_stats() {
        let Ok(path) = std::env::var("CEDAR_FUZZ_STATS") else {
            return;
        };
        let (v, t) = (VALID.load(Ordering::Relaxed), TOTAL.load(Ordering::Relaxed));
        let el = start().elapsed().as_millis() as u64;
        let snaps = SNAPS.lock().map(|s| s.clone()).unwrap_or_default();
        let stats = serde_json::json!({
            "valid_count": v, "total_count": t, "elapsed_ms": el, "snapshots": snaps,
            "pairs_total": PAIRS_TOTAL.load(Ordering::Relaxed),
            "pairs_compiled": PAIRS_COMPILED.load(Ordering::Relaxed),
            "no_schema": NO_SCHEMA.load(Ordering::Relaxed),
            "strict_valid": STRICT_VALID.load(Ordering::Relaxed),
            "violations": VIOLATIONS.load(Ordering::Relaxed),
            "violations_saved": VIOLATIONS_SAVED.load(Ordering::Relaxed),
            "known_action_spelling": KNOWN_ACTION_SPELLING.load(Ordering::Relaxed),
            "known_action_spelling_saved": KNOWN_SAVED.load(Ordering::Relaxed),
            "hybrid": HYBRID_INFO.lock().ok().and_then(|h| h.clone()),
        });
        let tmp = format!("{path}.tmp");
        if std::fs::write(&tmp, stats.to_string()).is_ok() {
            let _ = std::fs::rename(&tmp, &path);
        }
    }

    /// Call this once at start-up. It registers an `atexit` hook that writes the final stats, and,
    /// if `CEDAR_FUZZ_STATS` is set, starts a thread that takes a snapshot (elapsed ms, valid,
    /// total) every `CEDAR_FUZZ_SNAPSHOT_MS` (default 1000; 0 for none) and rewrites the stats
    /// file. The timeline therefore has at least one point per interval, the same for every arm,
    /// however long a single input takes.
    pub fn install_stats_at_exit() {
        INSTALLED.call_once(install_stats_at_exit_once);
    }

    fn install_stats_at_exit_once() {
        extern "C" fn flush() {
            write_stats();
        }
        unsafe {
            libc::atexit(flush);
        }
        if let Ok(stop_file) = std::env::var("CEDAR_FUZZ_STOP_FILE") {
            let _ = offset();
            std::thread::spawn(move || loop {
                if let Ok(txt) = std::fs::read_to_string(&stop_file) {
                    if let Ok(n) = txt.trim().parse::<u64>() {
                        CAP.store(n, Ordering::Relaxed);
                        return;
                    }
                }
                std::thread::sleep(Duration::from_millis(200));
            });
        }
        let snap_ms = env_u64("CEDAR_FUZZ_SNAPSHOT_MS", 1000);
        if snap_ms > 0 && std::env::var_os("CEDAR_FUZZ_STATS").is_some() {
            let _ = start();
            std::thread::spawn(move || loop {
                std::thread::sleep(Duration::from_millis(snap_ms));
                let el = start().elapsed().as_millis() as u64;
                let (v, t) = (VALID.load(Ordering::Relaxed), TOTAL.load(Ordering::Relaxed));
                if let Ok(mut s) = SNAPS.lock() {
                    s.push((el, v, t));
                }
                write_stats();
            });
        }
    }
}

pub mod abac;
pub mod arbitrary_json;
pub mod entity_graph;
#[cfg(feature = "specimen-gen")]
pub mod hybrid;
pub mod partial_schema;
pub mod props;
pub mod proto_gen;
pub mod pst_equiv;
pub mod pst_gen;
pub mod roundtrip_entities;
pub mod schema_link;
pub mod schemas;
pub mod symcc;
pub mod tpe;
pub mod validation_drt;
