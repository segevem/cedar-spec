//! The attempt-based stop of the collect, and what goes with it.
//!
//! The COLLECT of a rep is not limited by a preset duration. It runs until it has made as many
//! ATTEMPTS (inputs tried, discards included) as the PROBE of the same arm and rep made in its full
//! `RUN_SECS`. The probe publishes that number when, and only when, it completed its run cleanly
//! (`probe_final_rep_NN.json`, [`write_probe_final`]). The collect polls for it ([`SignalWatcher`],
//! a local file or an S3 object), keeps running until it arrives, then stops at N attempts (at once
//! if it is already past N).
//!
//! Every logged input carries the index of the attempt that made it: the corpus is written by a
//! [`CorpusSink`] as batches of 1000 inputs (`corpus/batch_NNNNNN.bin`), each with a sidecar of one
//! u64-le attempt index per input (`attempts/batch_NNNNNN.bin`), and one line per durable batch in
//! `collect/rep_NN/attempt_index.jsonl` (batch, inputs, first and last attempt index, the run's
//! counters at that point). The coverage phase cuts the corpus at attempt index <= N from these
//! (`corpus_cut.py`), and maps an input to the probe's seconds through its attempt index.
//!
//! The index lines are also the checkpoints from which a crashed unguided collect resumes: a line
//! is written only once its batch is durable (written locally, or uploaded), so a resumed run
//! continues from the last line, with its counters, and rewrites any later batch.

use std::collections::BTreeMap;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use serde::{Deserialize, Serialize};

/// Inputs per corpus batch (local and S3 alike).
pub const BATCH_INPUTS: usize = 1000;

/// The completion record of a probe: written only when the probe ran its full duration and
/// finished cleanly. Its `attempts` is the collect's N.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProbeFinal {
    pub arm: String,
    pub rep: u32,
    /// Inputs tried in the timed window, discards included (guided: one per execution of the fuzz
    /// target, `guided_log::note_attempt`; unguided: one per generation attempt).
    pub attempts: u64,
    pub valid: u64,
    pub violations: u64,
    pub elapsed_secs: f64,
    pub restarts: u64,
    pub run_secs: u64,
    pub generator: String,
    pub target: String,
}

fn write_atomic(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    if let Some(d) = path.parent() {
        std::fs::create_dir_all(d)?;
    }
    let tmp = path.with_extension("tmp");
    std::fs::write(&tmp, bytes)?;
    std::fs::rename(&tmp, path)
}

/// The arm's name: the last component of its output directory.
pub fn arm_of(output_dir: &Path) -> String {
    output_dir.file_name().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default()
}

pub fn probe_final_path(output_dir: &Path, rep: u32) -> PathBuf {
    output_dir.join(format!("throughput/probe_final_rep_{rep:02}.json"))
}
pub fn collect_done_path(output_dir: &Path, rep: u32) -> PathBuf {
    output_dir.join(format!("throughput/collect_done_rep_{rep:02}.json"))
}
pub fn collect_invalid_path(output_dir: &Path, rep: u32) -> PathBuf {
    output_dir.join(format!("throughput/collect_invalid_rep_{rep:02}.json"))
}
pub fn index_path(output_dir: &Path, rep: u32) -> PathBuf {
    output_dir.join(format!("collect/rep_{rep:02}/attempt_index.jsonl"))
}

/// Publish the probe's completion record (atomically: the file exists only complete).
pub fn write_probe_final(output_dir: &Path, pf: &ProbeFinal) {
    let p = probe_final_path(output_dir, pf.rep);
    write_atomic(&p, serde_json::to_string_pretty(pf).unwrap().as_bytes())
        .unwrap_or_else(|e| panic!("cannot write {}: {e}", p.display()));
    eprintln!("probe rep {}: COMPLETED, published {} (N = {} attempts)", pf.rep, p.display(), pf.attempts);
}

/// A collect that could not complete: why (the rep is INVALID).
pub fn write_collect_invalid(output_dir: &Path, rep: u32, reason: &str, extra: serde_json::Value) {
    let mut doc = serde_json::json!({"arm": arm_of(output_dir), "rep": rep, "reason": reason});
    if let (Some(d), Some(e)) = (doc.as_object_mut(), extra.as_object()) {
        for (k, v) in e {
            d.insert(k.clone(), v.clone());
        }
    }
    let _ = write_atomic(&collect_invalid_path(output_dir, rep), doc.to_string().as_bytes());
    eprintln!("collect rep {rep}: INVALID: {reason}");
}

/// The completion marker of a collect (attempts >= N, every batch durable).
pub fn write_collect_done(output_dir: &Path, rep: u32, doc: serde_json::Value) {
    let _ = std::fs::remove_file(collect_invalid_path(output_dir, rep));
    write_atomic(&collect_done_path(output_dir, rep), serde_json::to_string_pretty(&doc).unwrap().as_bytes())
        .expect("cannot write the collect_done marker");
}

/// The wall-clock failure guard of a collect (`COLLECT_GUARD_SECS`, default 4 x `RUN_SECS`). Not a
/// stopping rule: a collect that hits it is INVALID.
pub fn guard_secs(run_secs: u64) -> u64 {
    std::env::var("COLLECT_GUARD_SECS").ok().and_then(|s| s.parse().ok()).filter(|&n| n > 0)
        .unwrap_or(4 * run_secs.max(1))
}

// ------------------------------------------------------------------------------------------------
// The signal
// ------------------------------------------------------------------------------------------------

/// Where the probe's completion record of this (arm, rep) is: a local file or `s3://bucket/key`.
#[derive(Debug, Clone)]
pub enum SignalLoc {
    Local(PathBuf),
    S3 { bucket: String, key: String },
}

impl SignalLoc {
    pub fn parse(s: &str) -> Self {
        if let Some(rest) = s.strip_prefix("s3://") {
            let (bucket, key) = rest.split_once('/').expect("--probe-final s3://BUCKET/KEY");
            SignalLoc::S3 { bucket: bucket.to_string(), key: key.to_string() }
        } else {
            SignalLoc::Local(PathBuf::from(s))
        }
    }
    /// The file next to this one called `name` (the probe's timeline is next to its record).
    pub fn sibling(&self, name: &str) -> Self {
        match self {
            SignalLoc::Local(p) => SignalLoc::Local(p.with_file_name(name)),
            SignalLoc::S3 { bucket, key } => {
                let dir = key.rsplit_once('/').map(|(d, _)| d).unwrap_or("");
                SignalLoc::S3 { bucket: bucket.clone(), key: format!("{dir}/{name}") }
            }
        }
    }
    pub fn describe(&self) -> String {
        match self {
            SignalLoc::Local(p) => p.display().to_string(),
            SignalLoc::S3 { bucket, key } => format!("s3://{bucket}/{key}"),
        }
    }
    /// The object's bytes, or None if it does not exist (yet) or cannot be read now.
    fn fetch(&self, rt: &mut Option<RuntimeAndClient>) -> Option<Vec<u8>> {
        match self {
            SignalLoc::Local(p) => std::fs::read(p).ok(),
            SignalLoc::S3 { bucket, key } => {
                #[cfg(feature = "s3")]
                {
                    let rc = rt.get_or_insert_with(RuntimeAndClient::new);
                    rc.get(bucket, key)
                }
                #[cfg(not(feature = "s3"))]
                {
                    let _ = (rt, bucket, key);
                    panic!("an s3:// probe signal needs the s3 feature");
                }
            }
        }
    }
}

#[cfg(feature = "s3")]
struct RuntimeAndClient {
    rt: tokio::runtime::Runtime,
    client: aws_sdk_s3::Client,
    errors: u64,
}
#[cfg(feature = "s3")]
impl RuntimeAndClient {
    fn new() -> Self {
        let rt = tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap();
        let client = rt.block_on(crate::experiment::s3::make_client());
        Self { rt, client, errors: 0 }
    }
    fn get(&mut self, bucket: &str, key: &str) -> Option<Vec<u8>> {
        match self.rt.block_on(crate::experiment::s3::get_object_opt(&self.client, bucket, key)) {
            Ok(v) => v,
            Err(e) => {
                self.errors += 1;
                if self.errors <= 5 || self.errors % 100 == 0 {
                    eprintln!("WARNING: reading the probe signal s3://{bucket}/{key} failed ({} times): {e}", self.errors);
                }
                None
            }
        }
    }
}
#[cfg(not(feature = "s3"))]
struct RuntimeAndClient;

/// What the watcher found.
#[derive(Debug, Clone)]
pub struct Signal {
    pub probe: ProbeFinal,
    /// Seconds after the watcher started at which the record was read.
    pub arrived_secs: f64,
    pub source: String,
}

/// Polls for the probe's completion record of one rep, every `interval` (default 5 s,
/// `PROBE_POLL_SECS`). When it is there AND the probe's timeline next to it is too, both are copied
/// into `copy_to` (the collect's own `throughput/` directory, unless it is the same place), and
/// [`SignalWatcher::n`] returns the probe's attempt count from then on.
pub struct SignalWatcher {
    n: Arc<AtomicU64>,
    sig: Arc<Mutex<Option<Signal>>>,
}

impl SignalWatcher {
    pub fn spawn(loc: SignalLoc, rep: u32, copy_to: PathBuf, expect_arm: String) -> Self {
        let n = Arc::new(AtomicU64::new(u64::MAX));
        let sig: Arc<Mutex<Option<Signal>>> = Arc::new(Mutex::new(None));
        let interval = std::env::var("PROBE_POLL_SECS").ok().and_then(|s| s.parse::<f64>().ok())
            .filter(|&s| s > 0.0).unwrap_or(5.0);
        let (n2, sig2) = (n.clone(), sig.clone());
        std::thread::spawn(move || {
            let t0 = Instant::now();
            let mut rt: Option<RuntimeAndClient> = None;
            let timeline = format!("rep_{rep:02}.json");
            let fstats = format!("_fuzz_stats_rep_{rep:02}.json");
            let final_name = format!("probe_final_rep_{rep:02}.json");
            eprintln!("collect rep {rep}: waiting for the probe's signal at {} (every {interval}s)", loc.describe());
            loop {
                if let Some(bytes) = loc.fetch(&mut rt) {
                    match serde_json::from_slice::<ProbeFinal>(&bytes) {
                        Ok(pf) if pf.rep == rep && (expect_arm.is_empty() || pf.arm == expect_arm) => {
                            // The timeline is published before the record; still, insist on it.
                            if let Some(tl) = loc.sibling(&timeline).fetch(&mut rt) {
                                let local_same = matches!(&loc, SignalLoc::Local(p) if p.parent() == Some(copy_to.as_path()));
                                if !local_same {
                                    let _ = write_atomic(&copy_to.join(&timeline), &tl);
                                    if let Some(fs) = loc.sibling(&fstats).fetch(&mut rt) {
                                        let _ = write_atomic(&copy_to.join(&fstats), &fs);
                                    }
                                    let _ = write_atomic(&copy_to.join(&final_name), &bytes);
                                }
                                let s = Signal { probe: pf.clone(), arrived_secs: t0.elapsed().as_secs_f64(), source: loc.describe() };
                                eprintln!("collect rep {rep}: probe signal arrived after {:.1}s: N = {} attempts", s.arrived_secs, pf.attempts);
                                *sig2.lock().unwrap() = Some(s);
                                n2.store(pf.attempts, Ordering::SeqCst);
                                return;
                            }
                        }
                        Ok(pf) => panic!("the probe signal at {} is for {} rep {}, not {expect_arm} rep {rep}", loc.describe(), pf.arm, pf.rep),
                        Err(e) => eprintln!("WARNING: unreadable probe signal at {}: {e}", loc.describe()),
                    }
                }
                std::thread::sleep(Duration::from_secs_f64(interval));
            }
        });
        Self { n, sig }
    }
    /// The collect's N, once the probe's record has arrived.
    pub fn n(&self) -> Option<u64> {
        match self.n.load(Ordering::SeqCst) {
            u64::MAX => None,
            v => Some(v),
        }
    }
    pub fn n_atomic(&self) -> Arc<AtomicU64> {
        self.n.clone()
    }
    pub fn signal(&self) -> Option<Signal> {
        self.sig.lock().unwrap().clone()
    }
}

// ------------------------------------------------------------------------------------------------
// The corpus sink
// ------------------------------------------------------------------------------------------------

/// The run's state at a durable batch boundary (a checkpoint).
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct RunState {
    /// Attempts made up to and including the last input of the batch.
    pub attempts: u64,
    pub violations: u64,
    pub violations_saved: u64,
    #[serde(default)]
    pub counters: BTreeMap<String, u64>,
}

/// One line of `attempt_index.jsonl`: a batch that is durable.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct IndexLine {
    pub batch: u64,
    /// Inputs in this batch.
    pub n: u64,
    /// Inputs in batches 0..=batch.
    pub inputs_total: u64,
    pub first_attempt: u64,
    pub last_attempt: u64,
    pub state: RunState,
}

/// Read the durable prefix of an index file: consecutive batches from 0, every batch but the last
/// full. A torn or out-of-order line ends the prefix.
pub fn read_index(path: &Path) -> Vec<IndexLine> {
    let Ok(txt) = std::fs::read_to_string(path) else { return Vec::new() };
    let mut out: Vec<IndexLine> = Vec::new();
    for line in txt.lines() {
        let Ok(l) = serde_json::from_str::<IndexLine>(line) else { break };
        if l.batch != out.len() as u64 {
            break;
        }
        if let Some(prev) = out.last() {
            if prev.n != BATCH_INPUTS as u64 || l.first_attempt < prev.last_attempt {
                break;
            }
        }
        out.push(l);
    }
    out
}

pub enum SinkBackend {
    /// `<rep_dir>/corpus/batch_*.bin`, `<rep_dir>/attempts/batch_*.bin`
    Local(PathBuf),
    /// `<prefix>/corpus/batch_*.bin`, `<prefix>/attempts/batch_*.bin` (prefix = `<root>/<arm>/rep_NN`)
    #[cfg(feature = "s3")]
    S3 { bucket: String, prefix: String },
}

enum SinkMsg {
    Batch { k: u64, corpus: Vec<u8>, attempts: Vec<u8>, line: String },
    Shutdown,
}

/// Writes the corpus in batches with their attempt sidecars, and the index lines once durable.
pub struct CorpusSink {
    buf: Vec<Vec<u8>>,
    att: Vec<u64>,
    batch_count: u64,
    inputs: u64,
    last_attempt: u64,
    index: PathBuf,
    local: Option<PathBuf>,
    tx: Option<std::sync::mpsc::SyncSender<SinkMsg>>,
    handle: Option<std::thread::JoinHandle<bool>>,
}

fn append_line(index: &Path, line: &str) {
    let mut f = std::fs::OpenOptions::new().create(true).append(true).open(index)
        .unwrap_or_else(|e| panic!("cannot open {}: {e}", index.display()));
    f.write_all(line.as_bytes()).and_then(|_| f.write_all(b"\n")).and_then(|_| f.sync_data())
        .unwrap_or_else(|e| panic!("cannot append to {}: {e}", index.display()));
}

/// `[u32-le len | payload]` per input (the format of `s3::decode_batch` and the replay).
pub fn encode_batch(inputs: &[Vec<u8>]) -> Vec<u8> {
    let mut buf = Vec::with_capacity(inputs.iter().map(|i| 4 + i.len()).sum());
    for i in inputs {
        buf.extend_from_slice(&(i.len() as u32).to_le_bytes());
        buf.extend_from_slice(i);
    }
    buf
}

fn encode_u64s(v: &[u64]) -> Vec<u8> {
    v.iter().flat_map(|a| a.to_le_bytes()).collect()
}

impl CorpusSink {
    /// Open the sink of a rep. With `resume`, the durable prefix of the index is kept (the file is
    /// rewritten to exactly that prefix) and the sink continues after it; the last line is returned
    /// (the checkpoint to resume from). Without it, the index is started afresh.
    pub fn open(backend: SinkBackend, index: PathBuf, resume: bool) -> (Self, Option<IndexLine>) {
        if let Some(d) = index.parent() {
            std::fs::create_dir_all(d).ok();
        }
        let lines = if resume { read_index(&index) } else { Vec::new() };
        let body: String = lines.iter().map(|l| serde_json::to_string(l).unwrap() + "\n").collect();
        write_atomic(&index, body.as_bytes()).expect("cannot write the attempt index");
        let last = lines.last().cloned();
        let (batch_count, inputs, last_attempt) =
            last.as_ref().map(|l| (l.batch + 1, l.inputs_total, l.last_attempt)).unwrap_or((0, 0, 0));
        let mut sink = CorpusSink {
            buf: Vec::with_capacity(BATCH_INPUTS), att: Vec::with_capacity(BATCH_INPUTS), batch_count, inputs,
            last_attempt, index: index.clone(), local: None, tx: None, handle: None,
        };
        match backend {
            SinkBackend::Local(dir) => {
                std::fs::create_dir_all(dir.join("corpus")).ok();
                std::fs::create_dir_all(dir.join("attempts")).ok();
                // A batch past the durable prefix (written, but its line was not) is stale.
                for sub in ["corpus", "attempts"] {
                    if let Ok(rd) = std::fs::read_dir(dir.join(sub)) {
                        for e in rd.filter_map(|e| e.ok()) {
                            let name = e.file_name().to_string_lossy().into_owned();
                            let k = name.strip_prefix("batch_").and_then(|s| s.strip_suffix(".bin"))
                                .and_then(|s| s.parse::<u64>().ok());
                            if k.map(|k| k >= batch_count).unwrap_or(true) {
                                let _ = std::fs::remove_file(e.path());
                            }
                        }
                    }
                }
                sink.local = Some(dir);
            }
            #[cfg(feature = "s3")]
            SinkBackend::S3 { bucket, prefix } => {
                // In order, one at a time: a line is appended only after its batch and its sidecar
                // are uploaded, and after a permanent failure nothing more is (the index stays a
                // prefix, and the rep will fail its gate).
                let (tx, rx) = std::sync::mpsc::sync_channel::<SinkMsg>(64);
                let idx = index.clone();
                sink.handle = Some(std::thread::spawn(move || {
                    let rt = tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap();
                    rt.block_on(async {
                        let client = crate::experiment::s3::make_client().await;
                        let mut ok = true;
                        while let Ok(SinkMsg::Batch { k, corpus, attempts, line }) = rx.recv() {
                            if !ok {
                                continue;
                            }
                            let ck = format!("{prefix}/corpus/batch_{k:06}.bin");
                            let ak = format!("{prefix}/attempts/batch_{k:06}.bin");
                            let r1 = crate::experiment::s3::put_with_retry(&client, &bucket, &ck, corpus).await;
                            let r2 = match r1 { Ok(()) => crate::experiment::s3::put_with_retry(&client, &bucket, &ak, attempts).await, Err(e) => Err(e) };
                            match r2 {
                                Ok(()) => append_line(&idx, &line),
                                Err(e) => {
                                    eprintln!("FATAL: S3 PUT permanently failed for batch {k}: {e}; the rep's corpus is incomplete");
                                    ok = false;
                                }
                            }
                        }
                        ok
                    })
                }));
                sink.tx = Some(tx);
            }
        }
        (sink, last)
    }

    pub fn inputs(&self) -> u64 {
        self.inputs
    }
    pub fn batches(&self) -> u64 {
        self.batch_count + if self.buf.is_empty() { 0 } else { 1 }
    }
    pub fn last_attempt(&self) -> u64 {
        self.last_attempt
    }

    /// Add an input made at attempt `attempt` (non-decreasing). `state` gives the checkpoint state
    /// if this input closes a batch.
    pub fn push(&mut self, bytes: Vec<u8>, attempt: u64, state: impl FnOnce() -> RunState) {
        assert!(attempt >= self.last_attempt, "attempt indexes must not go back ({attempt} after {})", self.last_attempt);
        self.buf.push(bytes);
        self.att.push(attempt);
        self.inputs += 1;
        self.last_attempt = attempt;
        if self.buf.len() >= BATCH_INPUTS {
            let s = state();
            self.flush(s);
        }
    }

    fn flush(&mut self, mut state: RunState) {
        if self.buf.is_empty() {
            return;
        }
        let k = self.batch_count;
        self.batch_count += 1;
        state.attempts = state.attempts.max(*self.att.last().unwrap());
        let line = IndexLine {
            batch: k, n: self.buf.len() as u64, inputs_total: self.inputs, first_attempt: self.att[0],
            last_attempt: *self.att.last().unwrap(), state,
        };
        let line = serde_json::to_string(&line).unwrap();
        let corpus = encode_batch(&self.buf);
        let attempts = encode_u64s(&self.att);
        self.buf.clear();
        self.att.clear();
        if let Some(dir) = &self.local {
            write_atomic(&dir.join(format!("corpus/batch_{k:06}.bin")), &corpus).expect("write a corpus batch");
            write_atomic(&dir.join(format!("attempts/batch_{k:06}.bin")), &attempts).expect("write an attempts sidecar");
            append_line(&self.index, &line);
        } else if let Some(tx) = &self.tx {
            tx.send(SinkMsg::Batch { k, corpus, attempts, line }).expect("the corpus upload thread died");
        }
    }

    /// Flush the last (partial) batch and wait until everything is durable. Returns whether every
    /// batch was written.
    pub fn finish(mut self, state: RunState) -> bool {
        self.flush(state);
        if let Some(tx) = self.tx.take() {
            let _ = tx.send(SinkMsg::Shutdown);
        }
        self.handle.take().map(|h| h.join().unwrap_or(false)).unwrap_or(true)
    }
}

impl Drop for CorpusSink {
    fn drop(&mut self) {
        if let Some(tx) = self.tx.take() {
            let _ = tx.send(SinkMsg::Shutdown);
        }
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

/// The sink of a rep's collect: local (`<output_dir>/collect/rep_NN/`) or S3 (`<s3_prefix>/rep_NN/`).
pub fn sink_backend(output_dir: &Path, rep: u32, s3: Option<(String, String)>) -> SinkBackend {
    match s3 {
        #[cfg(feature = "s3")]
        Some((bucket, prefix)) => SinkBackend::S3 { bucket, prefix: format!("{prefix}/rep_{rep:02}") },
        #[cfg(not(feature = "s3"))]
        Some(_) => panic!("an S3 corpus needs the s3 feature"),
        None => SinkBackend::Local(output_dir.join(format!("collect/rep_{rep:02}"))),
    }
}

/// The attempt index in a guided log file name (`in_<attempt:015>_<pid>_<n>.bin`).
pub fn attempt_of_log_name(name: &str) -> Option<u64> {
    name.strip_prefix("in_")?.split('_').next()?.parse().ok()
}
