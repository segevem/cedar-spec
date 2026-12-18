//! A wall-clock timeout around the derived generators' FFI call.
//!
//! A generator can, on a rare seed, run for a very long time (for example when backtracking
//! explodes). A synchronous Lean FFI call cannot be interrupted in-process, so each call runs on a
//! worker thread and is bounded by a timeout.
//!
//! On a timeout the seed is logged and the worker, which is still running, is abandoned. A fresh
//! worker is started, and generation goes on from the next seed. A rep is never aborted for a
//! timeout. The abandoned worker finishes its (bounded) computation and exits by itself; its reply
//! then fails to send, which is harmless.
//!
//! `CedarLeanFfi::new` initializes the calling thread for the Lean runtime (module initialization
//! is a global `Once`), so creating one on each worker is safe.

use std::cell::RefCell;
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::thread;
use std::time::Duration;

use cedar_lean_ffi::{CedarLeanFfi, Generated};

/// The arguments of `CedarLeanFfi::generate_schema_policies`.
#[derive(Clone, Copy, Debug)]
struct Job {
    seed: u64,
    size: u32,
    budget: u32,
    count: u32,
}

type Reply = Result<Option<Generated>, String>;

struct Inner {
    job_tx: Sender<Job>,
    reply_rx: Receiver<Reply>,
    /// Workers abandoned to a timeout so far (each still runs until its call returns).
    abandoned: usize,
}

/// A handle to `CedarLeanFfi::generate_schema_policies` with a timeout. `GENERATE_TIMEOUT_SECS`
/// sets it (default 10).
pub struct TimeoutFfi {
    inner: RefCell<Inner>,
    timeout: Duration,
}

impl TimeoutFfi {
    pub fn new() -> Self {
        let timeout_secs: f64 = std::env::var("GENERATE_TIMEOUT_SECS")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(10.0);
        let (job_tx, reply_rx) = Self::spawn_worker();
        TimeoutFfi {
            inner: RefCell::new(Inner { job_tx, reply_rx, abandoned: 0 }),
            timeout: Duration::from_secs_f64(timeout_secs),
        }
    }

    /// Start a worker thread that owns a `CedarLeanFfi` (which initializes the thread for Lean) and
    /// serves jobs until its job channel closes.
    fn spawn_worker() -> (Sender<Job>, Receiver<Reply>) {
        let (job_tx, job_rx) = mpsc::channel::<Job>();
        let (reply_tx, reply_rx) = mpsc::channel::<Reply>();
        thread::spawn(move || {
            let ffi = CedarLeanFfi::new();
            while let Ok(job) = job_rx.recv() {
                let res = ffi
                    .generate_schema_policies(job.seed, job.size, job.budget, job.count)
                    .map_err(|e| e.to_string());
                if reply_tx.send(res).is_err() {
                    break; // the handle was dropped or moved on to a new worker
                }
            }
        });
        (job_tx, reply_rx)
    }

    fn respawn(&self, inner: &mut Inner) {
        let (job_tx, reply_rx) = Self::spawn_worker();
        inner.job_tx = job_tx;
        inner.reply_rx = reply_rx;
        inner.abandoned += 1;
    }

    /// A schema and policies valid for it, from `seed`; `None` if the generators found no schema,
    /// failed, or timed out (the last is logged as `SLOW_SEED`).
    pub fn generate_schema_policies(
        &self,
        seed: u64,
        size: u32,
        budget: u32,
        count: u32,
    ) -> Option<Generated> {
        let job = Job { seed, size, budget, count };
        let mut inner = self.inner.borrow_mut();
        if inner.job_tx.send(job).is_err() {
            self.respawn(&mut inner);
            inner.job_tx.send(job).ok()?;
        }
        match inner.reply_rx.recv_timeout(self.timeout) {
            Ok(Ok(generated)) => generated,
            Ok(Err(e)) => {
                eprintln!("GENERATE_ERROR seed={seed}: {e}");
                None
            }
            Err(RecvTimeoutError::Timeout) => {
                // The seed lands in the rep's log, so the case can be reproduced.
                eprintln!(
                    "SLOW_SEED timeout={:.1}s abandoned={} job={:?}",
                    self.timeout.as_secs_f64(),
                    inner.abandoned + 1,
                    job
                );
                self.respawn(&mut inner);
                None
            }
            Err(RecvTimeoutError::Disconnected) => {
                self.respawn(&mut inner);
                None
            }
        }
    }
}

impl Default for TimeoutFfi {
    fn default() -> Self {
        Self::new()
    }
}
