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

//! The hybrid fuzz targets: a RANDOM phase of `HYBRID_K1` attempts (default 20000), then libFuzzer
//! proper, in one process and under one attempt counter.
//!
//! `init` is the target's `LLVMFuzzerInitialize` (`fuzz_target!(init: ..., |data| ...)`), which
//! libFuzzer calls once, before it loads the corpus directory. In it:
//!
//!   1. the random phase: random byte strings from a seeded PRNG go through the target's own body
//!      (the derived generators read their draws from the bytes, then the property check), exactly
//!      as libFuzzer's inputs would. Attempts, valid inputs (logged with their attempt index),
//!      pair counts and disagreements are counted as in any other execution. The phase ends when
//!      the attempt count (which continues over restarts, `CEDAR_FUZZ_ATTEMPT_OFFSET`) reaches
//!      K1, so a restarted process redoes only the remainder, and none if the phase was done;
//!   2. each random string's CANONICAL form (the draws that lead to its result,
//!      `normalize_from_bytes`) is written to libFuzzer's corpus directory as a seed file;
//!   3. libFuzzer then loads that directory and keeps the seeds that add coverage. Those loading
//!      executions replay inputs that were attempted already, so `guided_log::begin_exec`
//!      suppresses them (not counted, not logged). Every later execution is a normal attempt.
//!
//! The probe and the collect run this same code with the same K1 and the same seed, so the random
//! phase makes the same inputs in both; only the logging differs.

use crate::guided_log;
use crate::validation_drt::SPECIMEN_BYTES_PARAMS;
use cedar_lean_ffi::CedarLeanFfi;
use std::path::Path;

fn env_u64(key: &str, default: u64) -> u64 {
    std::env::var(key).ok().and_then(|s| s.parse().ok()).unwrap_or(default)
}

/// SplitMix64: a small seeded PRNG (the random phase must not depend on a crate's version).
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

/// A random byte string of `len_max` uniform bytes (with `HYBRID_LEN_MIN` below it: a length
/// log-uniform in `[len_min, len_max]`, which was measured and is poorer, see the README).

fn random_bytes(rng: &mut Rng, len_min: u64, len_max: u64) -> Vec<u8> {
    if len_min >= len_max {
        // A fixed length.
        let mut out = Vec::with_capacity(len_max as usize + 8);
        while (out.len() as u64) < len_max {
            out.extend_from_slice(&rng.next().to_le_bytes());
        }
        out.truncate(len_max as usize);
        return out;
    }
    let (lo, hi) = ((len_min.max(1) as f64).ln(), (len_max as f64).ln());
    let u = (rng.next() >> 11) as f64 / (1u64 << 53) as f64;
    let len = (lo + u * (hi - lo)).exp() as usize;
    let mut out = Vec::with_capacity(len + 8);
    while out.len() < len {
        out.extend_from_slice(&rng.next().to_le_bytes());
    }
    out.truncate(len);
    out
}

/// The canonical form of `data` for the byte-driven derived generators (`None` if it has none).
pub fn normalize(data: &[u8]) -> Option<Vec<u8>> {
    let (s, b, c) = SPECIMEN_BYTES_PARAMS;
    CedarLeanFfi::new().normalize_from_bytes(data, s, b, c, 0).ok()
}

/// The corpus directory libFuzzer was given: the first argument that is not a flag.
fn corpus_dir_arg() -> Option<String> {
    std::env::args().skip(1).find(|a| !a.starts_with('-'))
}

fn max_len_arg() -> u64 {
    std::env::args()
        .find_map(|a| a.strip_prefix("-max_len=").and_then(|v| v.parse().ok()))
        .unwrap_or(65536)
}

fn file_count(dir: &Path) -> u64 {
    std::fs::read_dir(dir)
        .map(|rd| rd.filter_map(|e| e.ok()).filter(|e| e.path().is_file()).count() as u64)
        .unwrap_or(0)
}

/// The target's `LLVMFuzzerInitialize`: the stats clock starts, the random phase runs (see the
/// module documentation), and libFuzzer's initial corpus load is marked as replay.
/// `body` is the target's body on one input; `normalize` gives the canonical form of a byte string.
pub fn init(body: fn(&[u8]), normalize: fn(&[u8]) -> Option<Vec<u8>>) {
    // Starts the stats clock and threads (the timeline, the stop at N) before anything else, so
    // that the time the random phase takes is on the timeline.
    guided_log::install_stats_at_exit();
    cedar_drt::logger::initialize_log();
    let k1 = env_u64("HYBRID_K1", 20000);
    let offset = guided_log::offset();
    let seed = env_u64("CEDAR_FUZZ_SEED", 1);
    // Fixed-length buffers, as long as libFuzzer's inputs can be: the generators read a draw per
    // choice, failed branches' bytes included, so a shorter buffer runs out (past its end every
    // draw reads zeros: single-environment schemas, policies without a condition).
    let len_max = env_u64("HYBRID_LEN_MAX", max_len_arg());
    let len_min = env_u64("HYBRID_LEN_MIN", len_max);
    // The probe's wall-clock length (the supervisor passes what is left of RUN_SECS): libFuzzer's
    // -max_total_time starts after this function, so the length is enforced here as well.
    if let Some(secs) = std::env::var("CEDAR_FUZZ_DEADLINE_SECS").ok().and_then(|s| s.parse().ok()) {
        guided_log::exit_after_secs(secs);
    }
    if std::env::var_os("HYBRID_BENCH").is_some() {
        bench(len_min, len_max);
    }
    let corpus = corpus_dir_arg();
    let max_len = max_len_arg();
    let t0 = std::time::Instant::now();
    let (mut execs, mut seeds_written, mut norm_fail, mut too_long) = (0u64, 0u64, 0u64, 0u64);
    let (mut slow_execs, mut slow_secs, mut slowest) = (0u64, 0f64, 0f64);

    if offset < k1 {
        guided_log::set_random_end(k1);
        // Another stream in every process (the seed differs per restart) and after every offset.
        let mut rng = Rng(seed.wrapping_mul(0xD6E8_FEB8_6659_FD93) ^ offset.wrapping_mul(0xA24B_AED4_963E_E407));
        eprintln!("HYBRID: random phase, attempts {}..={k1} (K1={k1}, seed {seed}, length {len_min}..={len_max})", offset + 1);
        while !guided_log::random_phase_spent() {
            let data = random_bytes(&mut rng, len_min, len_max);
            let tb = std::time::Instant::now();
            body(&data);
            execs += 1;
            let dt = tb.elapsed().as_secs_f64();
            if dt >= 1.0 {
                slow_execs += 1;
                slow_secs += dt;
                slowest = slowest.max(dt);
            }
            if let Some(dir) = corpus.as_deref() {
                match normalize(&data) {
                    // (The canonical form of a string the generators found nothing for is the string.)
                    Some(canon) if canon == data => norm_fail += 1,
                    Some(canon) if !canon.is_empty() && canon.len() as u64 <= max_len => {
                        let mut h = std::collections::hash_map::DefaultHasher::new();
                        std::hash::Hash::hash(&canon, &mut h);
                        let path = format!("{dir}/hy_{:016x}", std::hash::Hasher::finish(&h));
                        if !Path::new(&path).exists() && std::fs::write(&path, &canon).is_ok() {
                            seeds_written += 1;
                        }
                    }
                    Some(_) => too_long += 1,
                    None => norm_fail += 1,
                }
            }
            if execs % 2000 == 0 {
                let (t, v, _) = guided_log::counts();
                eprintln!("HYBRID: random phase {}/{k1} attempts, {v} valid, {execs} strings, {:.0}s", offset + t, t0.elapsed().as_secs_f64());
            }
        }
        guided_log::set_random_end(u64::MAX);
    } else {
        eprintln!("HYBRID: random phase already done (offset {offset} >= K1={k1}); not redone");
    }
    let (att, valid, viol) = guided_log::counts();
    let random_secs = t0.elapsed().as_secs_f64();

    // libFuzzer loads every file of the directory next: that is its initial corpus load.
    let replay = corpus.as_deref().map(|d| file_count(Path::new(d))).unwrap_or(0);
    guided_log::set_replay_left(replay);
    eprintln!(
        "HYBRID: random phase over: {att} attempts, {valid} valid, {execs} strings ({seeds_written} new seed files, \
         {norm_fail} without canonical form, {too_long} too long), {random_secs:.1}s ({slow_execs} strings took over 1 s: {slow_secs:.1}s, slowest {slowest:.1}s); libFuzzer will load {replay} corpus files"
    );
    guided_log::set_hybrid_info(serde_json::json!({
        "k1": k1, "attempt_offset": offset, "random_attempts": att, "random_valid": valid,
        "random_violations": viol, "random_strings": execs, "seeds_written": seeds_written,
        "normalize_failed": norm_fail, "seeds_too_long": too_long, "corpus_files_at_load": replay,
        "random_secs": random_secs, "slow_strings": slow_execs, "slow_secs": slow_secs, "slowest_secs": slowest, "len_max": len_max, "seed": seed,
    }));
}

/// Measurement only (`HYBRID_BENCH`): the Lean generator's time on random bytes, on their
/// normalization, and on seeds (`generate_schema_policies`), with the sizes of what they make.
fn bench(len_min: u64, len_max: u64) {
    let (s, b, c) = SPECIMEN_BYTES_PARAMS;
    let ffi = CedarLeanFfi::new();
    let n = 150u64;
    let mut rng = Rng(12345);
    let (mut tg, mut tn, mut ts, mut tgt) = (0f64, 0f64, 0f64, 0f64);
    let (mut none_b, mut none_s) = (0u64, 0u64);
    let mut norm_times: Vec<f64> = Vec::new();
    let (mut pol_b, mut pol_s, mut types_b, mut types_s, mut canon) = (0usize, 0usize, 0usize, 0usize, 0usize);
    for i in 0..n {
        let data = random_bytes(&mut rng, len_min, len_max);
        let t = std::time::Instant::now();
        let g = ffi.generate_schema_policies_from_bytes(&data, s, b, c).unwrap();
        tg += t.elapsed().as_secs_f64();
        match g {
            Some(g) => {
                pol_b += g.policies.len();
                types_b += format!("{:?}", g.schema).len();
            }
            None => none_b += 1,
        }
        let t = std::time::Instant::now();
        let _ = ffi.generate_schema_policies_from_bytes_t(&data, s, b, c, 0).unwrap();
        tgt += t.elapsed().as_secs_f64();
        let t = std::time::Instant::now();
        canon += ffi.normalize_from_bytes(&data, s, b, c, 0).map(|v| v.len()).unwrap_or(0);
        let dn = t.elapsed().as_secs_f64();
        tn += dn;
        norm_times.push(dn);
        let t = std::time::Instant::now();
        let g = ffi.generate_schema_policies(i, s, b, c).unwrap();
        ts += t.elapsed().as_secs_f64();
        match g {
            Some(g) => {
                pol_s += g.policies.len();
                types_s += format!("{:?}", g.schema).len();
            }
            None => none_s += 1,
        }
    }
    norm_times.sort_by(|a, b| a.partial_cmp(b).unwrap());
    eprintln!(
        "HYBRID_BENCH normalize ms: median {:.1} p90 {:.1} max {:.1}",
        norm_times[norm_times.len() / 2] * 1000.0, norm_times[norm_times.len() * 9 / 10] * 1000.0, norm_times[norm_times.len() - 1] * 1000.0
    );
    eprintln!(
        "HYBRID_BENCH len {len_min}..{len_max}, {n} each: bytes gen {:.1} ms (none {none_b}, policies {pol_b}, schema debug chars {types_b}), \
         generate_t(flags 0, no record) {:.1} ms, normalize {:.1} ms (canon bytes {canon}), seeded gen {:.1} ms (none {none_s}, policies {pol_s}, schema debug chars {types_s})",
        tg * 1000.0 / n as f64, tgt * 1000.0 / n as f64, tn * 1000.0 / n as f64, ts * 1000.0 / n as f64
    );
}
