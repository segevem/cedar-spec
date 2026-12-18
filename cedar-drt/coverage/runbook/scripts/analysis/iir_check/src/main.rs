//! Count isInRange calls (and their arities) in the derived generator's output.
//! Usage: iir_check <seed|bytes> <size> <attempts> <start_seed> [timeout_secs]
use cedar_lean_ffi::{CedarLeanFfi, Generated};
use cedar_policy::{ValidationMode, Validator};
use serde_json::Value;
use std::collections::BTreeMap;
use std::sync::mpsc::{self, RecvTimeoutError};
use std::thread;
use std::time::{Duration, Instant};

#[derive(Clone, Copy)]
struct Job {
    seed: u64,
    size: u32,
    bytes: bool,
}

fn xorshift(s: &mut u64) -> u64 {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    *s
}

fn spawn() -> (mpsc::Sender<Job>, mpsc::Receiver<Result<Option<Generated>, String>>) {
    let (jtx, jrx) = mpsc::channel::<Job>();
    let (rtx, rrx) = mpsc::channel();
    thread::spawn(move || {
        let ffi = CedarLeanFfi::new();
        while let Ok(j) = jrx.recv() {
            let r = if j.bytes {
                let mut st = j.seed.wrapping_mul(0x9E3779B97F4A7C15) | 1;
                let mut buf = vec![0u8; 65536];
                for c in buf.chunks_mut(8) {
                    let v = xorshift(&mut st).to_le_bytes();
                    c.copy_from_slice(&v[..c.len()]);
                }
                ffi.generate_schema_policies_from_bytes(&buf, j.size, 8, 4)
            } else {
                ffi.generate_schema_policies(j.seed, j.size, 8, 4)
            };
            if rtx.send(r.map_err(|e| e.to_string())).is_err() {
                break;
            }
        }
    });
    (jtx, rrx)
}

#[derive(Default)]
struct Counts {
    ext: BTreeMap<String, u64>,        // ext fn name -> calls
    iir_arity: BTreeMap<usize, u64>,   // total args (incl. receiver) -> calls
    iir_shaped: BTreeMap<usize, u64>,  // same, only calls whose args all look ipaddr-typed
    pol_with: BTreeMap<String, u64>,   // ext fn name -> policies containing it
}

fn walk(v: &Value, c: &mut Counts, seen: &mut std::collections::BTreeSet<String>) {
    match v {
        Value::Object(m) => {
            for (k, x) in m {
                let is_ext = matches!(
                    k.as_str(),
                    "ip" | "isInRange" | "isIpv4" | "isIpv6" | "isLoopback" | "isMulticast"
                        | "decimal" | "lessThan" | "lessThanOrEqual" | "greaterThan"
                        | "greaterThanOrEqual" | "datetime" | "duration" | "offset"
                        | "durationSince" | "toDate" | "toTime" | "toMilliseconds" | "toSeconds"
                        | "toMinutes" | "toHours" | "toDays"
                );
                if is_ext {
                    if let Value::Array(a) = x {
                        *c.ext.entry(k.clone()).or_default() += 1;
                        seen.insert(k.clone());
                        if k == "isInRange" {
                            *c.iir_arity.entry(a.len()).or_default() += 1;
                            // Plausibly ipaddr-typed argument shapes; anything else means the call
                            // is in dead (unchecked) code, from the dead-operand generator.
                            let ipish = |e: &Value| match e {
                                Value::Object(o) if o.len() == 1 => matches!(
                                    o.keys().next().unwrap().as_str(),
                                    "ip" | "if-then-else" | "." | "getTag" | "Var"
                                ),
                                _ => false,
                            };
                            let shaped = a.len() >= 2 && a.iter().all(ipish);
                            if shaped {
                                *c.iir_shaped.entry(a.len()).or_default() += 1;
                            }
                            println!("IIR_CALL arity={} shaped={} {}", a.len(), shaped, v);
                        }
                    }
                }
                walk(x, c, seen);
            }
        }
        Value::Array(a) => a.iter().for_each(|x| walk(x, c, seen)),
        _ => {}
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let bytes = a[1] == "bytes";
    let size: u32 = a[2].parse().unwrap();
    let attempts: u64 = a[3].parse().unwrap();
    let start: u64 = a[4].parse().unwrap();
    let to = Duration::from_secs_f64(a.get(5).map(|s| s.parse().unwrap()).unwrap_or(10.0));
    let (mut jtx, mut rrx) = spawn();
    let mut c = Counts::default();
    let (mut schemas, mut pols, mut valid, mut undec, mut timeouts, mut errs) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    let mut undec_iir = 0u64;
    let mut examples: Vec<String> = Vec::new();
    let t0 = Instant::now();
    for i in 0..attempts {
        let job = Job { seed: start + i, size, bytes };
        jtx.send(job).unwrap();
        let g = match rrx.recv_timeout(to) {
            Ok(Ok(g)) => g,
            Ok(Err(e)) => {
                errs += 1;
                if errs < 5 { eprintln!("ERR seed={} {e}", start + i); }
                None
            }
            Err(RecvTimeoutError::Timeout) | Err(RecvTimeoutError::Disconnected) => {
                timeouts += 1;
                eprintln!("TIMEOUT seed={}", start + i);
                let (a, b) = spawn();
                jtx = a;
                rrx = b;
                None
            }
        };
        let Some(g) = g else { continue };
        schemas += 1;
        undec += g.undecodable.len() as u64;
        for u in &g.undecodable {
            if u.contains("isInRange") { undec_iir += 1; }
        }
        let validator = Validator::new(g.schema.clone());
        for ps in &g.policies {
            for p in ps.policies() {
                pols += 1;
                let a1_before = c.iir_arity.get(&1).copied().unwrap_or(0);
                let mut seen = Default::default();
                if let Ok(j) = p.to_json() {
                    walk(&j, &mut c, &mut seen);
                } else {
                    errs += 1;
                }
                for k in &seen {
                    *c.pol_with.entry(k.clone()).or_default() += 1;
                }
                if seen.contains("isInRange") && c.iir_arity.get(&1).copied().unwrap_or(0) > a1_before { println!("ARITY1 POLICY: {}", p.to_string().replace('\n', " ")); }
                if seen.contains("isInRange") && examples.len() < 10 {
                    examples.push(p.to_string());
                }
            }
            if validator.validate(ps, ValidationMode::Strict).validation_passed() {
                valid += 1;
            }
        }
        if (i + 1) % 5000 == 0 {
            eprintln!("progress {} / {} in {:.0}s", i + 1, attempts, t0.elapsed().as_secs_f64());
        }
    }
    println!(
        "mode={} size={} attempts={} schemas={} policies={} rust_valid={} undecodable={} undecodable_mentioning_isInRange={} timeouts={} errs={} secs={:.0}",
        a[1], size, attempts, schemas, pols, valid, undec, undec_iir, timeouts, errs, t0.elapsed().as_secs_f64()
    );
    println!("ext_calls={:?}", c.ext);
    println!("policies_containing={:?}", c.pol_with);
    println!("isInRange_by_total_args(incl_receiver)={:?}", c.iir_arity);
    println!("isInRange_shaped_by_total_args={:?}", c.iir_shaped);
    for e in examples {
        println!("EXAMPLE: {}", e.replace('\n', " "));
    }
}
