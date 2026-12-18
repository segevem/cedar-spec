//! Reproduce a validation-drt-specimen artifact (the fuzzer's input is the generators' seed) and try
//! edited policies against the same schema. Usage:
//!   repro_val <artifact>                    print the generated policy sets and the verdict on each
//!   repro_val <artifact> <variants-file>    also try each variant (policy text, blocks separated by a line `----`)
#[cfg(feature = "specimen-gen")]
fn main() {
    use cedar_drt::tests::run_val_test_checked_reporting;
    use cedar_lean_ffi::CedarLeanFfi;
    use cedar_policy::{PolicySet, ValidationMode, Validator};
    let args: Vec<String> = std::env::args().collect();
    let bytes = std::fs::read(&args[1]).unwrap();
    let mut b = [0u8; 8];
    b[..bytes.len().min(8)].copy_from_slice(&bytes[..bytes.len().min(8)]);
    let seed = u64::from_le_bytes(b);
    let ffi = CedarLeanFfi::new();
    let g = ffi.generate_schema_policies(seed, 8, 8, 4).unwrap().expect("no schema");
    let schema = g.schema;
    for (i, ps) in g.policies.iter().enumerate() {
        let r = run_val_test_checked_reporting(&ffi, schema.clone(), ps, ValidationMode::Strict);
        println!("policy set {i}: {}", match &r { Ok(p) => format!("agree, rust passed={p}"), Err(_) => "MISMATCH".into() });
        if r.is_err() { println!("{ps}"); }
    }
    if let Some(vf) = args.get(2) {
        let text = std::fs::read_to_string(vf).unwrap();
        for (i, v) in text.split("\n----\n").enumerate() {
            let Ok(ps) = v.parse::<PolicySet>() else { println!("variant {i}: PARSE ERROR"); continue };
            let rust = Validator::new(schema.clone()).validate(&ps, ValidationMode::Strict);
            let rust_errs: Vec<String> = rust.validation_errors().map(|e| e.to_string().lines().next().unwrap_or("").to_string()).collect();
            let r = run_val_test_checked_reporting(&ffi, schema.clone(), &ps, ValidationMode::Strict);
            println!("variant {i}: {}  rust errors: {:?}", match &r { Ok(p) => format!("agree (rust passed={p})"), Err(_) => "MISMATCH".into() }, rust_errs);
        }
    }
}
#[cfg(not(feature = "specimen-gen"))]
fn main() { eprintln!("build with --features specimen-gen"); }
