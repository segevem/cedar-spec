//! Like `repro_val`, but each generated policy alone (the unit of an input: a schema and ONE policy),
//! and the Rust validator's errors for it. Usage: repro_val1 <seed-file> [variants-file]
//! (variants: policy text, blocks separated by a line `----`, each ending in `;` or not).
#[cfg(feature = "specimen-gen")]
fn main() {
    use cedar_drt::tests::run_val_test_checked_reporting;
    use cedar_lean_ffi::CedarLeanFfi;
    use cedar_policy::{PolicySet, ValidationMode, Validator};
    let args: Vec<String> = std::env::args().collect();
    // `--files schema.bin policies.bin [variants]`: the saved input of a violation (proto), not a seed.
    // `--selftest`: the classification with a FAKE Lean that accepts everything, on hand-written
    // policies: the action-spelling one must be `known_action_spelling`, every other rejection a `violation`.
    if args.get(1).map(|a| a == "--selftest").unwrap_or(false) {
        use cedar_drt::tests::{ValOutcome, run_val_test_classified};
        use cedar_policy::Schema;
        use cedar_testing::cedar_test_impl::*;
        struct FakeLean(bool);
        impl CedarTestImplementation for FakeLean {
            fn is_authorized(&self, _: &cedar_policy::Request, _: &PolicySet, _: &cedar_policy::Entities) -> TestResult<TestResponse> { unimplemented!() }
            fn interpret(&self, _: &cedar_policy::Request, _: &cedar_policy::Entities, _: &cedar_policy::Expression, _: Option<cedar_policy::EvalResult>) -> TestResult<bool> { unimplemented!() }
            fn validate(&self, _: &Schema, _: &PolicySet, _: ValidationMode) -> TestResult<TestValidationResult> {
                let errs: Vec<&str> = if self.0 { vec![] } else { vec!["fake lean error"] };
                TestResult::Success(serde_json::from_value(serde_json::json!({"errors": errs, "timingInfo": {}})).unwrap())
            }
            fn validate_with_level(&self, _: &Schema, _: &PolicySet, _: ValidationMode, _: i32) -> TestResult<TestValidationResult> { unimplemented!() }
            fn validate_request(&self, _: &Schema, _: &cedar_policy::Request) -> TestResult<TestValidationResult> { unimplemented!() }
            fn validate_entities(&self, _: &Schema, _: &cedar_policy::Entities) -> TestResult<TestValidationResult> { unimplemented!() }
            fn error_comparison_mode(&self) -> ErrorComparisonMode { ErrorComparisonMode::Ignore }
            fn validation_comparison_mode(&self) -> ValidationComparisonMode { ValidationComparisonMode::AgreeOnAll }
        }
        let (schema, _) = Schema::from_cedarschema_str(r#"
            entity User tags String;
            entity Document;
            entity Group;
            action Account appliesTo { principal: [User], resource: [Document] };
            action Other appliesTo { principal: [User], resource: [Document] };
        "#).expect("schema");
        let cases: Vec<(&str, &str, &str, bool)> = vec![
            ("known", "action spelling (minimal repro)", r#"permit(principal, action == Action::"Account", resource) when { principal.hasTag(if Action::"Account" == Action::"Account" then "t" else "u") && principal.getTag(if action == Action::"Account" then "t" else "u") == "a" };"#, true),
            ("violation", "scope `action` (all actions): the key differs for Other, so Lean (really) rejects it too", r#"permit(principal, action, resource) when { principal.hasTag(if Action::"Account" == Action::"Account" then "t" else "u") && principal.getTag(if action == Action::"Account" then "t" else "u") == "a" };"#, true),
            ("violation", "scope any action: spelling only holds for Account (Other: key differs)", r#"permit(principal, action, resource) when { principal.hasTag(if Action::"Account" == action then "t" else "u") && principal.getTag(if action == Action::"Account" then "t" else "u") == "a" };"#, true),
            ("violation", "type error, no action", r#"permit(principal, action, resource) when { 1 + "a" == 2 };"#, true),
            ("violation", "tag access without hasTag, no action", r#"permit(principal, action, resource) when { principal.getTag("t") == "a" };"#, true),
            ("violation", "action var but unrelated tag error", r#"permit(principal, action, resource) when { action == Action::"Account" && principal.getTag("t") == "a" };"#, true),
            ("known", "spelling policy + unrelated fine policy", r#"permit(principal, action == Action::"Account", resource) when { principal.hasTag(if Action::"Account" == Action::"Account" then "t" else "u") && principal.getTag(if action == Action::"Account" then "t" else "u") == "a" }; permit(principal, action, resource);"#, true),
            ("violation", "spelling policy + unrelated real error policy", r#"permit(principal, action == Action::"Account", resource) when { principal.hasTag(if Action::"Account" == Action::"Account" then "t" else "u") && principal.getTag(if action == Action::"Account" then "t" else "u") == "a" }; permit(principal, action, resource) when { 1 + "a" == 2 };"#, true),
            // the opposite direction is never reclassified: Lean rejects, Rust accepts
            ("violation", "reverse: Lean rejects, Rust accepts", r#"permit(principal, action, resource);"#, false),
            ("agree", "both reject (not a disagreement, untouched by the filter)", r#"permit(principal, action == Action::"Account", resource) when { principal.hasTag(if Action::"Account" == Action::"Account" then "t" else "u") && principal.getTag(if action == Action::"Account" then "t" else "u") == "a" };"#, false),
        ];
        let mut bad = 0;
        for (want, name, text, lean_accepts) in cases {
            let ps: PolicySet = text.parse().expect("policy parses");
            let got = match run_val_test_classified(&FakeLean(lean_accepts), schema.clone(), &ps, ValidationMode::Strict) {
                ValOutcome::Agree { .. } => "agree", ValOutcome::KnownActionSpelling(_) => "known", ValOutcome::Violation(_) => "violation" };
            let errs: Vec<String> = Validator::new(schema.clone()).validate(&ps, ValidationMode::Strict).validation_errors()
                .map(|e| e.to_string().lines().next().unwrap_or("").to_string()).collect();
            if got != want { bad += 1; }
            println!("{} want={want} got={got}  [{name}]  rust: {errs:?}", if got == want { "ok  " } else { "FAIL" });
        }
        println!("selftest: {bad} failures");
        std::process::exit(if bad == 0 { 0 } else { 1 });
    }
    // `--classify a.schema.bin b.schema.bin ...`: for each saved input (its policies are the sibling
    // `.policies.bin`), print `known_action_spelling`, `violation` or `agree` (the fuzz targets' classification).
    if args.get(1).map(|a| a == "--classify").unwrap_or(false) {
        use cedar_drt::tests::{ValOutcome, run_val_test_classified};
        use cedar_policy::Schema;
        use cedar_policy::proto::traits::Protobuf;
        let ffi = CedarLeanFfi::new();
        for sp in &args[2..] {
            let pp = sp.replace(".schema.bin", ".policies.bin");
            let schema = Schema::decode(std::fs::read(sp).unwrap().as_slice()).expect("schema");
            let pol = PolicySet::decode(std::fs::read(&pp).unwrap().as_slice()).expect("policies");
            let out = run_val_test_classified(&ffi, schema.clone(), &pol, ValidationMode::Strict);
            let errs: Vec<String> = Validator::new(schema).validate(&pol, ValidationMode::Strict).validation_errors()
                .map(|e| e.to_string().lines().next().unwrap_or("").to_string()).collect();
            let tag = match &out { ValOutcome::Agree { .. } => "agree", ValOutcome::KnownActionSpelling(_) => "known_action_spelling", ValOutcome::Violation(_) => "violation" };
            println!("{tag}\t{sp}\t{:?}", errs);
        }
        return;
    }
    let from_files = args.get(1).map(|a| a == "--files").unwrap_or(false);
    if from_files {
        use cedar_policy::Schema;
        use cedar_policy::proto::traits::Protobuf;
        let schema = Schema::decode(std::fs::read(&args[2]).unwrap().as_slice()).expect("schema");
        let pol = PolicySet::decode(std::fs::read(&args[3]).unwrap().as_slice()).expect("policies");
        let ffi = CedarLeanFfi::new();
        let errs = |ps: &PolicySet| -> Vec<String> {
            Validator::new(schema.clone()).validate(ps, ValidationMode::Strict).validation_errors()
                .map(|e| e.to_string().lines().next().unwrap_or("").to_string()).collect()
        };
        let r = run_val_test_checked_reporting(&ffi, schema.clone(), &pol, ValidationMode::Strict);
        println!("saved input: {}  rust errors: {:?}", match &r { Ok(p) => format!("agree (rust passed={p})"), Err(_) => "MISMATCH".into() }, errs(&pol));
        println!("{pol}");
        if let Some(vf) = args.get(4) {
            let text = std::fs::read_to_string(vf).unwrap();
            for (i, v) in text.split("\n----\n").enumerate() {
                let v = v.trim();
                let v = if v.ends_with(';') { v.to_string() } else { format!("{v};") };
                let Ok(ps) = v.parse::<PolicySet>() else { println!("variant {i}: PARSE ERROR"); continue };
                let r = run_val_test_checked_reporting(&ffi, schema.clone(), &ps, ValidationMode::Strict);
                println!("variant {i}: {}  rust errors: {:?}", match &r { Ok(p) => format!("agree (rust passed={p})"), Err(_) => "MISMATCH".into() }, errs(&ps));
            }
        }
        return;
    }
    let bytes = std::fs::read(&args[1]).unwrap();
    let mut b = [0u8; 8];
    b[..bytes.len().min(8)].copy_from_slice(&bytes[..bytes.len().min(8)]);
    let seed = u64::from_le_bytes(b);
    let ffi = CedarLeanFfi::new();
    let g = ffi.generate_schema_policies(seed, 8, 8, 4).unwrap().expect("no schema");
    let schema = g.schema;
    let rust_errs = |ps: &PolicySet| -> Vec<String> {
        Validator::new(schema.clone()).validate(ps, ValidationMode::Strict).validation_errors()
            .map(|e| e.to_string().lines().next().unwrap_or("").to_string()).collect()
    };
    for (i, ps) in g.policies.iter().enumerate() {
        for p in ps.policies() {
            let mut one = PolicySet::new();
            one.add(p.clone()).unwrap();
            let r = run_val_test_checked_reporting(&ffi, schema.clone(), &one, ValidationMode::Strict);
            if r.is_err() {
                println!("set {i}: policy MISMATCH, rust errors: {:?}", rust_errs(&one));
                println!("{one}");
            }
        }
    }
    if let Some(vf) = args.get(2) {
        let text = std::fs::read_to_string(vf).unwrap();
        for (i, v) in text.split("\n----\n").enumerate() {
            let v = v.trim();
            let v = if v.ends_with(';') { v.to_string() } else { format!("{v};") };
            let Ok(ps) = v.parse::<PolicySet>() else { println!("variant {i}: PARSE ERROR"); continue };
            let r = run_val_test_checked_reporting(&ffi, schema.clone(), &ps, ValidationMode::Strict);
            println!("variant {i}: {}  rust errors: {:?}", match &r { Ok(p) => format!("agree (rust passed={p})"), Err(_) => "MISMATCH".into() }, rust_errs(&ps));
        }
    }
}
#[cfg(not(feature = "specimen-gen"))]
fn main() { eprintln!("build with --features specimen-gen"); }
