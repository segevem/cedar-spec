use cedar_lean_ffi::CedarLeanFfi;
use cedar_policy::proto::traits::Protobuf;
use cedar_policy::{PolicySet, Schema};
use cedar_policy_symcc::{never_errors_asserts, CompiledPolicy, CompiledSchema};
use std::collections::BTreeSet;

// usage: triage <schema.bin|schema.cedarschema> <policies.bin|policy.cedar> [outprefix]
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let sb = std::fs::read(&a[1]).unwrap();
    let schema = if a[1].ends_with(".bin") {
        Schema::decode(sb.as_slice()).expect("schema")
    } else {
        Schema::from_cedarschema_str(std::str::from_utf8(&sb).unwrap()).expect("schema text").0
    };
    let pol = if a[2].ends_with(".bin") {
        PolicySet::decode(std::fs::read(&a[2]).unwrap().as_slice()).expect("policies")
    } else {
        std::fs::read_to_string(&a[2]).unwrap().parse::<PolicySet>().expect("policy text")
    };
    let prefix = a.get(3).cloned().filter(|x| x != "-");
    if std::env::var("DUMP_SCHEMA").is_ok() { use prost::Message; println!("{:#?}", cedar_policy::proto::models::Schema::decode(sb.as_slice()).unwrap()); return; }
    let quiet = std::env::var("QUIET").is_ok();
    let ffi = CedarLeanFfi::new();
    let ls = ffi.load_lean_schema_object(&schema).expect("lean schema");
    let cs = CompiledSchema::new(&schema).expect("compiled schema");
    for (ei, env) in schema.request_envs().enumerate() {
        for (i, p) in pol.policies().enumerate() {
            let Ok(cp) = CompiledPolicy::compile(p, &env, &cs) else { println!("[{i}] rust compile failed"); continue };
            let ra = never_errors_asserts(&cp);
            let rset: BTreeSet<_> = ra.asserts().iter().cloned().collect();
            let la = match ffi.asserts_of_check_never_errors(p, ls.clone(), &env) {
                Ok(Ok(x)) => x,
                e => { println!("[{i}] lean err {e:?}"); continue }
            };
            let lset: BTreeSet<_> = la.iter().cloned().collect();
            if quiet && rset == lset { continue; }
            println!("=== policy {i} env {env:?}: {}", if rset == lset { "EQUAL" } else { "DIFFER" });
            println!("Lean asserts:");
            for t in &lset { println!("  {t}"); }
            println!("Rust asserts:");
            for t in &rset { println!("  {t}"); }
            if let (Some(pre), true) = (&prefix, rset != lset) {
                let rt = tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap();
                let rs = rt.block_on(cedar_drt_inner::symcc::smtlib_of_check_asserts(&ra)).unwrap();
                let ls_smt = ffi.smtlib_of_check_never_errors(p, ls.clone(), &env).unwrap();
                std::fs::write(format!("{pre}.e{ei}.p{i}.rust.smt2"), rs).unwrap();
                std::fs::write(format!("{pre}.e{ei}.p{i}.lean.smt2"), ls_smt).unwrap();
            }
        }
    }
}
