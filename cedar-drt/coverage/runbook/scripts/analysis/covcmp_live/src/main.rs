//! Coverage replay: validate inputs with the nightly's exact Cedar (instrumented).
//! covcmp hw <corpus dir>       (UNDIRECTED=1 for validation-drt)  bytes -> generator -> Strict validation
//! covcmp files <dump dir>      <id>.schema.pb + <id>.<k>.cedar (F's output) -> Strict validation
use arbitrary::Unstructured;
use cedar_policy::{PolicySet, Schema, ValidationMode, Validator};
use cedar_policy::proto::traits::Protobuf;
use cedar_policy_generators::{schema, schema_gen::SchemaGen, settings::ABACSettings};


use cedar_policy_core::ast::{Expr as CExpr, ExprKind};
use cedar_policy_core::validator::typecheck::{PolicyCheck, Typechecker};
use std::collections::BTreeMap;

type TE = CExpr<Option<cedar_policy_core::validator::types::Type>>;

thread_local! {
    /// 2-paths (parent>child labels of the typechecked tree), policies containing each.
    static KP: std::cell::RefCell<BTreeMap<String, u64>> = const { std::cell::RefCell::new(BTreeMap::new()) };
}

fn label(e: &TE) -> String {
    let mut t = BTreeMap::new();
    walk_one(e, &mut t);
    t.into_keys().next().unwrap()
}

fn children(e: &TE) -> Vec<&TE> {
    match e.expr_kind() {
        ExprKind::If { test_expr, then_expr, else_expr } => vec![test_expr, then_expr, else_expr],
        ExprKind::And { left, right } | ExprKind::Or { left, right } => vec![left, right],
        ExprKind::UnaryApp { arg, .. } => vec![arg],
        ExprKind::BinaryApp { arg1, arg2, .. } => vec![arg1, arg2],
        ExprKind::ExtensionFunctionApp { args, .. } => args.iter().collect(),
        ExprKind::GetAttr { expr, .. } | ExprKind::HasAttr { expr, .. } | ExprKind::ExtHasAttr { expr, .. }
        | ExprKind::Like { expr, .. } | ExprKind::Is { expr, .. } => vec![expr],
        ExprKind::Set(xs) => xs.iter().collect(),
        ExprKind::Record(m) => m.values().collect(),
        _ => vec![],
    }
}

fn kp2(e: &TE, out: &mut std::collections::BTreeSet<String>) {
    let l = label(e);
    for (i, c) in children(e).into_iter().enumerate() {
        let pos = match e.expr_kind() {
            ExprKind::If { .. } | ExprKind::BinaryApp { .. } | ExprKind::And { .. } | ExprKind::Or { .. } => format!("{l}.{i}"),
            _ => l.clone(),
        };
        out.insert(format!("{pos}>{}", label(c)));
        kp2(c, out);
    }
}

fn walk(e: &TE, t: &mut BTreeMap<String, u64>) {
    walk_one(e, t);
    walk_rec(e, t);
}

fn walk_one(e: &TE, t: &mut BTreeMap<String, u64>) {
    let k = match e.expr_kind() {
        ExprKind::Lit(_) => "literal".to_string(),
        ExprKind::Var(_) => "var".into(),
        ExprKind::Slot(_) => "slot".into(),
        ExprKind::Unknown(_) => "unknown".into(),
        ExprKind::If { .. } => "if".into(),
        ExprKind::And { .. } => "&&".into(),
        ExprKind::Or { .. } => "||".into(),
        ExprKind::UnaryApp { op, .. } => format!("{op:?}"),
        ExprKind::BinaryApp { op, .. } => format!("{op:?}"),
        ExprKind::ExtensionFunctionApp { fn_name, .. } => format!("ext call:{fn_name}"),
        ExprKind::GetAttr { expr, .. } => if matches!(expr.data(), Some(cedar_policy_core::validator::types::Type::Record { .. })) { "getAttr (record)".into() } else { "getAttr (entity)".into() },
        ExprKind::HasAttr { expr, .. } => if matches!(expr.data(), Some(cedar_policy_core::validator::types::Type::Record { .. })) { "has (record)".into() } else { "has (entity)".into() },
        ExprKind::ExtHasAttr { .. } => "has a.b (extended)".into(),
        ExprKind::Like { .. } => "like".into(),
        ExprKind::Is { .. } => "is".into(),
        ExprKind::Set(_) => "set".into(),
        ExprKind::Record(_) => "record".into(),
        #[allow(unreachable_patterns)]
        _ => "other".into(),
    };
    *t.entry(k).or_default() += 1;
}

fn walk_rec(e: &TE, t: &mut BTreeMap<String, u64>) {
    match e.expr_kind() {
        ExprKind::If { test_expr, then_expr, else_expr } => { walk(test_expr, t); walk(then_expr, t); walk(else_expr, t) }
        ExprKind::And { left, right } | ExprKind::Or { left, right } => { walk(left, t); walk(right, t) }
        ExprKind::UnaryApp { arg, .. } => walk(arg, t),
        ExprKind::BinaryApp { arg1, arg2, .. } => { walk(arg1, t); walk(arg2, t) }
        ExprKind::ExtensionFunctionApp { args, .. } => for a in args.iter() { walk(a, t) },
        ExprKind::GetAttr { expr, .. } | ExprKind::HasAttr { expr, .. } | ExprKind::ExtHasAttr { expr, .. }
        | ExprKind::Like { expr, .. } | ExprKind::Is { expr, .. } => walk(expr, t),
        ExprKind::Set(xs) => for x in xs.iter() { walk(x, t) },
        ExprKind::Record(m) => for x in m.values() { walk(x, t) },
        _ => {}
    }
}

/// Per policy: live (typechecked) node kinds, mean over request envs and max over envs.
fn feat(schema: &Schema, ps: &PolicySet, mean: &mut BTreeMap<String, f64>, any: &mut BTreeMap<String, u64>, npol: &mut u64) {
    let tc = Typechecker::new(schema.as_ref(), cedar_policy_core::validator::ValidationMode::Strict);
    for p in ps.policies() {
        let pol: &cedar_policy_core::ast::Policy = p.as_ref();
        let mut per_env: Vec<BTreeMap<String, u64>> = Vec::new();
        let mut kps = std::collections::BTreeSet::new();
        for (_, chk) in tc.typecheck_by_request_env(pol.template()) {
            let mut t = BTreeMap::new();
            match chk { PolicyCheck::Success(e) | PolicyCheck::Irrelevant(_, e) => { walk(&e, &mut t); kp2(&e, &mut kps) }, PolicyCheck::Fail(_) => {} }
            per_env.push(t);
        }
        if per_env.is_empty() { continue }
        *npol += 1;
        KP.with(|m| { let mut m = m.borrow_mut(); for k in kps { *m.entry(k).or_default() += 1 } });
        let mut keys: std::collections::BTreeSet<String> = Default::default();
        for t in &per_env { keys.extend(t.keys().cloned()) }
        for k in keys {
            let tot: u64 = per_env.iter().map(|t| *t.get(&k).unwrap_or(&0)).sum();
            *mean.entry(k.clone()).or_default() += tot as f64 / per_env.len() as f64;
            if per_env.iter().any(|t| t.get(&k).copied().unwrap_or(0) > 0) { *any.entry(k).or_default() += 1 }
        }
    }
}

fn settings() -> ABACSettings {
    let td = std::env::var("UNDIRECTED").is_err();
    ABACSettings { enable_additional_attributes: true, ..if td { ABACSettings::type_directed() } else { ABACSettings::undirected() } }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (mut ok, mut skip, mut valid) = (0u64, 0u64, 0u64);
    let (mut mean, mut any, mut npol) = (BTreeMap::<String, f64>::new(), BTreeMap::<String, u64>::new(), 0u64);
    match a[1].as_str() {
        "hw" => for e in std::fs::read_dir(&a[2]).unwrap() {
            let path = e.unwrap().path();
            let name = path.file_name().unwrap().to_string_lossy().to_string();
            if let Ok(only) = std::env::var("ONLY") {
                thread_local! { static SET: std::cell::RefCell<Option<std::collections::HashSet<String>>> = const { std::cell::RefCell::new(None) }; }
                let keep = SET.with(|c| { let mut c = c.borrow_mut();
                    if c.is_none() { *c = Some(std::fs::read_to_string(&only).unwrap().lines().map(String::from).collect()) }
                    c.as_ref().unwrap().contains(&name) });
                if !keep { continue }
            }
            let b = std::fs::read(&path).unwrap();
            let mut u = Unstructured::new(&b);
            let Ok(s) = schema::Schema::arbitrary(settings(), &mut u) else { skip += 1; continue };
            let Ok(h) = s.arbitrary_hierarchy(&mut u) else { skip += 1; continue };
            let Ok(p) = s.arbitrary_policy(&h, &mut u) else { skip += 1; continue };
            let Ok(cs) = Schema::try_from(s) else { skip += 1; continue };
            let ps: PolicySet = p.into_policy_set();
            let sj = if std::env::var("SCHEMALOG").is_ok() { cs.as_ref().to_json_schema().ok().and_then(|f| serde_json::to_string(&f).ok()) } else { None };
            let r = Validator::new(cs.clone()).validate(&ps, ValidationMode::Strict);
            if let Some(j) = &sj { use std::io::Write; let d = std::env::var("SCHEMALOG").unwrap();
                let mut f = std::fs::OpenOptions::new().create(true).append(true).open(format!("{d}.all.jsonl")).unwrap(); writeln!(f, "{j}").unwrap();
                if r.validation_passed() { let mut f = std::fs::OpenOptions::new().create(true).append(true).open(format!("{d}.valid.jsonl")).unwrap(); writeln!(f, "{j}").unwrap(); } }
            if std::env::var("DUMPJSON").is_ok() { let v = r.validation_passed(); for p in ps.policies() { if let Ok(j) = p.to_json() { println!("{}\t{j}", if v { "V" } else { "I" }) } } }
            if r.validation_passed() && std::env::var("FEAT").is_ok() { feat(&cs, &ps, &mut mean, &mut any, &mut npol) }
            ok += 1; if r.validation_passed() { valid += 1; if std::env::var("LISTVALID").is_ok() { println!("{name}") } }
        },
        "files" => {
            let mut names: Vec<_> = std::fs::read_dir(&a[2]).unwrap().map(|e| e.unwrap().path()).collect();
            names.sort();
            for p in names.iter().filter(|p| p.to_string_lossy().ends_with(".schema.pb")) {
                let id = p.to_string_lossy().trim_end_matches(".schema.pb").to_string();
                let Ok(cs) = Schema::decode(&std::fs::read(p).unwrap()[..]) else { skip += 1; continue };
                for k in 0.. {
                    let Ok(b) = std::fs::read(format!("{id}.{k}.pb")) else { break };
                    let Ok(ps) = PolicySet::decode(&b[..]) else { skip += 1; continue };
                    if std::env::var("DUMPJSON").is_ok() { for p in ps.policies() { if let Ok(j) = p.to_json() { println!("{j}") } } }
                    if std::env::var("FEAT").is_ok() { feat(&cs, &ps, &mut mean, &mut any, &mut npol) }
                    let r = Validator::new(cs.clone()).validate(&ps, ValidationMode::Strict);
                    ok += 1; if r.validation_passed() { valid += 1 }
                }
            }
        }
        _ => panic!("usage"),
    }
    eprintln!("validated {ok} (valid {valid}), skipped {skip}");
    if std::env::var("FEAT").is_ok() {
        println!("policies\t{npol}");
        for (k, v) in &mean { println!("{k}\t{:.4}\t{:.4}", v / npol as f64, any[k] as f64 / npol as f64) }
        if let Ok(f) = std::env::var("KPATH_OUT") {
            let body: String = KP.with(|m| m.borrow().iter().map(|(k, v)| format!("{k}\t{v}\n")).collect());
            std::fs::write(f, format!("policies\t{npol}\n{body}")).unwrap();
        }
    }
}
