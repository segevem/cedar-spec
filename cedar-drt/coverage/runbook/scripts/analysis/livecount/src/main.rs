//! livecount: LIVE operator counts (nodes the strict validator typechecks, once per request env).
//! usage: livecount MANIFEST.json OUT.jsonl
//! Reads batch files (frames of [u32 len | [u32 schema_len | schema.pb | policies.pb]]).
use cedar_policy::proto::traits::Protobuf;
use cedar_policy::{PolicySet, Schema, ValidationMode, Validator};
use cedar_policy_core::ast::{BinaryOp, Expr, ExprKind};
use cedar_policy_core::validator::typecheck::{PolicyCheck, Typechecker};
use cedar_policy_core::validator::types::Type;
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet};

type TE = Expr<Option<Type>>;

fn label<T>(e: &Expr<T>, is_rec: &dyn Fn(&Expr<T>) -> bool) -> String {
    match e.expr_kind() {
        ExprKind::Lit(_) => "literal".into(),
        ExprKind::Var(_) => "var".into(),
        ExprKind::Slot(_) => "slot".into(),
        ExprKind::Unknown(_) => "unknown".into(),
        ExprKind::If { .. } => "if".into(),
        ExprKind::And { .. } => "&&".into(),
        ExprKind::Or { .. } => "||".into(),
        ExprKind::UnaryApp { op, .. } => format!("{op:?}"),
        ExprKind::BinaryApp { op, .. } => format!("{op:?}"),
        ExprKind::ExtensionFunctionApp { .. } => "ext call".into(),
        ExprKind::GetAttr { expr, .. } => if is_rec(expr) { "getAttr (record)".into() } else { "getAttr (entity)".into() },
        ExprKind::HasAttr { expr, .. } => if is_rec(expr) { "has (record)".into() } else { "has (entity)".into() },
        ExprKind::ExtHasAttr { .. } => "has a.b (extended)".into(),
        ExprKind::Like { .. } => "like".into(),
        ExprKind::Is { .. } => "is".into(),
        ExprKind::Set(_) => "set".into(),
        ExprKind::Record(_) => "record".into(),
        #[allow(unreachable_patterns)]
        _ => "other".into(),
    }
}

fn kids<T>(e: &Expr<T>) -> Vec<&Expr<T>> {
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

fn is_rec_typed(e: &TE) -> bool { matches!(e.data(), Some(Type::Record { .. })) }
fn is_rec_untyped(_: &Expr) -> bool { false }

type Tally = BTreeMap<String, u64>;

fn ext_name<T>(e: &Expr<T>) -> Option<String> {
    if let ExprKind::ExtensionFunctionApp { fn_name, .. } = e.expr_kind() { Some(format!("ext:{fn_name}")) } else { None }
}

/// Typed walk. `tg` = tag facts (receiver, key) established on the path. `cls` = "S" or "I" (Irrelevant).
fn walk(e: &TE, t: &mut Tally, cls: &str, tg: &mut Vec<(TE, TE)>) {
    let l = label(e, &is_rec_typed);
    *t.entry(l.clone()).or_default() += 1;
    *t.entry("nodes".into()).or_default() += 1;
    if cls == "I" { *t.entry(format!("I:{l}")).or_default() += 1; *t.entry("I:nodes".into()).or_default() += 1; }
    if let Some(n) = ext_name(e) { *t.entry(n).or_default() += 1; }
    if l == "GetTag" {
        if let ExprKind::BinaryApp { arg1, arg2, .. } = e.expr_kind() {
            let g = tg.iter().any(|(r, k)| r == &**arg1 && k == &**arg2);
            *t.entry(format!("getTag:{cls}:{}", if g { "guard" } else { "unguarded" })).or_default() += 1;
        }
    }
    match e.expr_kind() {
        ExprKind::If { test_expr, then_expr, else_expr } => {
            walk(test_expr, t, cls, tg);
            let n = tg.len(); add_facts(test_expr, true, tg);
            walk(then_expr, t, cls, tg); tg.truncate(n);
            add_facts(test_expr, false, tg);
            walk(else_expr, t, cls, tg); tg.truncate(n);
        }
        ExprKind::And { left, right } => {
            walk(left, t, cls, tg);
            let n = tg.len(); add_facts(left, true, tg);
            walk(right, t, cls, tg); tg.truncate(n);
        }
        ExprKind::Or { left, right } => {
            walk(left, t, cls, tg);
            let n = tg.len(); add_facts(left, false, tg);
            walk(right, t, cls, tg); tg.truncate(n);
        }
        _ => for c in kids(e) { walk(c, t, cls, tg) },
    }
}

/// Tag facts that hold when `e` evaluates to `pos` (true/false).
fn add_facts(e: &TE, pos: bool, tg: &mut Vec<(TE, TE)>) {
    match e.expr_kind() {
        ExprKind::And { left, right } if pos => { add_facts(left, true, tg); add_facts(right, true, tg) }
        ExprKind::Or { left, right } if !pos => { add_facts(left, false, tg); add_facts(right, false, tg) }
        ExprKind::UnaryApp { op, arg } if format!("{op:?}") == "Not" => add_facts(arg, !pos, tg),
        ExprKind::BinaryApp { op: BinaryOp::HasTag, arg1, arg2 } if pos => tg.push(((**arg1).clone(), (**arg2).clone())),
        _ => {}
    }
}

fn walk_untyped(e: &Expr, t: &mut Tally) {
    *t.entry(label(e, &is_rec_untyped)).or_default() += 1;
    *t.entry("nodes".into()).or_default() += 1;
    if let Some(n) = ext_name(e) { *t.entry(n).or_default() += 1; }
    for c in kids(e) { walk_untyped(c, t) }
}

#[derive(Default, Clone)]
struct Group {
    inputs: u64, policies: u64, policies_with_env: u64, units: u64, units_fail: u64, units_irrel: u64,
    /// total over live units
    cnt: Tally,
    /// sum over policies of (count over envs / #envs)
    mean: BTreeMap<String, f64>,
    /// policies with >=1 occurrence in any env
    any: Tally,
    /// policies with >=1 occurrence syntactically (whole policy, incl. envs that failed)
    syn_any: Tally,
    /// policies in which every env passes (no Fail)
    policies_allenv_ok: u64, units_s: u64,
    /// scope overhead nodes (untyped condition minus non-scope body), summed over live units
    scope_nodes: u64,
    scope_kinds: Tally,
}

impl Group {
    fn merge(&mut self, o: &Group) {
        self.inputs += o.inputs; self.policies += o.policies; self.policies_with_env += o.policies_with_env;
        self.units += o.units; self.units_fail += o.units_fail; self.units_irrel += o.units_irrel; self.units_s += o.units_s;
        self.policies_allenv_ok += o.policies_allenv_ok; self.scope_nodes += o.scope_nodes;
        for (k, v) in &o.cnt { *self.cnt.entry(k.clone()).or_default() += v }
        for (k, v) in &o.mean { *self.mean.entry(k.clone()).or_default() += v }
        for (k, v) in &o.any { *self.any.entry(k.clone()).or_default() += v }
        for (k, v) in &o.syn_any { *self.syn_any.entry(k.clone()).or_default() += v }
        for (k, v) in &o.scope_kinds { *self.scope_kinds.entry(k.clone()).or_default() += v }
    }
    fn json(&self) -> serde_json::Value {
        serde_json::json!({ "inputs": self.inputs, "policies": self.policies, "policies_with_env": self.policies_with_env,
          "units": self.units, "units_fail": self.units_fail, "units_irrel": self.units_irrel, "units_s": self.units_s,
          "policies_allenv_ok": self.policies_allenv_ok, "scope_nodes": self.scope_nodes,
          "cnt": self.cnt, "mean": self.mean, "any": self.any, "syn_any": self.syn_any, "scope_kinds": self.scope_kinds })
    }
}

fn analyze(data: &[u8], g_valid: &mut Group, g_rej: &mut Group, decode_fail: &mut u64, panics: &mut u64) {
    if data.len() < 4 { *decode_fail += 1; return }
    let slen = u32::from_le_bytes([data[0], data[1], data[2], data[3]]) as usize;
    if data.len() < 4 + slen { *decode_fail += 1; return }
    let Ok(schema) = Schema::decode(&data[4..4 + slen]) else { *decode_fail += 1; return };
    let Ok(pset) = PolicySet::decode(&data[4 + slen..]) else { *decode_fail += 1; return };
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let valid = Validator::new(schema.clone()).validate(&pset, ValidationMode::Strict).validation_passed();
        let mut g = Group::default();
        g.inputs = 1;
        let tc = Typechecker::new(schema.as_ref(), cedar_policy_core::validator::ValidationMode::Strict);
        let core: &cedar_policy_core::ast::PolicySet = pset.as_ref();
        for pol in core.policies() {
            g.policies += 1;
            // syntactic presence in the whole policy
            let mut su = Tally::new();
            walk_untyped(&pol.condition(), &mut su);
            let syn_keys: Vec<&str> = ["GetTag", "HasTag", "ContainsAll", "ContainsAny", "Contains"].into_iter().filter(|k| su.contains_key(*k)).collect();
            let mut ns = Tally::new();
            if let Some(x) = pol.template().non_scope_constraints() { walk_untyped(x, &mut ns); }
            let overhead_nodes = su["nodes"].saturating_sub(*ns.get("nodes").unwrap_or(&0));
            let mut overhead: Tally = Tally::new();
            for (k, v) in &su { let d = v.saturating_sub(*ns.get(k).unwrap_or(&0)); if d > 0 { overhead.insert(k.clone(), d); } }

            let mut per_env: Vec<Tally> = Vec::new();
            let mut any_fail = false;
            for (_, chk) in tc.typecheck_by_request_env(pol.template()) {
                let mut t = Tally::new();
                match chk {
                    PolicyCheck::Success(e) => { walk(&e, &mut t, "S", &mut vec![]); }
                    PolicyCheck::Irrelevant(_, e) => { g.units_irrel += 1; walk(&e, &mut t, "I", &mut vec![]); }
                    PolicyCheck::Fail(_) => { g.units_fail += 1; any_fail = true; continue }
                }
                per_env.push(t);
            }
            if !any_fail { g.policies_allenv_ok += 1 }
            for k in &syn_keys { *g.syn_any.entry((*k).into()).or_default() += 1; if any_fail { *g.syn_any.entry(format!("{k}@fail")).or_default() += 1 } }
            if per_env.is_empty() { continue }
            g.policies_with_env += 1;
            let ne = per_env.len() as f64;
            g.units += per_env.len() as u64;
            let ns_units = per_env.iter().filter(|t| !t.keys().any(|k| k.starts_with("I:"))).count() as u64;
            g.units_s += ns_units;
            g.scope_nodes += overhead_nodes * ns_units;
            for (k, v) in &overhead { *g.scope_kinds.entry(k.clone()).or_default() += v * ns_units }
            let mut keys: BTreeSet<String> = BTreeSet::new();
            for t in &per_env { keys.extend(t.keys().cloned()) }
            for k in keys {
                let tot: u64 = per_env.iter().map(|t| *t.get(&k).unwrap_or(&0)).sum();
                *g.cnt.entry(k.clone()).or_default() += tot;
                *g.mean.entry(k.clone()).or_default() += tot as f64 / ne;
                *g.any.entry(k).or_default() += 1;
            }
        }
        (valid, g)
    }));
    match r {
        Ok((valid, g)) => if valid { g_valid.merge(&g) } else { g_rej.merge(&g) },
        Err(_) => *panics += 1,
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a[1] == "unguarded" { let buf = std::fs::read(&a[2]).unwrap(); let mut pos = 0; let mut sh = 0; while pos + 4 <= buf.len() { let len = u32::from_le_bytes([buf[pos], buf[pos+1], buf[pos+2], buf[pos+3]]) as usize; pos += 4; find_unguarded(&buf[pos..pos+len], &mut sh); pos += len } return }
    if a[1] == "dump" { let buf = std::fs::read(&a[2]).unwrap(); let n: usize = a[3].parse().unwrap(); let mut pos = 0; for i in 0..=n { let len = u32::from_le_bytes([buf[pos], buf[pos+1], buf[pos+2], buf[pos+3]]) as usize; pos += 4; if i == n { debug_dump(&buf[pos..pos+len]) } pos += len } return }
    let man: Vec<serde_json::Value> = serde_json::from_slice(&std::fs::read(&a[1]).unwrap()).unwrap();
    std::panic::set_hook(Box::new(|_| {}));
    let res: Vec<(String, Group, Group, u64, u64)> = man.par_iter().map(|m| {
        let key = format!("{}\t{}\t{}", m["arm"].as_str().unwrap(), m["rep"], m["window"].as_str().unwrap());
        let buf = std::fs::read(m["path"].as_str().unwrap()).unwrap();
        let maxn = m["max_inputs"].as_u64().unwrap() as usize;
        let (mut gv, mut gr, mut df, mut pn) = (Group::default(), Group::default(), 0u64, 0u64);
        let mut pos = 0; let mut n = 0;
        while pos + 4 <= buf.len() && n < maxn {
            let len = u32::from_le_bytes([buf[pos], buf[pos + 1], buf[pos + 2], buf[pos + 3]]) as usize;
            pos += 4;
            if pos + len > buf.len() { break }
            analyze(&buf[pos..pos + len], &mut gv, &mut gr, &mut df, &mut pn);
            pos += len; n += 1;
        }
        (key, gv, gr, df, pn)
    }).collect();
    let mut agg: BTreeMap<String, (Group, Group, u64, u64)> = BTreeMap::new();
    for (k, gv, gr, df, pn) in res {
        let e = agg.entry(k).or_default();
        e.0.merge(&gv); e.1.merge(&gr); e.2 += df; e.3 += pn;
    }
    let mut out = String::new();
    for (k, (gv, gr, df, pn)) in agg {
        let p: Vec<&str> = k.split('\t').collect();
        out += &serde_json::json!({"arm": p[0], "rep": p[1].parse::<u64>().unwrap(), "window": p[2], "decode_fail": df, "panics": pn,
            "valid": gv.json(), "rejected": gr.json()}).to_string();
        out.push('\n');
    }
    std::fs::write(&a[2], out).unwrap();
}

#[allow(dead_code)]
pub fn debug_dump(data: &[u8]) {
    let slen = u32::from_le_bytes([data[0], data[1], data[2], data[3]]) as usize;
    let schema = Schema::decode(&data[4..4 + slen]).unwrap();
    let pset = PolicySet::decode(&data[4 + slen..]).unwrap();
    let tc = Typechecker::new(schema.as_ref(), cedar_policy_core::validator::ValidationMode::Strict);
    let core: &cedar_policy_core::ast::PolicySet = pset.as_ref();
    for pol in core.policies() {
        println!("COND {}", pol.condition());
        println!("NONSCOPE {:?}", pol.template().non_scope_constraints().map(|e| e.to_string()));
        for (_, chk) in tc.typecheck_by_request_env(pol.template()) {
            match chk { PolicyCheck::Success(e) => println!("  S {e}"), PolicyCheck::Irrelevant(_, e) => println!("  I {e}"), PolicyCheck::Fail(_) => println!("  F") }
        }
    }
}

#[allow(dead_code)]
pub fn find_unguarded(data: &[u8], shown: &mut usize) {
    let slen = u32::from_le_bytes([data[0], data[1], data[2], data[3]]) as usize;
    let Ok(schema) = Schema::decode(&data[4..4 + slen]) else { return };
    let Ok(pset) = PolicySet::decode(&data[4 + slen..]) else { return };
    let tc = Typechecker::new(schema.as_ref(), cedar_policy_core::validator::ValidationMode::Strict);
    let core: &cedar_policy_core::ast::PolicySet = pset.as_ref();
    for pol in core.policies() {
        for (_, chk) in tc.typecheck_by_request_env(pol.template()) {
            if let PolicyCheck::Success(e) = chk {
                let mut t = Tally::new(); walk(&e, &mut t, "S", &mut vec![]);
                if t.get("getTag:S:unguarded").copied().unwrap_or(0) > 0 && *shown < 4 { *shown += 1; println!("{}\n", pol.condition()); }
            }
        }
    }
}
