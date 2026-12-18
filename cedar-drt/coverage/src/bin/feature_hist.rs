// FEATURE INCIDENCE over a corpus of replayable inputs ([schema | policies] protobuf entries).
//
// Ported from op_hist.rs (AST node kinds) and extended: every Expr variant and operator, each
// extension function, literal / pattern / arithmetic details, scope and annotation structure, schema
// features, and a per-input validity tag byte. It STREAMS a rep's corpus (local directory or S3),
// bounded memory, with a worker pool, and writes
//
//   <out>.json       totals + one block of counters per WINDOW of `--window-batches` corpus batches
//                    (a batch = 1000 inputs, so a window maps to the rep's collect timeline)
//   <out>.tags.bin   one byte per input, in corpus order (the validity tags, bits below)
//
// Counting: a feature of kind `p` is counted per POLICY (`pres` = policies that contain it at least
// once, `occ` = total occurrences); a feature of kind `i` is counted per INPUT (`pres` = inputs that
// have it, `occ` = total occurrences within them). The `metrics` are numeric distributions (sum, max
// and a 16-bucket histogram), per policy (kind p) or per input (kind i).
//
// Tag bits (one byte per input):
//   0 annotation-free   1 static (no template slots/links)   2 passes the Rust strict validator
//   3 symcc: at least one (policy, request env) pair compiled   4 symcc: every pair compiled
//   6 the analysis of this input panicked   7 the entry failed to decode
//
// usage:
//   feature_hist --local-dir DIR            --out PREFIX [--symcc] [--no-validate] [--threads N]
//   feature_hist --s3-bucket B --s3-prefix P --out PREFIX ...     (needs --features s3)
use cedar_policy::proto::traits::Protobuf;
use cedar_policy::{PolicySet, Schema, ValidationMode, Validator};
use cedar_policy_core::ast::{
    ActionConstraint, BinaryOp, EntityReference, Expr, ExprKind, Literal, PatternElem,
    PrincipalOrResourceConstraint, UnaryOp, Var,
};
use cedar_policy_core::validator::types::Type;
use cedar_policy_core::validator::{ValidatorEntityTypeKind, ValidatorSchema};
use clap::Parser;
use std::collections::{BTreeMap, HashMap};
use std::sync::{Arc, Mutex, OnceLock};

// ------------------------------------------------------------------------------------------------
// The registry of features and metrics. Everything the analysis can count is listed here up front,
// so that every output has the same columns, and a feature an arm never produces shows as a zero.
// ------------------------------------------------------------------------------------------------

const EXT_FUNCS: &[&str] = &[
    "ip", "isIpv4", "isIpv6", "isLoopback", "isMulticast", "isInRange", "decimal", "lessThan",
    "lessThanOrEqual", "greaterThan", "greaterThanOrEqual", "datetime", "duration", "offset",
    "durationSince", "toDate", "toTime", "toDays", "toHours", "toMinutes", "toSeconds",
    "toMilliseconds",
];
const TCLASSES: &[&str] = &[
    "bool", "long", "string", "entity", "set", "record", "ext:ipaddr", "ext:decimal", "ext:datetime",
    "ext:duration", "ext:other",
];
// the node kinds, contiguous in the registry (a policy's distinct node kinds is counted over them)
const NODE_KINDS: &[&str] = &[
    "lit", "var", "slot", "unknown", "if", "and", "or", "not", "neg", "isEmpty", "eq", "less",
    "lessEq", "add", "sub", "mul", "in", "contains", "containsAll", "containsAny", "getTag",
    "hasTag", "ext", "getAttr", "hasAttr", "extHasAttr", "like", "is", "set", "record", "other",
];
const POLICY_FEATURES: &[&str] = &[
    // policy structure
    "p:permit", "p:forbid", "p:annotated", "p:static", "p:template_linked", "p:slots_1", "p:slots_2",
    "scope:principal:any", "scope:principal:eq", "scope:principal:in", "scope:principal:is",
    "scope:principal:is_in", "scope:principal:eq_slot", "scope:principal:in_slot",
    "scope:principal:is_in_slot",
    "scope:resource:any", "scope:resource:eq", "scope:resource:in", "scope:resource:is",
    "scope:resource:is_in", "scope:resource:eq_slot", "scope:resource:in_slot",
    "scope:resource:is_in_slot",
    "scope:action:any", "scope:action:eq", "scope:action:in_single", "scope:action:in_multi",
    "scope:all_any", "scope:fully_constrained",
    "cond:none", "cond:some", "cond:multi_conjunct", "cond:negated_conjunct",
    // literals
    "lit:bool_true", "lit:bool_false", "lit:long", "lit:long_zero", "lit:long_negative",
    "lit:long_near_bound", "lit:long_extreme", "lit:string", "lit:string_empty",
    "lit:string_non_ascii", "lit:string_with_star", "lit:string_long", "lit:entity",
    "lit:entity_action", "lit:entity_nonaction", "lit:entity_namespaced",
    // variables
    "var:principal", "var:action", "var:resource", "var:context", "slot:principal", "slot:resource",
    // control flow and connectives
    "if:nested", "if:guarded_then", "not:double", "neg:on_literal", "and:chain3plus", "or:chain3plus",
    // arithmetic overflow-proneness
    "arith:const_foldable", "arith:const_overflow", "arith:near_bound_operand",
    "arith:big_mul_operand", "arith:nested",
    // comparison / membership operand shapes
    "eq:trivial", "eq:nontrivial_operand", "eq:lit_lit", "eq:set_operand", "eq:record_operand",
    "eq:ext_operand", "eq:getattr_operand", "eq:entity_lit_operand",
    "in:rhs_set", "in:rhs_entity_lit", "in:rhs_var", "in:rhs_other",
    "containsAny:rhs_set_lit", "containsAll:rhs_set_lit", "contains:lhs_set_lit",
    // tags
    "tag:key_lit", "tag:key_dynamic", "getTag:guarded", "getTag:unguarded",
    // attribute access
    "getAttr:chain1", "getAttr:chain2", "getAttr:chain3", "getAttr:chain4plus",
    "getAttr:base_principal", "getAttr:base_resource", "getAttr:base_context", "getAttr:base_action",
    "getAttr:base_other", "getAttr:guarded", "getAttr:unguarded",
    "hasAttr:single", "hasAttr:path2", "hasAttr:path3plus",
    // like
    "like:no_wildcard", "like:wildcard", "like:leading_wildcard", "like:trailing_wildcard",
    "like:infix_wildcard", "like:only_wildcard", "like:multi_wildcard", "like:escaped_star",
    "like:empty", "like:consecutive_wildcards",
    // is
    "is:in",
    // set and record literals
    "set:empty", "set:nonempty", "set:nested_set", "set:with_record", "set:size_ge4",
    "record:empty", "record:nonempty", "record:nested_record", "record:with_set", "record:size_ge4",
    // extensions
    "ext:any", "ext:other", "ext:nested", "ext:ctor_dynamic_arg", "ext:ip_lit_v4", "ext:ip_lit_v6",
    "ext:ip_lit_cidr", "ext:decimal_lit_negative", "ext:decimal_lit_max_precision",
    "ext:datetime_lit_time", "ext:datetime_lit_offset", "ext:duration_lit_negative",
    "ext:duration_lit_multi_unit",
];
const INPUT_FEATURES: &[&str] = &[
    "i:no_policies", "i:multi_policy", "i:has_template", "i:has_linked", "i:annotation_free",
    "i:static", "i:strict_valid", "i:strict_invalid", "i:symcc_schema_compile_fail",
    "i:symcc_any_compiled", "i:symcc_all_compiled", "i:symcc_none_compiled",
    // schema (resolved: common types are inlined and namespaces are in the type names)
    "s:enum", "s:external_entity_type", "s:tags", "s:optional_attr", "s:required_attr",
    "s:ctx_optional_attr", "s:empty_record", "s:nested_record", "s:ctx_nested_record",
    "s:entity_hierarchy", "s:entity_hierarchy_deep", "s:self_member", "s:namespaced",
    "s:action_hierarchy", "s:action_hierarchy_deep", "s:external_action",
    "s:applies:multi_principal", "s:applies:multi_resource", "s:applies:multi_both",
    "s:applies:single", "s:applies:empty", "s:multi_env", "s:single_env", "s:no_env",
    "s:ctx:empty", "s:ctx:nonempty", "s:ctx:distinct_ge2", "s:no_attrs_at_all",
];
const P_METRICS: &[(&str, bool)] = &[ // (name, log scale)
    ("p:nodes", true), ("p:depth", true), ("p:conjuncts", false), ("p:annotations", false),
    ("p:getattr_chain_max", false), ("p:set_size_max", false), ("p:record_size_max", false),
    ("p:scope_constrained", false), ("p:distinct_node_kinds", false), ("p:ext_kinds", false),
    ("p:if_depth", false),
];
const I_METRICS: &[(&str, bool)] = &[
    ("i:policies", false), ("i:templates", false), ("i:linked", false),
    ("s:entity_types", false), ("s:enum_types", false), ("s:enum_values_max", false),
    ("s:attrs_max", false), ("s:record_depth_max", false), ("s:entity_hier_depth", false),
    ("s:namespaces", false), ("s:actions", false), ("s:action_groups", false),
    ("s:action_hier_depth", false), ("s:applies_pairs_max", false), ("s:request_envs", true),
    ("s:ctx_attrs_max", false), ("s:tag_types", false),
];

struct Reg {
    names: Vec<String>,
    kinds: Vec<u8>,
    map: HashMap<String, usize>,
    node_lo: usize,
    metrics: Vec<(String, u8, bool)>,
    mmap: HashMap<String, usize>,
}

fn reg() -> &'static Reg {
    static R: OnceLock<Reg> = OnceLock::new();
    R.get_or_init(|| {
        let mut r = Reg { names: vec![], kinds: vec![], map: HashMap::new(), node_lo: 0,
                          metrics: vec![], mmap: HashMap::new() };
        fn add(r: &mut Reg, kind: u8, name: String) {
            let id = r.names.len();
            assert!(r.map.insert(name.clone(), id).is_none(), "duplicate feature {name}");
            r.names.push(name);
            r.kinds.push(kind);
        }
        r.node_lo = r.names.len();
        for n in NODE_KINDS { add(&mut r, b'p', format!("node:{n}")); }
        for n in POLICY_FEATURES { add(&mut r, b'p', n.to_string()); }
        for n in BIN_OPS { add(&mut r, b'p', format!("binary:{n}")); }
        for f in EXT_FUNCS { add(&mut r, b'p', format!("ext:{f}")); }
        for n in INPUT_FEATURES { add(&mut r, b'i', n.to_string()); }
        for c in TCLASSES {
            for pre in ["s:attr", "s:ctx_attr", "s:tag_type", "s:set_of"] {
                add(&mut r, b'i', format!("{pre}:{c}"));
            }
        }
        for (n, l) in P_METRICS { let id = r.metrics.len(); r.mmap.insert(n.to_string(), id); r.metrics.push((n.to_string(), b'p', *l)); }
        for (n, l) in I_METRICS { let id = r.metrics.len(); r.mmap.insert(n.to_string(), id); r.metrics.push((n.to_string(), b'i', *l)); }
        r
    })
}
const BIN_OPS: &[&str] = &[
    "eq", "less", "lessEq", "add", "sub", "mul", "in", "contains", "containsAll", "containsAny",
    "getTag", "hasTag",
];

fn fid(name: &str) -> usize {
    *reg().map.get(name).unwrap_or_else(|| panic!("unregistered feature {name}"))
}
fn mid(name: &str) -> usize {
    *reg().mmap.get(name).unwrap_or_else(|| panic!("unregistered metric {name}"))
}

// ------------------------------------------------------------------------------------------------
// Accumulators
// ------------------------------------------------------------------------------------------------

const HB: usize = 16;

#[derive(Clone)]
struct Acc {
    inputs: u64,
    decode_failed: u64,
    panicked: u64,
    policies: u64,
    nodes: u64,
    pres: Vec<u64>,
    occ: Vec<u64>,
    m_n: Vec<u64>,
    m_sum: Vec<u64>,
    m_max: Vec<u64>,
    m_hist: Vec<[u64; HB]>,
    dynamic: BTreeMap<String, u64>, // validator error / warning kinds, per input
}

impl Acc {
    fn new() -> Self {
        let r = reg();
        Acc { inputs: 0, decode_failed: 0, panicked: 0, policies: 0, nodes: 0,
              pres: vec![0; r.names.len()], occ: vec![0; r.names.len()],
              m_n: vec![0; r.metrics.len()], m_sum: vec![0; r.metrics.len()],
              m_max: vec![0; r.metrics.len()], m_hist: vec![[0; HB]; r.metrics.len()],
              dynamic: BTreeMap::new() }
    }
    fn metric(&mut self, id: usize, v: u64) {
        let log = reg().metrics[id].2;
        let b = if log { if v == 0 { 0 } else { (64 - v.leading_zeros() as usize).min(HB - 1) } }
                else { (v as usize).min(HB - 1) };
        self.m_n[id] += 1;
        self.m_sum[id] += v;
        self.m_max[id] = self.m_max[id].max(v);
        self.m_hist[id][b] += 1;
    }
    fn flush(&mut self, sc: &mut [u32]) {
        for (id, c) in sc.iter_mut().enumerate() {
            if *c > 0 { self.pres[id] += 1; self.occ[id] += *c as u64; *c = 0; }
        }
    }
    fn merge(&mut self, o: &Acc) {
        self.inputs += o.inputs; self.decode_failed += o.decode_failed; self.panicked += o.panicked;
        self.policies += o.policies; self.nodes += o.nodes;
        for i in 0..self.pres.len() { self.pres[i] += o.pres[i]; self.occ[i] += o.occ[i]; }
        for i in 0..self.m_n.len() {
            self.m_n[i] += o.m_n[i]; self.m_sum[i] += o.m_sum[i];
            self.m_max[i] = self.m_max[i].max(o.m_max[i]);
            for b in 0..HB { self.m_hist[i][b] += o.m_hist[i][b]; }
        }
        for (k, v) in &o.dynamic { *self.dynamic.entry(k.clone()).or_insert(0) += v; }
    }
    fn json(&self) -> serde_json::Value {
        let m: Vec<serde_json::Value> = (0..self.m_n.len())
            .map(|i| serde_json::json!([self.m_n[i], self.m_sum[i], self.m_max[i], self.m_hist[i].to_vec()]))
            .collect();
        serde_json::json!({
            "inputs": self.inputs, "decode_failed": self.decode_failed, "panicked": self.panicked,
            "policies": self.policies, "nodes": self.nodes,
            "pres": self.pres, "occ": self.occ, "m": m, "dynamic": self.dynamic,
        })
    }
}

// ------------------------------------------------------------------------------------------------
// The expression walk
// ------------------------------------------------------------------------------------------------

/// A "has" fact that guards a later access: base expression plus the attribute path (an attribute
/// check is a path of length 1), or a tag check.
enum Fact<'a> {
    Path(&'a Expr, Vec<&'a str>),
    Tag(&'a Expr, &'a Expr),
}

struct Walk<'a, 'b> {
    pf: &'b mut Vec<u32>,
    nodes: u64,
    max_depth: u64,
    max_chain: u64,
    max_set: u64,
    max_record: u64,
    max_if_depth: u64,
    ext_names: Vec<&'a str>,
}

fn ns_of(n: &cedar_policy_core::ast::Name) -> String {
    let i: &cedar_policy_core::ast::InternalName = n.as_ref();
    i.namespace()
}
fn is_lit_or_var(e: &Expr) -> bool {
    matches!(e.expr_kind(), ExprKind::Lit(_) | ExprKind::Var(_) | ExprKind::Slot(_))
}
fn chain_of(e: &Expr) -> (&Expr, Vec<&str>) {
    let mut attrs = vec![];
    let mut cur = e;
    while let ExprKind::GetAttr { expr, attr } = cur.expr_kind() {
        attrs.push(attr.as_str());
        cur = expr.as_ref();
    }
    attrs.reverse();
    (cur, attrs)
}

enum CV { Val(i64), Overflow }
fn const_long(e: &Expr) -> Option<CV> {
    match e.expr_kind() {
        ExprKind::Lit(Literal::Long(v)) => Some(CV::Val(*v)),
        ExprKind::UnaryApp { op: UnaryOp::Neg, arg } => match const_long(arg)? {
            CV::Val(v) => Some(v.checked_neg().map(CV::Val).unwrap_or(CV::Overflow)),
            CV::Overflow => Some(CV::Overflow),
        },
        ExprKind::BinaryApp { op: op @ (BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul), arg1, arg2 } => {
            let (a, b) = (const_long(arg1)?, const_long(arg2)?);
            match (a, b) {
                (CV::Val(a), CV::Val(b)) => {
                    let r = match op { BinaryOp::Add => a.checked_add(b), BinaryOp::Sub => a.checked_sub(b),
                                       _ => a.checked_mul(b) };
                    Some(r.map(CV::Val).unwrap_or(CV::Overflow))
                }
                _ => Some(CV::Overflow),
            }
        }
        _ => None,
    }
}
const NEAR: u64 = 1u64 << 62;
fn near_bound(v: i64) -> bool { v.unsigned_abs() >= NEAR }

fn facts_of<'a>(e: &'a Expr, out: &mut Vec<Fact<'a>>) {
    match e.expr_kind() {
        ExprKind::And { left, right } => { facts_of(left, out); facts_of(right, out); }
        ExprKind::HasAttr { expr, attr } => out.push(Fact::Path(expr, vec![attr.as_str()])),
        ExprKind::ExtHasAttr { expr, attrs } =>
            out.push(Fact::Path(expr, attrs.iter().map(|a| a.as_str()).collect())),
        ExprKind::BinaryApp { op: BinaryOp::HasTag, arg1, arg2 } => out.push(Fact::Tag(arg1, arg2)),
        _ => {}
    }
}

impl<'a, 'b> Walk<'a, 'b> {
    fn hit(&mut self, name: &str) { self.pf[fid(name)] += 1; }
    fn hitn(&mut self, name: String) { self.pf[fid(&name)] += 1; }
    fn node(&mut self, k: &str) { self.hitn(format!("node:{k}")); }

    fn guarded_attr(&self, facts: &[Fact], e: &Expr, attr: &str) -> bool {
        let (base, mut attrs) = chain_of(e);
        attrs.push(attr);
        facts.iter().any(|f| matches!(f, Fact::Path(b, p) if **b == *base && p.len() >= attrs.len() && p[..attrs.len()] == attrs[..]))
    }

    fn visit(&mut self, e: &'a Expr, depth: u64, facts: &mut Vec<Fact<'a>>, in_if: u64, parent_getattr: bool) {
        self.nodes += 1;
        self.max_depth = self.max_depth.max(depth);
        match e.expr_kind() {
            ExprKind::Lit(l) => {
                self.node("lit");
                match l {
                    Literal::Bool(true) => self.hit("lit:bool_true"),
                    Literal::Bool(false) => self.hit("lit:bool_false"),
                    Literal::Long(v) => {
                        self.hit("lit:long");
                        if *v == 0 { self.hit("lit:long_zero"); }
                        if *v < 0 { self.hit("lit:long_negative"); }
                        if near_bound(*v) { self.hit("lit:long_near_bound"); }
                        if *v == i64::MAX || *v == i64::MIN { self.hit("lit:long_extreme"); }
                    }
                    Literal::String(s) => {
                        self.hit("lit:string");
                        if s.is_empty() { self.hit("lit:string_empty"); }
                        if !s.is_ascii() { self.hit("lit:string_non_ascii"); }
                        if s.contains('*') { self.hit("lit:string_with_star"); }
                        if s.chars().count() >= 32 { self.hit("lit:string_long"); }
                    }
                    Literal::EntityUID(u) => {
                        self.hit("lit:entity");
                        self.hit(if u.is_action() { "lit:entity_action" } else { "lit:entity_nonaction" });
                        if !ns_of(u.entity_type().name()).is_empty() { self.hit("lit:entity_namespaced"); }
                    }
                }
            }
            ExprKind::Var(v) => {
                self.node("var");
                self.hit(match v { Var::Principal => "var:principal", Var::Action => "var:action",
                                   Var::Resource => "var:resource", Var::Context => "var:context" });
            }
            ExprKind::Slot(s) => {
                self.node("slot");
                self.hit(if s.is_principal() { "slot:principal" } else { "slot:resource" });
            }
            ExprKind::Unknown(_) => self.node("unknown"),
            ExprKind::If { test_expr, then_expr, else_expr } => {
                self.node("if");
                if in_if > 0 { self.hit("if:nested"); }
                self.max_if_depth = self.max_if_depth.max(in_if + 1);
                self.visit(test_expr, depth + 1, facts, in_if + 1, false);
                let mark = facts.len();
                let before = facts.len();
                facts_of(test_expr, facts);
                if facts.len() > before { self.hit("if:guarded_then"); }
                self.visit(then_expr, depth + 1, facts, in_if + 1, false);
                facts.truncate(mark);
                self.visit(else_expr, depth + 1, facts, in_if + 1, false);
            }
            ExprKind::And { left, right } => {
                self.node("and");
                if matches!(left.expr_kind(), ExprKind::And { .. }) { self.hit("and:chain3plus"); }
                // `e is T in x` is parsed as `(e is T) && (e in x)`
                if let (ExprKind::Is { expr: a, .. },
                        ExprKind::BinaryApp { op: BinaryOp::In, arg1: b, .. }) = (left.expr_kind(), right.expr_kind()) {
                    if **a == **b { self.hit("is:in"); }
                }
                self.visit(left, depth + 1, facts, in_if, false);
                let mark = facts.len();
                facts_of(left, facts);
                self.visit(right, depth + 1, facts, in_if, false);
                facts.truncate(mark);
            }
            ExprKind::Or { left, right } => {
                self.node("or");
                if matches!(left.expr_kind(), ExprKind::Or { .. }) { self.hit("or:chain3plus"); }
                self.visit(left, depth + 1, facts, in_if, false);
                self.visit(right, depth + 1, facts, in_if, false);
            }
            ExprKind::UnaryApp { op, arg } => {
                match op {
                    UnaryOp::Not => {
                        self.node("not");
                        if matches!(arg.expr_kind(), ExprKind::UnaryApp { op: UnaryOp::Not, .. }) { self.hit("not:double"); }
                    }
                    UnaryOp::Neg => {
                        self.node("neg");
                        if matches!(arg.expr_kind(), ExprKind::Lit(Literal::Long(_))) { self.hit("neg:on_literal"); }
                        self.arith_neg(e);
                    }
                    UnaryOp::IsEmpty => self.node("isEmpty"),
                }
                self.visit(arg, depth + 1, facts, in_if, false);
            }
            ExprKind::BinaryApp { op, arg1, arg2 } => {
                let name = match op {
                    BinaryOp::Eq => "eq", BinaryOp::Less => "less", BinaryOp::LessEq => "lessEq",
                    BinaryOp::Add => "add", BinaryOp::Sub => "sub", BinaryOp::Mul => "mul",
                    BinaryOp::In => "in", BinaryOp::Contains => "contains",
                    BinaryOp::ContainsAll => "containsAll", BinaryOp::ContainsAny => "containsAny",
                    BinaryOp::GetTag => "getTag", BinaryOp::HasTag => "hasTag",
                };
                self.node(name);
                self.hitn(format!("binary:{name}"));
                match op {
                    BinaryOp::Eq => {
                        if is_lit_or_var(arg1) && is_lit_or_var(arg2) { self.hit("eq:trivial"); } else { self.hit("eq:nontrivial_operand"); }
                        if matches!(arg1.expr_kind(), ExprKind::Lit(_)) && matches!(arg2.expr_kind(), ExprKind::Lit(_)) { self.hit("eq:lit_lit"); }
                        for a in [arg1, arg2] {
                            match a.expr_kind() {
                                ExprKind::Set(_) => self.hit("eq:set_operand"),
                                ExprKind::Record(_) => self.hit("eq:record_operand"),
                                ExprKind::ExtensionFunctionApp { .. } => self.hit("eq:ext_operand"),
                                ExprKind::GetAttr { .. } => self.hit("eq:getattr_operand"),
                                ExprKind::Lit(Literal::EntityUID(_)) => self.hit("eq:entity_lit_operand"),
                                _ => {}
                            }
                        }
                    }
                    BinaryOp::In => match arg2.expr_kind() {
                        ExprKind::Set(_) => self.hit("in:rhs_set"),
                        ExprKind::Lit(Literal::EntityUID(_)) => self.hit("in:rhs_entity_lit"),
                        ExprKind::Var(_) => self.hit("in:rhs_var"),
                        _ => self.hit("in:rhs_other"),
                    },
                    BinaryOp::ContainsAny if matches!(arg2.expr_kind(), ExprKind::Set(_)) => self.hit("containsAny:rhs_set_lit"),
                    BinaryOp::ContainsAll if matches!(arg2.expr_kind(), ExprKind::Set(_)) => self.hit("containsAll:rhs_set_lit"),
                    BinaryOp::Contains if matches!(arg1.expr_kind(), ExprKind::Set(_)) => self.hit("contains:lhs_set_lit"),
                    BinaryOp::GetTag | BinaryOp::HasTag => {
                        self.hit(if matches!(arg2.expr_kind(), ExprKind::Lit(Literal::String(_))) { "tag:key_lit" } else { "tag:key_dynamic" });
                        if matches!(op, BinaryOp::GetTag) {
                            let g = facts.iter().any(|f| matches!(f, Fact::Tag(b, k) if **b == **arg1 && **k == **arg2));
                            self.hit(if g { "getTag:guarded" } else { "getTag:unguarded" });
                        }
                    }
                    BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul => {
                        if matches!(op, BinaryOp::Mul) {
                            for a in [arg1, arg2] {
                                if let Some(CV::Val(v)) = const_long(a) { if v.unsigned_abs() >= (1u64 << 31) { self.hit("arith:big_mul_operand"); } }
                            }
                        }
                        self.arith_bin(arg1, arg2, e);
                    }
                    _ => {}
                }
                self.visit(arg1, depth + 1, facts, in_if, false);
                self.visit(arg2, depth + 1, facts, in_if, false);
            }
            ExprKind::ExtensionFunctionApp { fn_name, args } => {
                self.node("ext");
                self.hit("ext:any");
                let n = fn_name.to_string();
                let key = format!("ext:{n}");
                if reg().map.contains_key(&key) { self.pf[fid(&key)] += 1; } else { self.hit("ext:other"); }
                if args.iter().any(|a| matches!(a.expr_kind(), ExprKind::ExtensionFunctionApp { .. })) { self.hit("ext:nested"); }
                self.ext_detail(&n, args);
                if let Some(pos) = EXT_FUNCS.iter().position(|f| *f == n) { let s: &'a str = EXT_FUNCS[pos]; if !self.ext_names.contains(&s) { self.ext_names.push(s); } }
                for a in args.iter() { self.visit(a, depth + 1, facts, in_if, false); }
            }
            ExprKind::GetAttr { expr, attr } => {
                self.node("getAttr");
                if !parent_getattr {
                    let (base, chain) = chain_of(e);
                    let d = chain.len() as u64;
                    self.max_chain = self.max_chain.max(d);
                    self.hit(match d { 1 => "getAttr:chain1", 2 => "getAttr:chain2", 3 => "getAttr:chain3", _ => "getAttr:chain4plus" });
                    self.hit(match base.expr_kind() {
                        ExprKind::Var(Var::Principal) => "getAttr:base_principal",
                        ExprKind::Var(Var::Resource) => "getAttr:base_resource",
                        ExprKind::Var(Var::Context) => "getAttr:base_context",
                        ExprKind::Var(Var::Action) => "getAttr:base_action",
                        _ => "getAttr:base_other",
                    });
                }
                let g = self.guarded_attr(facts, expr, attr);
                self.hit(if g { "getAttr:guarded" } else { "getAttr:unguarded" });
                self.visit(expr, depth + 1, facts, in_if, true);
            }
            ExprKind::HasAttr { expr, .. } => {
                self.node("hasAttr");
                self.hit("hasAttr:single");
                self.visit(expr, depth + 1, facts, in_if, false);
            }
            ExprKind::ExtHasAttr { expr, attrs } => {
                self.node("extHasAttr");
                self.hit(if attrs.len() <= 2 { "hasAttr:path2" } else { "hasAttr:path3plus" });
                self.visit(expr, depth + 1, facts, in_if, false);
            }
            ExprKind::Like { expr, pattern } => {
                self.node("like");
                let els = pattern.get_elems();
                let wild = els.iter().filter(|p| matches!(p, PatternElem::Wildcard)).count();
                if els.is_empty() { self.hit("like:empty"); }
                if wild == 0 { self.hit("like:no_wildcard"); } else { self.hit("like:wildcard"); }
                if wild >= 2 { self.hit("like:multi_wildcard"); }
                if wild == els.len() && wild > 0 { self.hit("like:only_wildcard"); }
                if wild > 0 && els.len() > 1 {
                    let lead = matches!(els.first(), Some(PatternElem::Wildcard));
                    let trail = matches!(els.last(), Some(PatternElem::Wildcard));
                    if lead { self.hit("like:leading_wildcard"); }
                    if trail { self.hit("like:trailing_wildcard"); }
                    if els[1..els.len() - 1].iter().any(|p| matches!(p, PatternElem::Wildcard)) { self.hit("like:infix_wildcard"); }
                }
                if els.windows(2).any(|w| matches!((w[0], w[1]), (PatternElem::Wildcard, PatternElem::Wildcard))) { self.hit("like:consecutive_wildcards"); }
                if els.iter().any(|p| matches!(p, PatternElem::Char('*'))) { self.hit("like:escaped_star"); }
                self.visit(expr, depth + 1, facts, in_if, false);
            }
            ExprKind::Is { expr, .. } => {
                self.node("is");
                self.visit(expr, depth + 1, facts, in_if, false);
            }
            ExprKind::Set(elems) => {
                self.node("set");
                let n = elems.len() as u64;
                self.max_set = self.max_set.max(n);
                self.hit(if n == 0 { "set:empty" } else { "set:nonempty" });
                if n >= 4 { self.hit("set:size_ge4"); }
                if elems.iter().any(|x| matches!(x.expr_kind(), ExprKind::Set(_))) { self.hit("set:nested_set"); }
                if elems.iter().any(|x| matches!(x.expr_kind(), ExprKind::Record(_))) { self.hit("set:with_record"); }
                for x in elems.iter() { self.visit(x, depth + 1, facts, in_if, false); }
            }
            ExprKind::Record(map) => {
                self.node("record");
                let n = map.len() as u64;
                self.max_record = self.max_record.max(n);
                self.hit(if n == 0 { "record:empty" } else { "record:nonempty" });
                if n >= 4 { self.hit("record:size_ge4"); }
                if map.values().any(|x| matches!(x.expr_kind(), ExprKind::Record(_))) { self.hit("record:nested_record"); }
                if map.values().any(|x| matches!(x.expr_kind(), ExprKind::Set(_))) { self.hit("record:with_set"); }
                for x in map.values() { self.visit(x, depth + 1, facts, in_if, false); }
            }
            #[allow(unreachable_patterns)]
            _ => self.node("other"),
        }
    }

    // arithmetic details for `Neg`; binary arithmetic goes through `arith_bin`
    fn arith_neg(&mut self, e: &Expr) {
        if let ExprKind::UnaryApp { arg, .. } = e.expr_kind() {
            if let Some(CV::Val(v)) = const_long(arg) {
                self.hit("arith:const_foldable");
                if near_bound(v) { self.hit("arith:near_bound_operand"); }
                if matches!(const_long(e), Some(CV::Overflow)) { self.hit("arith:const_overflow"); }
            }
        }
    }
    fn arith_bin(&mut self, a: &Expr, b: &Expr, e: &Expr) {
        let (ca, cb) = (const_long(a), const_long(b));
        for c in [&ca, &cb] {
            if let Some(CV::Val(v)) = c { if near_bound(*v) { self.hit("arith:near_bound_operand"); } }
        }
        if let (Some(CV::Val(_)), Some(CV::Val(_))) = (&ca, &cb) {
            self.hit("arith:const_foldable");
            if matches!(const_long(e), Some(CV::Overflow)) { self.hit("arith:const_overflow"); }
        }
        let is_arith = |x: &Expr| matches!(x.expr_kind(), ExprKind::BinaryApp { op: BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul, .. } | ExprKind::UnaryApp { op: UnaryOp::Neg, .. });
        if is_arith(a) || is_arith(b) { self.hit("arith:nested"); }
    }

    fn ext_detail(&mut self, name: &str, args: &[Expr]) {
        let ctor = matches!(name, "ip" | "decimal" | "datetime" | "duration");
        if !ctor { return; }
        let Some(arg) = args.first() else { return };
        let ExprKind::Lit(Literal::String(s)) = arg.expr_kind() else { self.hit("ext:ctor_dynamic_arg"); return };
        match name {
            "ip" => {
                self.hit(if s.contains(':') { "ext:ip_lit_v6" } else { "ext:ip_lit_v4" });
                if s.contains('/') { self.hit("ext:ip_lit_cidr"); }
            }
            "decimal" => {
                if s.starts_with('-') { self.hit("ext:decimal_lit_negative"); }
                if s.split('.').nth(1).map(|f| f.len() == 4).unwrap_or(false) { self.hit("ext:decimal_lit_max_precision"); }
            }
            "datetime" => {
                if let Some(t) = s.find('T') {
                    self.hit("ext:datetime_lit_time");
                    if s[t..].contains(['+', '-']) { self.hit("ext:datetime_lit_offset"); }
                }
            }
            _ => {
                if s.starts_with('-') { self.hit("ext:duration_lit_negative"); }
                // unit groups: maximal alphabetic runs ("1d2h", "3ms")
                let mut units = 0;
                let mut prev_alpha = false;
                for c in s.chars() { let a = c.is_ascii_alphabetic(); if a && !prev_alpha { units += 1; } prev_alpha = a; }
                if units >= 2 { self.hit("ext:duration_lit_multi_unit"); }
            }
        }
    }
}

// ------------------------------------------------------------------------------------------------
// Per-input analysis
// ------------------------------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct Opts { validate: bool, symcc: bool, dump: usize }

const T_ANNOT_FREE: u8 = 1; const T_STATIC: u8 = 2; const T_STRICT: u8 = 4;
const T_SYM_ANY: u8 = 8; const T_SYM_ALL: u8 = 16; const T_PANIC: u8 = 64; const T_DECODE: u8 = 128;

fn tclass(t: &Type) -> &'static str {
    match t {
        Type::Never => "string", // not producible by a schema; folded
        Type::Bool(_) => "bool", Type::Long => "long", Type::String => "string",
        Type::Entity(_) => "entity", Type::Set { .. } => "set", Type::Record { .. } => "record",
        Type::ExtensionType { name } => match name.to_string().as_str() {
            "ipaddr" => "ext:ipaddr", "decimal" => "ext:decimal", "datetime" => "ext:datetime",
            "duration" => "ext:duration", _ => "ext:other",
        },
    }
}

/// Walk an attribute type: counts the class of every attribute (`pre` = "s:attr" or "s:ctx_attr"),
/// optional attributes, set element classes, empty/nested records. Returns the record depth.
fn walk_attrs(attrs: &cedar_policy_core::validator::types::Attributes, ctx: bool, depth: u64, sc: &mut [u32], max_depth: &mut u64) {
    let pre = if ctx { "s:ctx_attr" } else { "s:attr" };
    let mut n = 0;
    for (_, at) in attrs.iter() {
        n += 1;
        if at.is_required { if !ctx { sc[fid("s:required_attr")] += 1; } } else { sc[fid(if ctx { "s:ctx_optional_attr" } else { "s:optional_attr" })] += 1; }
        walk_type(&at.attr_type, pre, ctx, depth, sc, max_depth);
    }
    if n == 0 && depth > 0 { sc[fid("s:empty_record")] += 1; }
}
fn walk_type(t: &Type, pre: &str, ctx: bool, depth: u64, sc: &mut [u32], max_depth: &mut u64) {
    sc[fid(&format!("{pre}:{}", tclass(t)))] += 1;
    match t {
        Type::Record { attrs, .. } => {
            *max_depth = (*max_depth).max(depth + 1);
            if depth + 1 >= 2 { sc[fid(if ctx { "s:ctx_nested_record" } else { "s:nested_record" })] += 1; }
            walk_attrs(attrs, ctx, depth + 1, sc, max_depth);
        }
        Type::Set { element_type: Some(el) } => {
            sc[fid(&format!("s:set_of:{}", tclass(el)))] += 1;
            walk_type(el, pre, ctx, depth, sc, max_depth);
        }
        _ => {}
    }
}

/// Longest chain in a (transitively closed) membership relation: `up[i]` = the nodes above `i`.
fn longest_chain(up: &[Vec<usize>]) -> u64 {
    fn go(i: usize, up: &[Vec<usize>], memo: &mut Vec<Option<u64>>, busy: &mut Vec<bool>) -> u64 {
        if let Some(d) = memo[i] { return d; }
        if busy[i] { return 0; }
        busy[i] = true;
        let d = up[i].iter().map(|&a| 1 + go(a, up, memo, busy)).max().unwrap_or(0);
        busy[i] = false;
        memo[i] = Some(d);
        d
    }
    let mut memo = vec![None; up.len()];
    let mut busy = vec![false; up.len()];
    (0..up.len()).map(|i| go(i, up, &mut memo, &mut busy)).max().unwrap_or(0)
}

fn schema_features(schema: &Schema, sc: &mut [u32], acc: &mut Acc) {
    let vs: &ValidatorSchema = schema.as_ref();
    let ets: Vec<_> = vs.entity_types().collect();
    acc.metric(mid("s:entity_types"), ets.len() as u64);
    let idx: HashMap<_, _> = ets.iter().enumerate().map(|(i, e)| (e.name().clone(), i)).collect();
    let mut up: Vec<Vec<usize>> = vec![vec![]; ets.len()];
    let (mut enums, mut enum_max, mut attrs_max, mut rec_depth, mut tag_types) = (0u64, 0u64, 0u64, 0u64, 0u64);
    let mut namespaces: std::collections::HashSet<String> = Default::default();
    let mut any_attr = false;
    for (i, et) in ets.iter().enumerate() {
        for d in &et.descendants {
            if let Some(&j) = idx.get(d) { if i == j { sc[fid("s:self_member")] += 1; } else { up[j].push(i); } }
        }
        let ns = ns_of(et.name().name());
        if !ns.is_empty() { namespaces.insert(ns); sc[fid("s:namespaced")] += 1; }
        match &et.kind {
            ValidatorEntityTypeKind::Enum(vals) => { enums += 1; enum_max = enum_max.max(vals.len() as u64); sc[fid("s:enum")] += 1; }
            ValidatorEntityTypeKind::External => sc[fid("s:external_entity_type")] += 1,
            ValidatorEntityTypeKind::Standard(_) => {}
        }
        if let Some(t) = et.tag_type() {
            sc[fid("s:tags")] += 1; tag_types += 1;
            sc[fid(&format!("s:tag_type:{}", tclass(t)))] += 1;
            let mut dd = 0; // tag types that are records / sets are walked for their element classes
            if let Type::Record { attrs, .. } = t { walk_attrs(attrs, false, 1, sc, &mut dd); }
            if let Type::Set { element_type: Some(el) } = t { sc[fid(&format!("s:set_of:{}", tclass(el)))] += 1; }
        }
        let n = et.attributes().iter().count() as u64;
        attrs_max = attrs_max.max(n);
        if n > 0 { any_attr = true; }
        walk_attrs(et.attributes(), false, 0, sc, &mut rec_depth);
    }
    acc.metric(mid("s:enum_types"), enums);
    acc.metric(mid("s:enum_values_max"), enum_max);
    acc.metric(mid("s:attrs_max"), attrs_max);
    acc.metric(mid("s:tag_types"), tag_types);
    let hd = longest_chain(&up);
    if up.iter().any(|u| !u.is_empty()) { sc[fid("s:entity_hierarchy")] += 1; }
    if hd >= 2 { sc[fid("s:entity_hierarchy_deep")] += 1; }
    acc.metric(mid("s:entity_hier_depth"), hd);

    // actions
    let acts: Vec<_> = vs.action_ids().collect();
    acc.metric(mid("s:actions"), acts.len() as u64);
    let aidx: HashMap<_, _> = acts.iter().enumerate().map(|(i, a)| (a.name().clone(), i)).collect();
    let mut aup: Vec<Vec<usize>> = vec![vec![]; acts.len()];
    let (mut groups, mut pairs_max, mut ctx_max) = (0u64, 0u64, 0u64);
    let mut ctxs: Vec<&Type> = vec![];
    let mut ctx_depth = 0u64;
    for (i, a) in acts.iter().enumerate() {
        let mut has_desc = false;
        for d in a.descendants() { has_desc = true; if let Some(&j) = aidx.get(d) { aup[j].push(i); } }
        if has_desc { groups += 1; }
        let ns = ns_of(a.name().entity_type().name());
        if !ns.is_empty() { namespaces.insert(ns); }
        if a.is_external() { sc[fid("s:external_action")] += 1; continue; }
        let (np, nr) = (a.principals().count() as u64, a.resources().count() as u64);
        pairs_max = pairs_max.max(np * nr);
        sc[fid(if np == 0 || nr == 0 { "s:applies:empty" } else if np > 1 && nr > 1 { "s:applies:multi_both" }
                else if np > 1 { "s:applies:multi_principal" } else if nr > 1 { "s:applies:multi_resource" }
                else { "s:applies:single" })] += 1;
        if np > 1 { /* also counted in the shape above */ }
        if let Some(t) = a.context_type() {
            if !ctxs.iter().any(|c| **c == *t) { ctxs.push(t); }
            if let Type::Record { attrs, .. } = t {
                let n = attrs.iter().count() as u64;
                ctx_max = ctx_max.max(n);
                if n > 0 { any_attr = true; }
                sc[fid(if n == 0 { "s:ctx:empty" } else { "s:ctx:nonempty" })] += 1;
                walk_attrs(attrs, true, 0, sc, &mut ctx_depth);
            }
        }
    }
    if groups > 0 { sc[fid("s:action_hierarchy")] += 1; }
    let ahd = longest_chain(&aup);
    if ahd >= 2 { sc[fid("s:action_hierarchy_deep")] += 1; }
    acc.metric(mid("s:action_groups"), groups);
    acc.metric(mid("s:action_hier_depth"), ahd);
    acc.metric(mid("s:applies_pairs_max"), pairs_max);
    acc.metric(mid("s:ctx_attrs_max"), ctx_max);
    acc.metric(mid("s:record_depth_max"), rec_depth.max(ctx_depth));
    if ctxs.len() >= 2 { sc[fid("s:ctx:distinct_ge2")] += 1; }
    acc.metric(mid("s:namespaces"), namespaces.len() as u64);
    if !any_attr { sc[fid("s:no_attrs_at_all")] += 1; }
    let envs = schema.request_envs().count() as u64;
    acc.metric(mid("s:request_envs"), envs);
    sc[fid(if envs == 0 { "s:no_env" } else if envs == 1 { "s:single_env" } else { "s:multi_env" })] += 1;
}

fn scope_name(c: &PrincipalOrResourceConstraint, who: &str) -> String {
    let kind = match c {
        PrincipalOrResourceConstraint::Any => "any",
        PrincipalOrResourceConstraint::In(EntityReference::EUID(_)) => "in",
        PrincipalOrResourceConstraint::In(EntityReference::Slot(_)) => "in_slot",
        PrincipalOrResourceConstraint::Eq(EntityReference::EUID(_)) => "eq",
        PrincipalOrResourceConstraint::Eq(EntityReference::Slot(_)) => "eq_slot",
        PrincipalOrResourceConstraint::Is(_) => "is",
        PrincipalOrResourceConstraint::IsIn(_, EntityReference::EUID(_)) => "is_in",
        PrincipalOrResourceConstraint::IsIn(_, EntityReference::Slot(_)) => "is_in_slot",
    };
    format!("scope:{who}:{kind}")
}

fn analyze_entry(data: &[u8], opts: Opts, acc: &mut Acc, isc: &mut Vec<u32>, psc: &mut Vec<u32>) -> u8 {
    let mut tag = 0u8;
    acc.inputs += 1;
    if data.len() < 4 { acc.decode_failed += 1; return T_DECODE; }
    let slen = u32::from_le_bytes([data[0], data[1], data[2], data[3]]) as usize;
    if data.len() < 4 + slen { acc.decode_failed += 1; return T_DECODE; }
    let Ok(schema) = Schema::decode(&data[4..4 + slen]) else { acc.decode_failed += 1; return T_DECODE };
    let Ok(pset) = PolicySet::decode(&data[4 + slen..]) else { acc.decode_failed += 1; return T_DECODE };
    let core: &cedar_policy_core::ast::PolicySet = pset.as_ref();

    // ---- schema
    schema_features(&schema, isc, acc);

    // ---- policy set
    let n_pol = core.policies().count() as u64;
    let n_templates = core.templates().count() as u64; // templates with slots
    let n_static = core.policies().filter(|p| p.is_static()).count() as u64;
    let n_linked = n_pol - n_static;
    acc.metric(mid("i:policies"), n_pol);
    acc.metric(mid("i:templates"), n_templates);
    acc.metric(mid("i:linked"), n_linked);
    if n_pol == 0 { isc[fid("i:no_policies")] += 1; }
    if n_pol >= 2 { isc[fid("i:multi_policy")] += 1; }
    if n_templates > 0 { isc[fid("i:has_template")] += 1; }
    if n_linked > 0 { isc[fid("i:has_linked")] += 1; }
    let annotated = core.all_templates().any(|t| t.annotations().next().is_some());
    if !annotated { isc[fid("i:annotation_free")] += 1; tag |= T_ANNOT_FREE; }
    if n_templates == 0 && n_linked == 0 { isc[fid("i:static")] += 1; tag |= T_STATIC; }

    for pol in core.policies() {
        acc.policies += 1;
        pf_set(psc, if matches!(pol.effect(), cedar_policy_core::ast::Effect::Permit) { "p:permit" } else { "p:forbid" });
        let na = pol.annotations().count() as u64;
        if na > 0 { pf_set(psc, "p:annotated"); }
        acc.metric(mid("p:annotations"), na);
        if pol.is_static() { pf_set(psc, "p:static"); } else {
            pf_set(psc, "p:template_linked");
            match pol.template().slots().count() { 1 => pf_set(psc, "p:slots_1"), 2 => pf_set(psc, "p:slots_2"), _ => {} }
        }
        // scope
        let pc = pol.principal_constraint();
        let rc = pol.resource_constraint();
        let ac = pol.action_constraint();
        psc[fid(&scope_name(pc.as_inner(), "principal"))] += 1;
        psc[fid(&scope_name(rc.as_inner(), "resource"))] += 1;
        let (p_any, r_any) = (matches!(pc.as_inner(), PrincipalOrResourceConstraint::Any), matches!(rc.as_inner(), PrincipalOrResourceConstraint::Any));
        let a_any = matches!(ac, ActionConstraint::Any);
        psc[fid(match ac {
            ActionConstraint::Any => "scope:action:any",
            ActionConstraint::Eq(_) => "scope:action:eq",
            ActionConstraint::In(v) if v.len() <= 1 => "scope:action:in_single",
            _ => "scope:action:in_multi",
        })] += 1;
        if p_any && r_any && a_any { pf_set(psc, "scope:all_any"); }
        if !p_any && !r_any && !a_any { pf_set(psc, "scope:fully_constrained"); }
        acc.metric(mid("p:scope_constrained"), (!p_any as u64) + (!r_any as u64) + (!a_any as u64));

        // condition
        let mut w = Walk { pf: psc, nodes: 0, max_depth: 0, max_chain: 0, max_set: 0, max_record: 0,
                           max_if_depth: 0, ext_names: vec![] };
        let mut conj = 0u64;
        match pol.non_scope_constraints() {
            None => w.hit("cond:none"),
            Some(c) => {
                w.hit("cond:some");
                // top-level conjuncts (a `when` is a conjunct, an `unless` is a negated one)
                let mut stack = vec![c];
                let mut negated = false;
                while let Some(x) = stack.pop() {
                    match x.expr_kind() {
                        ExprKind::And { left, right } => { stack.push(left); stack.push(right); }
                        ExprKind::UnaryApp { op: UnaryOp::Not, .. } => { conj += 1; negated = true; }
                        _ => conj += 1,
                    }
                }
                if conj >= 2 { w.hit("cond:multi_conjunct"); }
                if negated { w.hit("cond:negated_conjunct"); }
                let mut facts = Vec::new();
                w.visit(c, 0, &mut facts, 0, false);
            }
        }
        let (nodes, depth, chain, mset, mrec, ifd, extk) = (w.nodes, w.max_depth, w.max_chain, w.max_set, w.max_record, w.max_if_depth, w.ext_names.len() as u64);
        acc.nodes += nodes;
        acc.metric(mid("p:nodes"), nodes);
        acc.metric(mid("p:depth"), depth);
        acc.metric(mid("p:conjuncts"), conj);
        acc.metric(mid("p:getattr_chain_max"), chain);
        acc.metric(mid("p:set_size_max"), mset);
        acc.metric(mid("p:record_size_max"), mrec);
        acc.metric(mid("p:if_depth"), ifd);
        acc.metric(mid("p:ext_kinds"), extk);
        let lo = reg().node_lo;
        let distinct = psc[lo..lo + NODE_KINDS.len()].iter().filter(|c| **c > 0).count() as u64;
        acc.metric(mid("p:distinct_node_kinds"), distinct);
        acc.flush(psc);
    }

    // ---- validity tags
    if opts.validate {
        let res = Validator::new(schema.clone()).validate(&pset, ValidationMode::Strict);
        if res.validation_passed() {
            isc[fid("i:strict_valid")] += 1; tag |= T_STRICT;
        } else {
            isc[fid("i:strict_invalid")] += 1;
            let mut seen = std::collections::HashSet::new();
            for e in res.validation_errors() {
                let d = format!("{e:?}");
                let k = d.split(|c: char| !c.is_alphanumeric()).next().unwrap_or("?").to_string();
                if seen.insert(k.clone()) { *acc.dynamic.entry(format!("i:val_err:{k}")).or_insert(0) += 1; }
            }
        }
        let mut seen = std::collections::HashSet::new();
        for e in res.validation_warnings() {
            let d = format!("{e:?}");
            let k = d.split(|c: char| !c.is_alphanumeric()).next().unwrap_or("?").to_string();
            if seen.insert(k.clone()) { *acc.dynamic.entry(format!("i:val_warn:{k}")).or_insert(0) += 1; }
        }
    }
    #[cfg(feature = "symcc-compile")]
    if opts.symcc {
        use cedar_policy_symcc::{CompiledPolicy, CompiledSchema};
        match CompiledSchema::new(&schema) {
            Err(_) => { isc[fid("i:symcc_schema_compile_fail")] += 1; isc[fid("i:symcc_none_compiled")] += 1; }
            Ok(cs) => {
                let (mut pairs, mut ok) = (0u64, 0u64);
                for env in schema.request_envs() {
                    for p in pset.policies() {
                        pairs += 1;
                        if CompiledPolicy::compile(p, &env, &cs).is_ok() { ok += 1; }
                    }
                }
                if ok > 0 { isc[fid("i:symcc_any_compiled")] += 1; tag |= T_SYM_ANY; } else { isc[fid("i:symcc_none_compiled")] += 1; }
                if ok == pairs && pairs > 0 { isc[fid("i:symcc_all_compiled")] += 1; tag |= T_SYM_ALL; }
            }
        }
    }
    #[cfg(not(feature = "symcc-compile"))]
    let _ = opts.symcc;
    acc.flush(isc);
    tag
}

fn pf_set(sc: &mut [u32], name: &str) { sc[fid(name)] += 1; }

/// The entries of a batch object (`[u32-le len | entry]` repeated), as slices.
fn frames(data: &[u8]) -> Vec<&[u8]> {
    let mut out = Vec::new();
    let mut pos = 0;
    while pos + 4 <= data.len() {
        let len = u32::from_le_bytes([data[pos], data[pos + 1], data[pos + 2], data[pos + 3]]) as usize;
        pos += 4;
        if pos + len > data.len() { break; }
        out.push(&data[pos..pos + len]);
        pos += len;
    }
    out
}

fn type_str(t: &Type) -> String {
    match t {
        Type::Record { attrs, .. } => format!("{{{}}}", attrs.iter().map(|(k, a)| format!("{k}{}: {}", if a.is_required { "" } else { "?" }, type_str(&a.attr_type))).collect::<Vec<_>>().join(", ")),
        Type::Set { element_type: Some(e) } => format!("Set<{}>", type_str(e)),
        Type::Entity(k) => format!("Entity({k:?})").chars().take(60).collect(),
        other => tclass(other).to_string(),
    }
}
fn schema_summary(schema: &Schema) -> String {
    let vs: &ValidatorSchema = schema.as_ref();
    let mut out = String::new();
    for et in vs.entity_types() {
        let kind = match &et.kind { ValidatorEntityTypeKind::Enum(v) => format!("enum{:?}", v.iter().map(|e| format!("{e:?}")).collect::<Vec<_>>()), ValidatorEntityTypeKind::External => "external".into(), _ => "standard".into() };
        out += &format!("entity {} [{kind}] descendants={:?} attrs={} tags={:?}\n", et.name(), et.descendants.iter().map(|d| d.to_string()).collect::<Vec<_>>(),
            type_str(&Type::Record { attrs: et.attributes().clone(), open_attributes: cedar_policy_core::validator::types::OpenTag::ClosedAttributes }), et.tag_type().map(type_str));
    }
    for a in vs.action_ids() {
        out += &format!("action {} descendants={:?} principals={:?} resources={:?} context={:?}\n", a.name(), a.descendants().map(|d| d.to_string()).collect::<Vec<_>>(),
            a.principals().map(|p| p.to_string()).collect::<Vec<_>>(), a.resources().map(|p| p.to_string()).collect::<Vec<_>>(), a.context_type().map(type_str));
    }
    out + &format!("request_envs={}", schema.request_envs().count())
}

static DUMPED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// Print one decoded input and the features counted for it (a spot check).
fn dump_entry(data: &[u8], a: &Acc, tag: u8) {
    let slen = u32::from_le_bytes([data[0], data[1], data[2], data[3]]) as usize;
    let schema = Schema::decode(&data[4..4 + slen]).unwrap();
    let pset = PolicySet::decode(&data[4 + slen..]).unwrap();
    let r = reg();
    let feats: Vec<String> = (0..r.names.len()).filter(|&i| a.occ[i] > 0).map(|i| format!("{}={}", r.names[i], a.occ[i])).collect();
    let mets: Vec<String> = (0..r.metrics.len()).filter(|&i| a.m_n[i] > 0).map(|i| format!("{}={}", r.metrics[i].0, a.m_sum[i])).collect();
    eprintln!("=================== INPUT tag={tag:#010b}\n--- schema\n{}\n--- policies\n{}\n--- features\n{}\n--- metrics\n{}\n--- dynamic {:?}",
        schema_summary(&schema), pset, feats.join(" "), mets.join(" "), a.dynamic);
}

struct UnitResult { idx: usize, key: String, bytes: usize, acc: Acc, tags: Vec<u8> }

fn process_unit(idx: usize, key: String, data: Vec<u8>, opts: Opts, panics_shown: &std::sync::atomic::AtomicUsize) -> UnitResult {
    let n = reg().names.len();
    let mut acc = Acc::new();
    let (mut isc, mut psc) = (vec![0u32; n], vec![0u32; n]);
    let mut tags = Vec::new();
    for entry in frames(&data) {
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut a = Acc::new();
            let t = analyze_entry(entry, opts, &mut a, &mut isc, &mut psc);
            (a, t)
        }));
        match r {
            Ok((a, t)) => {
                if opts.dump > 0 && DUMPED.fetch_add(1, std::sync::atomic::Ordering::Relaxed) < opts.dump {
                    dump_entry(entry, &a, t);
                }
                acc.merge(&a); tags.push(t);
            }
            Err(p) => {
                isc.iter_mut().for_each(|c| *c = 0);
                psc.iter_mut().for_each(|c| *c = 0);
                acc.inputs += 1; acc.panicked += 1;
                tags.push(T_PANIC);
                if panics_shown.fetch_add(1, std::sync::atomic::Ordering::Relaxed) < 5 {
                    let msg = p.downcast_ref::<String>().cloned().or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_default();
                    eprintln!("feature_hist: analysis panicked on an input of {key}: {msg}");
                }
            }
        }
    }
    UnitResult { idx, key, bytes: data.len(), acc, tags }
}

// ------------------------------------------------------------------------------------------------
// Sources
// ------------------------------------------------------------------------------------------------

#[derive(Parser)]
#[command(name = "feature_hist")]
struct Args {
    /// A local corpus directory: `batch_*.bin` objects and/or single-entry files (`id_*.bin`, `in_*.bin`)
    #[arg(long)]
    local_dir: Option<String>,
    #[arg(long)]
    s3_bucket: Option<String>,
    /// the rep's corpus prefix, e.g. `<root>/<arm>/rep_00/corpus`
    #[arg(long)]
    s3_prefix: Option<String>,
    /// output prefix: writes <out>.json and <out>.tags.bin
    #[arg(long)]
    out: String,
    /// batches per window (a batch holds 1000 inputs)
    #[arg(long, default_value_t = 1)]
    window_batches: usize,
    #[arg(long, default_value_t = 2)]
    threads: usize,
    /// compute the symcc compile tags (needs the symcc-compile feature)
    #[arg(long)]
    symcc: bool,
    /// skip the Rust strict-validator tag (faster)
    #[arg(long)]
    no_validate: bool,
    /// only the first N batches (for tests)
    #[arg(long)]
    limit_batches: Option<usize>,
    /// print the first N decoded inputs (schema, policies, their features) to stderr, for spot checks
    #[arg(long, default_value_t = 0)]
    dump: usize,
    /// single-entry files per unit (batch size of the collect)
    #[arg(long, default_value_t = 1000)]
    unit_inputs: usize,
    /// only the first N inputs of the corpus (the CUT at the probe's attempt count, corpus_cut.py):
    /// the batch that holds input N is cut after it, later batches are not read
    #[arg(long)]
    max_inputs: Option<u64>,
}

type Unit = (usize, String, Vec<u8>);

fn local_units(dir: &str, unit_inputs: usize, limit: Option<usize>, tx: std::sync::mpsc::SyncSender<Unit>) {
    let mut files: Vec<_> = std::fs::read_dir(dir).expect("read corpus dir").filter_map(|e| e.ok())
        .map(|e| e.path()).filter(|p| p.is_file() && p.extension().map(|e| e == "bin").unwrap_or(false)).collect();
    files.sort();
    let mut idx = 0usize;
    let mut group: Vec<Vec<u8>> = vec![];
    let mut gfirst = String::new();
    let mut glast = String::new();
    let flush = |idx: &mut usize, group: &mut Vec<Vec<u8>>, first: &str, last: &str, tx: &std::sync::mpsc::SyncSender<Unit>| {
        if group.is_empty() { return; }
        let mut buf = Vec::new();
        for e in group.drain(..) { buf.extend_from_slice(&(e.len() as u32).to_le_bytes()); buf.extend_from_slice(&e); }
        let _ = tx.send((*idx, format!("{first}..{last}"), buf));
        *idx += 1;
    };
    for p in files {
        if limit.map(|l| idx >= l).unwrap_or(false) { break; }
        let name = p.file_name().unwrap().to_string_lossy().to_string();
        let Ok(data) = std::fs::read(&p) else { eprintln!("cannot read {name}"); continue };
        if name.starts_with("batch_") {
            flush(&mut idx, &mut group, &gfirst, &glast, &tx);
            let _ = tx.send((idx, name, data)); idx += 1;
        } else {
            if group.is_empty() { gfirst = name.clone(); }
            glast = name;
            group.push(data);
            if group.len() >= unit_inputs { flush(&mut idx, &mut group, &gfirst, &glast, &tx); }
        }
    }
    if limit.map(|l| idx < l).unwrap_or(true) { flush(&mut idx, &mut group, &gfirst, &glast, &tx); }
}

#[cfg(feature = "s3")]
fn s3_units(bucket: &str, prefix: &str, limit: Option<usize>, tx: std::sync::mpsc::SyncSender<Unit>) {
    let rt = tokio::runtime::Builder::new_multi_thread().worker_threads(2).enable_all().build().unwrap();
    rt.block_on(async {
        let client = cedar_drt_coverage::experiment::s3::make_client().await;
        let prefix = if prefix.ends_with('/') { prefix.to_string() } else { format!("{prefix}/") };
        let mut keys: Vec<String> = vec![];
        let mut pag = client.list_objects_v2().bucket(bucket).prefix(&prefix).into_paginator().send();
        while let Some(page) = pag.next().await {
            let page = page.expect("s3 list");
            for o in page.contents() { if let Some(k) = o.key() { if k.ends_with(".bin") { keys.push(k.to_string()); } } }
        }
        keys.sort();
        if let Some(l) = limit { keys.truncate(l); }
        // up to 6 GETs in flight, delivered in order
        let mut inflight = std::collections::VecDeque::new();
        let mut it = keys.into_iter().enumerate();
        loop {
            while inflight.len() < 6 {
                let Some((i, k)) = it.next() else { break };
                let (c, b) = (client.clone(), bucket.to_string());
                inflight.push_back(tokio::spawn(async move {
                    let mut last = String::new();
                    for _ in 0..4 {
                        match c.get_object().bucket(&b).key(&k).send().await {
                            Ok(r) => match r.body.collect().await { Ok(by) => return (i, k, by.into_bytes().to_vec()), Err(e) => last = format!("{e:?}") },
                            Err(e) => last = format!("{e:?}"),
                        }
                        tokio::time::sleep(std::time::Duration::from_secs(1)).await;
                    }
                    eprintln!("feature_hist: GET {k} failed: {last}");
                    std::process::exit(3);
                }));
            }
            let Some(h) = inflight.pop_front() else { break };
            let (i, k, d) = h.await.unwrap();
            let name = k.rsplit('/').next().unwrap_or(&k).to_string();
            if tx.send((i, name, d)).is_err() { break; }
        }
    });
}

fn main() {
    let args = Args::parse();
    let opts = Opts { validate: !args.no_validate, symcc: args.symcc, dump: args.dump };
    #[cfg(not(feature = "symcc-compile"))]
    if args.symcc { eprintln!("WARNING: built without the symcc-compile feature: the symcc tags stay 0"); }
    let _ = reg(); // build the registry before the workers start
    let threads = args.threads.max(1);
    let (tx, rx) = std::sync::mpsc::sync_channel::<Unit>(threads * 2);
    let rx = Arc::new(Mutex::new(rx));
    let (rtx, rrx) = std::sync::mpsc::channel::<UnitResult>();
    let shown = Arc::new(std::sync::atomic::AtomicUsize::new(0));

    let (local, s3b, s3p, limit, ui) = (args.local_dir.clone(), args.s3_bucket.clone(), args.s3_prefix.clone(), args.limit_batches, args.unit_inputs);
    // The cut: a relay between the source and the workers that passes the first `max_inputs`
    // inputs only (it truncates the batch that holds the last one, and drops the rest).
    let (tx, cut_relay) = match args.max_inputs {
        None => (tx, None),
        Some(max) => {
            let (stx, srx) = std::sync::mpsc::sync_channel::<Unit>(threads * 2);
            let relay = std::thread::spawn(move || {
                let mut left = max;
                for (i, key, data) in srx {
                    if left == 0 { break; }
                    let n = frames(&data).len() as u64;
                    if n <= left {
                        left -= n;
                        if tx.send((i, key, data)).is_err() { break; }
                    } else {
                        let mut buf = Vec::new();
                        for e in frames(&data).into_iter().take(left as usize) {
                            buf.extend_from_slice(&(e.len() as u32).to_le_bytes());
                            buf.extend_from_slice(e);
                        }
                        let _ = tx.send((i, format!("{key}[..cut]"), buf));
                        break;
                    }
                }
            });
            (stx, Some(relay))
        }
    };
    let producer = std::thread::Builder::new().stack_size(16 << 20).spawn(move || {
        if let Some(d) = local { local_units(&d, ui, limit, tx); }
        else if let (Some(b), Some(p)) = (s3b, s3p) {
            #[cfg(feature = "s3")] { s3_units(&b, &p, limit, tx); }
            #[cfg(not(feature = "s3"))] { let _ = (b, p, tx); eprintln!("built without the s3 feature"); std::process::exit(2); }
        } else { eprintln!("give --local-dir, or --s3-bucket and --s3-prefix"); std::process::exit(2); }
    }).unwrap();
    let mut workers = vec![];
    for _ in 0..threads {
        let (rx, rtx, shown) = (rx.clone(), rtx.clone(), shown.clone());
        workers.push(std::thread::Builder::new().stack_size(256 << 20).spawn(move || {
            loop {
                let job = { rx.lock().unwrap().recv() };
                let Ok((idx, key, data)) = job else { break };
                let r = process_unit(idx, key, data, opts, &shown);
                if rtx.send(r).is_err() { break; }
            }
        }).unwrap());
    }
    drop(rtx);

    // The collector: units come back out of order; merge them in order.
    let mut pending: BTreeMap<usize, UnitResult> = BTreeMap::new();
    let mut next = 0usize;
    let mut tags_out = std::io::BufWriter::new(std::fs::File::create(format!("{}.tags.bin", args.out)).expect("create tags file"));
    let mut windows: Vec<serde_json::Value> = vec![];
    let mut wacc = Acc::new();
    let mut total = Acc::new();
    let mut batches: Vec<serde_json::Value> = vec![];
    let (mut first_input, mut win_first_input, mut win_batches, mut win_lo) = (0u64, 0u64, 0usize, 0usize);
    let mut n_inputs = 0u64;
    use std::io::Write;
    let close_window = |wacc: &mut Acc, windows: &mut Vec<serde_json::Value>, total: &mut Acc, lo: usize, hi: usize, first: u64| {
        let mut j = wacc.json();
        j["w"] = windows.len().into(); j["batch_lo"] = lo.into(); j["batch_hi"] = hi.into(); j["first_input"] = first.into();
        windows.push(j);
        total.merge(wacc);
        *wacc = Acc::new();
    };
    for r in rrx {
        pending.insert(r.idx, r);
        while let Some(u) = pending.remove(&next) {
            tags_out.write_all(&u.tags).unwrap();
            if win_batches == 0 { win_first_input = first_input; win_lo = u.idx; }
            wacc.merge(&u.acc);
            batches.push(serde_json::json!({"key": u.key, "inputs": u.tags.len(), "bytes": u.bytes}));
            n_inputs += u.tags.len() as u64;
            first_input += u.tags.len() as u64;
            win_batches += 1;
            next += 1;
            if win_batches >= args.window_batches.max(1) {
                close_window(&mut wacc, &mut windows, &mut total, win_lo, u.idx + 1, win_first_input);
                win_batches = 0;
            }
        }
    }
    if win_batches > 0 { close_window(&mut wacc, &mut windows, &mut total, win_lo, next, win_first_input); }
    tags_out.flush().unwrap();
    producer.join().ok();
    if let Some(r) = cut_relay { r.join().ok(); }
    for w in workers { w.join().ok(); }
    assert!(pending.is_empty(), "units missing before index {next}");

    let r = reg();
    let doc = serde_json::json!({
        "version": 1,
        "source": { "local_dir": args.local_dir, "s3_bucket": args.s3_bucket, "s3_prefix": args.s3_prefix },
        "window_batches": args.window_batches, "batch_inputs": args.unit_inputs,
        "options": { "validate": opts.validate, "symcc": cfg!(feature = "symcc-compile") && opts.symcc },
        "notes": "common types are inlined and namespaces are folded into names in the corpus schemas (the protobuf is the resolved validator schema); 'unless' is approximated by a negated top-level conjunct",
        "feature_names": r.names, "feature_kinds": String::from_utf8(r.kinds.clone()).unwrap(),
        "metrics": r.metrics.iter().map(|(n, k, l)| serde_json::json!({"name": n, "kind": (*k as char).to_string(), "scale": if *l {"log2"} else {"linear"}})).collect::<Vec<_>>(),
        "hist_buckets": HB,
        "tag_bits": {"annotation_free": 0, "static": 1, "strict_valid": 2, "symcc_any_compiled": 3, "symcc_all_compiled": 4, "analysis_panicked": 6, "decode_failed": 7},
        "n_inputs": n_inputs, "n_batches": batches.len(), "max_inputs": args.max_inputs,
        "tags_file": format!("{}.tags.bin", std::path::Path::new(&args.out).file_name().unwrap().to_string_lossy()),
        "batches": batches,
        "totals": total.json(),
        "windows": windows,
    });
    std::fs::write(format!("{}.json", args.out), serde_json::to_vec(&doc).unwrap()).expect("write json");
    eprintln!("feature_hist: {} inputs in {} batches, {} policies, {} nodes, {} decode failures, {} panics",
              n_inputs, doc["n_batches"], total.policies, total.nodes, total.decode_failed, total.panicked);
}
