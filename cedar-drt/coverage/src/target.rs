use std::fmt;
#[cfg(any(feature = "lean-gen", feature = "symcc"))]
use std::panic::{self, AssertUnwindSafe};

use cedar_policy::{PolicySet, Schema, ValidationMode, Validator};

use crate::ValidationInput;

/// Outcome of running a target on one input.
#[derive(Debug)]
pub enum TargetResult {
    /// Target executed without issue.
    Ok,
    /// Target detected a violation (DRT mismatch, assertion failure).
    /// Contains the panic message for logging/debugging.
    Violation(String),
    /// The input did not exercise the target (for SymCC: no policy compiled under any request
    /// environment). The experiment does not count such an input as valid, does not save it to the
    /// corpus, and does not replay it.
    Skipped,
}

impl TargetResult {
    pub fn is_violation(&self) -> bool {
        matches!(self, Self::Violation(_))
    }
}

impl fmt::Display for TargetResult {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Ok => write!(f, "ok"),
            Self::Violation(msg) => write!(f, "VIOLATION: {msg}"),
            Self::Skipped => write!(f, "skipped"),
        }
    }
}

/// Runs a closure that may panic (e.g., DRT assertion), capturing the panic
/// as a `Violation` and returning `Ok` on success.
#[cfg(any(feature = "lean-gen", feature = "symcc"))]
fn catch_violation(f: impl FnOnce()) -> TargetResult {
    match panic::catch_unwind(AssertUnwindSafe(f)) {
        Ok(()) => TargetResult::Ok,
        Err(payload) => {
            let msg = if let Some(s) = payload.downcast_ref::<&str>() {
                s.to_string()
            } else if let Some(s) = payload.downcast_ref::<String>() {
                s.clone()
            } else {
                "unknown panic".to_string()
            };
            TargetResult::Violation(msg)
        }
    }
}

/// Well-typedness predicate SHARED with the `validation-welltyped-drt` fuzz target's
/// `Corpus::Reject` gate (`cedar_drt_inner::validation_drt::is_well_typed`): an input is
/// "well-typed" iff the Rust strict validator accepts it with **no errors**. Kept
/// identical on both sides so the guided fuzzer and the experiment collect reject
/// exactly the same inputs — "if the corpus would reject it, we reject it too."
pub fn is_well_typed(schema: &Schema, policies: &PolicySet) -> bool {
    Validator::new(schema.clone())
        .validate(policies, ValidationMode::Strict)
        .validation_passed()
}

/// What to do with a generated (Schema, PolicySet) — the "test oracle."
/// Separates generation from execution so any generator can target any oracle.
pub trait Target: Sync {
    fn name(&self) -> &str;
    fn run(&self, input: &ValidationInput) -> TargetResult;
    /// Counters the target keeps across `run` calls, as (name, value), for the throughput and
    /// collect reports. Most targets keep none.
    fn counters(&self) -> Vec<(&'static str, u64)> {
        Vec::new()
    }
}

/// Just runs the Rust validator. No differential comparison. Never panics.
pub struct RustValidation;

impl Target for RustValidation {
    fn name(&self) -> &str {
        "rust-only"
    }

    fn run(&self, input: &ValidationInput) -> TargetResult {
        let validator = Validator::new(input.schema.clone());
        let _result = validator.validate(&input.policies, ValidationMode::Strict);
        TargetResult::Ok
    }
}

/// Differential test: runs both Rust and Lean validators and compares them. This is what the
/// `validation-drt` fuzz target does.
///
/// A VALID input, for the experiment, is one whose schema converted to a `cedar_policy::Schema`
/// and for which the generator produced a policy set: ill-typed policies are valid inputs (the
/// validator's error paths are part of what the target covers). The comparison runs on every input
/// (a mismatch is returned as a `Violation`, which is not a valid input). Whether the Rust strict
/// validator accepted the policies (`is_well_typed`) is only counted (`inputs_strict_valid`) and is
/// tag bit 2 (`strict_valid`) of `feature_hist`; the well-typed arm filters on it before the target
/// runs (`COLLECT_WELLTYPED_ONLY`). The guided arms use the same rule
/// (`cedar_drt_inner::validation_drt::run_and_record`).
#[cfg(feature = "lean-gen")]
pub struct ValidationDrt {
    ffi: cedar_lean_ffi::CedarLeanFfi,
    inputs: std::sync::atomic::AtomicU64,
    inputs_strict_valid: std::sync::atomic::AtomicU64,
    /// Disagreements explained by the known `action` spelling divergence (not violations).
    known_action_spelling: std::sync::atomic::AtomicU64,
}

#[cfg(feature = "lean-gen")]
impl ValidationDrt {
    pub fn new() -> Self {
        Self {
            ffi: cedar_lean_ffi::CedarLeanFfi::new(),
            inputs: Default::default(),
            inputs_strict_valid: Default::default(),
            known_action_spelling: Default::default(),
        }
    }
}

#[cfg(feature = "lean-gen")]
impl Target for ValidationDrt {
    fn name(&self) -> &str {
        "validation-drt"
    }

    fn run(&self, input: &ValidationInput) -> TargetResult {
        use std::sync::atomic::Ordering::Relaxed;
        let ffi = &self.ffi;
        let schema = input.schema.clone();
        let policies = &input.policies;
        self.inputs.fetch_add(1, Relaxed);
        // Non-panicking compare: a mismatch is returned as data (captured +
        // continue), not a panic. Panic unwinding is unreliable here — a
        // Lean-object Drop during unwind double-faults ("failed to initiate
        // panic"), aborting the whole run on the first mismatch.
        use cedar_drt::tests::ValOutcome;
        match cedar_drt::tests::run_val_test_classified(ffi, schema, policies, ValidationMode::Strict) {
            ValOutcome::Agree { strict_valid } => {
                if strict_valid {
                    self.inputs_strict_valid.fetch_add(1, Relaxed);
                }
                TargetResult::Ok
            }
            // Counted apart; an ordinary valid input (as in the guided target).
            ValOutcome::KnownActionSpelling(_) => {
                self.known_action_spelling.fetch_add(1, Relaxed);
                TargetResult::Ok
            }
            ValOutcome::Violation(msg) => TargetResult::Violation(msg),
        }
    }

    fn counters(&self) -> Vec<(&'static str, u64)> {
        use std::sync::atomic::Ordering::Relaxed;
        vec![
            ("inputs_run", self.inputs.load(Relaxed)),
            ("inputs_strict_valid", self.inputs_strict_valid.load(Relaxed)),
            ("known_action_spelling", self.known_action_spelling.load(Relaxed)),
        ]
    }
}

/// Differential test with level-based validation.
/// This is exactly what the `level-validation-drt` fuzz target does.
/// The level is derived per-input from the raw bytes, just as the real
/// fuzz target derives it from the `Unstructured` buffer.
#[cfg(feature = "lean-gen")]
pub struct LevelValidationDrt {
    ffi: cedar_lean_ffi::CedarLeanFfi,
    max_depth: usize,
}

#[cfg(feature = "lean-gen")]
impl LevelValidationDrt {
    pub fn new(max_depth: usize) -> Self {
        Self {
            ffi: cedar_lean_ffi::CedarLeanFfi::new(),
            max_depth,
        }
    }

    fn level_for_input(&self, input: &ValidationInput) -> i32 {
        let byte = input
            .raw_bytes
            .as_ref()
            .and_then(|b| b.last().copied())
            .unwrap_or(0);
        (byte as usize % (self.max_depth + 2)) as i32
    }
}

#[cfg(feature = "lean-gen")]
impl Target for LevelValidationDrt {
    fn name(&self) -> &str {
        "level-validation-drt"
    }

    fn run(&self, input: &ValidationInput) -> TargetResult {
        let ffi = &self.ffi;
        let schema = input.schema.clone();
        let policies = &input.policies;
        let level = self.level_for_input(input);
        catch_violation(|| {
            cedar_drt::tests::run_level_val_test(
                ffi,
                schema,
                policies,
                ValidationMode::Strict,
                level,
            );
        })
    }
}

/// SymCC term DRT: compares SMT asserts produced by Rust and Lean for a given check.
/// Iterates over all request environments in the schema.
#[cfg(feature = "symcc")]
pub struct SymccTermDrt {
    ffi: cedar_lean_ffi::CedarLeanFfi,
    check: SymccCheck,
    /// Inputs run, inputs for which at least one (policy, request env) pair compiled, and the
    /// pairs tried and compiled (see `counters`).
    inputs: std::sync::atomic::AtomicU64,
    inputs_compiled: std::sync::atomic::AtomicU64,
    pairs: std::sync::atomic::AtomicU64,
    pairs_compiled: std::sync::atomic::AtomicU64,
}

/// Which SymCC property to check (single policy set).
#[cfg(feature = "symcc")]
#[derive(Clone, Copy)]
pub enum SymccCheck {
    AlwaysAllows,
    AlwaysDenies,
    NeverErrors,
}

#[cfg(feature = "symcc")]
impl SymccTermDrt {
    pub fn new(check: SymccCheck) -> Self {
        Self {
            ffi: cedar_lean_ffi::CedarLeanFfi::new(),
            check,
            inputs: Default::default(),
            inputs_compiled: Default::default(),
            pairs: Default::default(),
            pairs_compiled: Default::default(),
        }
    }
}

#[cfg(feature = "symcc")]
impl Target for SymccTermDrt {
    fn name(&self) -> &str {
        match self.check {
            SymccCheck::AlwaysAllows => "symcc-term-always-allows",
            SymccCheck::AlwaysDenies => "symcc-term-always-denies",
            SymccCheck::NeverErrors => "symcc-term-never-errors",
        }
    }

    fn run(&self, input: &ValidationInput) -> TargetResult {
        use cedar_drt_inner::symcc::asserts_match_result;
        use cedar_policy_symcc::{
            CompiledPolicy, CompiledPolicySet, CompiledSchema, always_allows_asserts,
            always_denies_asserts, never_errors_asserts,
        };
        use std::sync::atomic::Ordering::Relaxed;

        self.inputs.fetch_add(1, Relaxed);
        let lean_schema = match self.ffi.load_lean_schema_object(&input.schema) {
            Ok(s) => s,
            Err(e) => return TargetResult::Violation(format!("lean failed to load a schema rust accepted: {e:?}")),
        };

        let ffi = &self.ffi;
        let schema = &input.schema;
        let policies = &input.policies;
        let check = self.check;
        // A schema that SymCC cannot compile gives no pair that compiles: the input is skipped.
        let Ok(compiled_schema) = CompiledSchema::new(schema) else {
            return TargetResult::Skipped;
        };

        // COLLECT-AND-CONTINUE (symcc must be kind to crashes): instead of `.unwrap()`/`assert`
        // (which under `panic=abort` hard-crash the whole rep — `catch_violation` can't catch an
        // abort), record each Lean-compile error and each Rust-vs-Lean term mismatch as a
        // violation string and keep going over the remaining (req_env, policy) pairs. `run`
        // returns one `Violation` aggregating them (the collect harness dumps the input so the
        // offending case can be reproduced/minimized), or `Ok` if none.
        let mut violations: Vec<String> = Vec::new();
        // Bound how many we accumulate so a pathologically mismatchy input can't balloon memory /
        // the dumped message (the diffs are huge).
        const MAX_V: usize = 8;
        let (mut pairs, mut compiled_pairs) = (0u64, 0u64);
        for req_env in schema.request_envs() {
            match check {
                SymccCheck::AlwaysAllows | SymccCheck::AlwaysDenies => {
                    pairs += 1;
                    let Ok(compiled) = CompiledPolicySet::compile(policies, &req_env, &compiled_schema) else {
                        continue;
                    };
                    compiled_pairs += 1;
                    let rust_asserts = match check {
                        SymccCheck::AlwaysAllows => always_allows_asserts(&compiled),
                        SymccCheck::AlwaysDenies => always_denies_asserts(&compiled),
                        _ => unreachable!(),
                    };
                    let lean = match check {
                        SymccCheck::AlwaysAllows => {
                            ffi.asserts_of_check_always_allows(policies, lean_schema.clone(), &req_env)
                        }
                        SymccCheck::AlwaysDenies => {
                            ffi.asserts_of_check_always_denies(policies, lean_schema.clone(), &req_env)
                        }
                        _ => unreachable!(),
                    };
                    let lean_asserts = match lean {
                        Ok(Ok(a)) => a,
                        Ok(Err(e)) => { violations.push(format!("[{req_env:?}] lean encode err: {e}")); continue; }
                        Err(e) => { violations.push(format!("[{req_env:?}] lean compile failed: {e}")); continue; }
                    };
                    if let Err(diff) = asserts_match_result(rust_asserts, lean_asserts) {
                        violations.push(format!("[{req_env:?}] {diff}"));
                    }
                }
                SymccCheck::NeverErrors => {
                    for policy in policies.policies() {
                        pairs += 1;
                        let Ok(compiled) = CompiledPolicy::compile(policy, &req_env, &compiled_schema) else {
                            continue;
                        };
                        compiled_pairs += 1;
                        let rust_asserts = never_errors_asserts(&compiled);
                        let lean_asserts = match ffi
                            .asserts_of_check_never_errors(policy, lean_schema.clone(), &req_env)
                        {
                            Ok(Ok(a)) => a,
                            Ok(Err(e)) => { violations.push(format!("[{req_env:?}] lean never_errors encode err: {e}")); continue; }
                            Err(e) => { violations.push(format!("[{req_env:?}] lean never_errors compile failed: {e}")); continue; }
                        };
                        if let Err(diff) = asserts_match_result(rust_asserts, lean_asserts) {
                            violations.push(format!("[{req_env:?}] {diff}"));
                        }
                    }
                }
            }
            if violations.len() >= MAX_V {
                break;
            }
        }
        self.pairs.fetch_add(pairs, Relaxed);
        self.pairs_compiled.fetch_add(compiled_pairs, Relaxed);
        if compiled_pairs > 0 {
            self.inputs_compiled.fetch_add(1, Relaxed);
        }
        if !violations.is_empty() {
            TargetResult::Violation(violations.join("\n----\n"))
        } else if compiled_pairs == 0 {
            TargetResult::Skipped
        } else {
            TargetResult::Ok
        }
    }

    fn counters(&self) -> Vec<(&'static str, u64)> {
        use std::sync::atomic::Ordering::Relaxed;
        vec![
            ("inputs_run", self.inputs.load(Relaxed)),
            ("inputs_compiled", self.inputs_compiled.load(Relaxed)),
            ("pairs_tried", self.pairs.load(Relaxed)),
            ("pairs_compiled", self.pairs_compiled.load(Relaxed)),
        ]
    }
}
