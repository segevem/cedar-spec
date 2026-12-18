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

use cedar_drt::logger::initialize_log;
use cedar_lean_ffi::{CedarLeanFfi, FfiError, LeanSchema};
use cedar_policy::{Authorizer, Policy, PolicySet, RequestEnv, Schema};
use cedar_policy_core::ast::PolicyID;
use cedar_policy_generators::{
    abac::StaticABACPolicy,
    accum, r#gen as weighted_generate, gen_inner,
    hierarchy::{Hierarchy, HierarchyGenerator},
    schema,
    schema_gen::SchemaGen,
    settings::ABACSettings,
};
use cedar_policy_symcc::{
    CedarSymCompiler, CompiledPolicy, CompiledPolicySet, CompiledSchema, Env, WellFormedAsserts,
    err::{EncodeError, Error},
    never_errors_asserts,
    solver::{self, DecisionWithModel, LocalSolver, SolverError, WriterSolver},
    term::Term,
};
use itertools::Itertools;
use libfuzzer_sys::Corpus;
use libfuzzer_sys::arbitrary::{self, Arbitrary, MaxRecursionReached, Unstructured};
use log::{debug, warn};
use std::{
    collections::{BTreeSet, HashSet},
    fmt::Display,
    sync::LazyLock,
};
use tokio::{
    process::Command,
    sync::{Mutex, MutexGuard},
    time::{Duration, timeout},
};

/// Tokio runtime used by all SymCC fuzz targets that need one. Note that it
/// runs tasks on only a single OS thread.
pub static RUNTIME: LazyLock<tokio::runtime::Runtime> = LazyLock::new(|| {
    tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap()
});

/// Create a local solver suited for fuzzing
fn local_solver() -> Result<LocalSolver, String> {
    let path = std::env::var("CVC5").unwrap_or_else(|_| "cvc5".into());
    let mut cmd = Command::new(path);
    // Do not set `tlimit` here and let tokio's `timeout` function handle timeout
    cmd.args(["--lang", "smt"]);
    unsafe {
        cmd.pre_exec(|| {
            // Set memory limit to 1GB before CVC5 starts
            let limit = libc::rlimit {
                rlim_cur: 1024 * 1024 * 1024,
                rlim_max: 1024 * 1024 * 1024,
            };
            libc::setrlimit(libc::RLIMIT_AS, &limit);
            Ok(())
        });
    }
    LocalSolver::from_command(&mut cmd).map_err(|err| err.to_string())
}

pub async fn smtlib_of_check_asserts(
    rust_asserts: &WellFormedAsserts<'_>,
) -> Result<String, String> {
    let mut solver = CedarSymCompiler::new(WriterSolver {
        w: Vec::<u8>::new(),
    })
    .expect("solver construction should succeed");
    match solver.check_sat(rust_asserts).await {
        Ok(_) | Err(Error::SolverUnknown) => {
            Ok(String::from_utf8(std::mem::take(&mut solver.solver_mut().w)).unwrap())
        }
        Err(e) => Err(e.to_string()),
    }
}

#[track_caller]
pub fn lean_smtlib_of_check_asserts(
    rust_asserts: &WellFormedAsserts<'_>,
    lean_ffi: &CedarLeanFfi,
    lean_schema: LeanSchema,
    req_env: &RequestEnv,
) -> Result<String, FfiError> {
    let lean_asserts: Vec<_> = rust_asserts
        .asserts()
        .iter()
        .map(|assert| assert.clone().into())
        .collect();
    debug!("Lean asserts: {lean_asserts:#?}");
    lean_ffi.smtlib_of_check_asserts(&lean_asserts, lean_schema, req_env)
}

#[track_caller]
pub fn assert_smtlib_scripts_match<E1: Display>(
    rust_smtlib: Result<String, E1>,
    lean_smtlib: Result<String, FfiError>,
) {
    match (rust_smtlib, lean_smtlib) {
        (Ok(rust), Ok(lean)) => {
            similar_asserts::assert_eq!(rust, lean, "Rust:\n{rust}\nLean:\n{lean}")
        }
        (Ok(_), Err(e)) => panic!("Lean encoding should succeed: {e}"),
        (Err(e), Ok(_)) => panic!("Rust encoding should succeed: {e}"),
        (Err(_), Err(FfiError::LeanBackendError(_))) => {}
        (Err(_), Err(lean_err)) => panic!("Unexpected error from Lean FFI: {lean_err}"),
    }
}

#[track_caller]
pub fn assert_that_asserts_match(
    rust_asserts: WellFormedAsserts<'_>,
    lean_asserts: impl IntoIterator<Item = Term>,
) {
    let lean_asserts = lean_asserts.into_iter().collect::<BTreeSet<_>>();
    let rust_asserts = BTreeSet::from_iter(rust_asserts.asserts().as_ref().iter().cloned());

    if lean_asserts != rust_asserts {
        // we have a DRT failure, just need to determine the most helpful way to report it

        // first check whether the pretty-printed representations of both Term lists are equal.
        // if there's a discrepancy, it will be easier to debug if we look at the difference
        // between pretty-printed representations.
        let pretty_lean_asserts = lean_asserts.iter().join("\n");
        let pretty_rust_asserts = rust_asserts.iter().join("\n");
        similar_asserts::assert_eq!(pretty_lean_asserts, pretty_rust_asserts);

        // if we get here, the Terms are not equal but their pretty-printed representations are.
        // The discrepancy must be in the parts of the Term structures that aren't represented
        // in the pretty-printed part, e.g., type information.
        similar_asserts::assert_eq!(
            lean_asserts,
            rust_asserts,
            "\n\nLean terms:\n{pretty_lean_asserts}\n\nRust terms:\n{pretty_rust_asserts}\n\n",
        );
    }
}

/// Like [`assert_that_asserts_match`], but returns the difference as `Err` instead of panicking,
/// so that the coverage experiment (which is built to abort on a panic) can record a mismatch as
/// a violation and carry on. `Ok(())` when the Rust and Lean assert sets are equal.
pub fn asserts_match_result(
    rust_asserts: WellFormedAsserts<'_>,
    lean_asserts: impl IntoIterator<Item = Term>,
) -> Result<(), String> {
    let lean_asserts = lean_asserts.into_iter().collect::<BTreeSet<_>>();
    let rust_asserts = BTreeSet::from_iter(rust_asserts.asserts().as_ref().iter().cloned());
    if lean_asserts == rust_asserts {
        return Ok(());
    }
    let pretty_lean = lean_asserts.iter().join("\n");
    let pretty_rust = rust_asserts.iter().join("\n");
    Err(format!(
        "symcc assert-set mismatch (Lean and Rust term structures differ)\n\
         Lean terms:\n{pretty_lean}\n\nRust terms:\n{pretty_rust}"
    ))
}

/// How one input fared in the never-errors comparison.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct NeverErrorsOutcome {
    /// (policy, request environment) pairs tried.
    pub pairs: u64,
    /// Pairs that compiled, and so were compared.
    pub compiled: u64,
    /// The disagreements and Lean errors found, one message each (at most `MAX_VIOLATIONS`: the
    /// comparison of the input stops there). Empty when Rust and Lean agree.
    pub violations: Vec<String>,
}

/// How many disagreements one input's comparison collects before it stops (their messages are
/// large).
const MAX_VIOLATIONS: usize = 8;

impl NeverErrorsOutcome {
    /// Whether at least one pair compiled. This is what makes an input count as valid in the
    /// SymCC experiment, for every arm.
    pub fn compiled_any(&self) -> bool {
        self.compiled > 0
    }
}

/// The never-errors comparison for every policy of `policyset`, under every request environment of
/// `schema`: the Rust and Lean asserts must be equal. The order (environment outside, policy
/// inside) is the one the experiment's `SymccTermDrt` replay uses, so that a logged input replays
/// the same way.
pub fn run_never_errors_drt(
    ffi: &CedarLeanFfi,
    schema: &Schema,
    lean_schema: &LeanSchema,
    compiled_schema: &CompiledSchema,
    policyset: &PolicySet,
) -> NeverErrorsOutcome {
    let mut out = NeverErrorsOutcome::default();
    'envs: for req_env in schema.request_envs() {
        for policy in policyset.policies() {
            out.pairs += 1;
            let Ok(cp) = CompiledPolicy::compile(policy, &req_env, compiled_schema) else {
                continue;
            };
            out.compiled += 1;
            let rust_asserts = never_errors_asserts(&cp);
            // Lean must succeed on the post-typecheck policy that `CompiledPolicy::compile`
            // accepted; if it does not, or if the asserts differ, that is a finding. It is
            // collected, not panicked on: a panic ends the whole libFuzzer process.
            let lean_asserts = match ffi.asserts_of_check_never_errors(policy, lean_schema.clone(), &req_env) {
                Ok(Ok(a)) => a,
                Ok(Err(e)) => {
                    out.violations.push(format!("[{req_env:?}] lean never_errors encode err: {e}"));
                    continue;
                }
                Err(e) => {
                    out.violations.push(format!("[{req_env:?}] lean never_errors compile failed: {e}"));
                    continue;
                }
            };
            if let Err(diff) = asserts_match_result(rust_asserts, lean_asserts) {
                out.violations.push(format!("[{req_env:?}] {diff}"));
            }
            if out.violations.len() >= MAX_VIOLATIONS {
                break 'envs;
            }
        }
    }
    out
}

/// Record the outcome of one input in the guided log: the pairs, the attempt, and, if at least one
/// pair compiled and Rust and Lean agreed, the replayable input. A disagreement is recorded as a
/// finding (`validation_drt::record_violation`) and the input is NOT logged: the corpus, and its
/// coverage replay, hold only agreeing inputs.
fn log_outcome(schema: &Schema, policyset: &PolicySet, outcome: NeverErrorsOutcome) {
    crate::guided_log::note_pairs(outcome.pairs, outcome.compiled);
    if !outcome.violations.is_empty() {
        crate::validation_drt::record_violation(schema, policyset, &outcome.violations.join("\n----\n"));
        crate::guided_log::note_attempt();
        return;
    }
    // The valid count must be raised before the snapshot that note_attempt may take.
    if outcome.compiled_any() {
        crate::guided_log::log_input(&crate::validation_drt::encode_replayable(schema, policyset));
    }
    crate::guided_log::note_attempt();
}

/// Load `schema` into Lean. A schema that Rust accepted and Lean does not is a finding: recorded
/// (with an empty policy set), not panicked on.
fn load_lean_schema_or_record(ffi: &CedarLeanFfi, schema: &Schema) -> Option<LeanSchema> {
    match ffi.load_lean_schema_object(schema) {
        Ok(s) => Some(s),
        Err(e) => {
            crate::validation_drt::record_violation(
                schema,
                &PolicySet::new(),
                &format!("lean failed to load a schema rust accepted: {e:?}"),
            );
            None
        }
    }
}

/// The guided `symcc-term-drt-never-errors` target body (the plain baseline arm). It counts an
/// attempt per input, runs the comparison, and, with `CEDAR_FUZZ_LOG_DIR` set, logs the input for
/// the experiment's drain when it compiled, so the replayed corpus holds only inputs that exercise
/// the symbolic compiler. It never rejects, so libFuzzer explores unsteered.
pub fn fuzz_never_errors<const MAX_REQUEST_ENVS: MaxRequestEnvs>(
    input: SinglePolicyFuzzTargetInput<MAX_REQUEST_ENVS>,
) {
    initialize_log();
    let Ok((schema, policyset)) = input.into_inputs_as_pset() else {
        crate::guided_log::note_attempt();
        return;
    };
    let lean_ffi = CedarLeanFfi::new();
    let Some(lean_schema) = load_lean_schema_or_record(&lean_ffi, &schema) else {
        crate::guided_log::note_attempt();
        return;
    };
    let Ok(compiled_schema) = CompiledSchema::new(&schema) else {
        crate::guided_log::note_attempt();
        return;
    };
    let outcome = run_never_errors_drt(&lean_ffi, &schema, &lean_schema, &compiled_schema, &policyset);
    log_outcome(&schema, &policyset, outcome);
}

/// As [`fuzz_never_errors`], but the target rejects (`Corpus::Reject`) every input the Rust strict
/// validator rejects (`validation_drt::is_well_typed`, the predicate of the validation
/// experiment), so that libFuzzer keeps and mutates only well-typed, and so compilable, inputs.
pub fn fuzz_never_errors_welltyped<const MAX_REQUEST_ENVS: MaxRequestEnvs>(
    input: SinglePolicyFuzzTargetInput<MAX_REQUEST_ENVS>,
) -> Corpus {
    initialize_log();
    let Ok((schema, policyset)) = input.into_inputs_as_pset() else {
        crate::guided_log::note_attempt();
        return Corpus::Reject;
    };
    if !crate::validation_drt::is_well_typed(&schema, &policyset) {
        crate::guided_log::note_attempt();
        return Corpus::Reject;
    }
    let lean_ffi = CedarLeanFfi::new();
    let Some(lean_schema) = load_lean_schema_or_record(&lean_ffi, &schema) else {
        crate::guided_log::note_attempt();
        return Corpus::Reject;
    };
    let Ok(compiled_schema) = CompiledSchema::new(&schema) else {
        crate::guided_log::note_attempt();
        return Corpus::Reject;
    };
    let outcome = run_never_errors_drt(&lean_ffi, &schema, &lean_schema, &compiled_schema, &policyset);
    log_outcome(&schema, &policyset, outcome);
    Corpus::Keep
}

/// The never-errors comparison on what the derived generators produced: a schema and some policies
/// valid for it. Each policy is an input of its own (the schema, and a policy set holding that
/// policy), the same unit as the handwritten targets use, so it is counted and logged on its own.
/// `generated` is `None` when the generators found no schema. This is the body of the targets on
/// the derived generators, which differ only in where the generators' draws come from.
#[cfg(feature = "specimen-gen")]
pub fn fuzz_never_errors_generated(generated: Option<cedar_lean_ffi::Generated>) {
    use crate::validation_drt::count;
    let Some(generated) = generated else {
        count("no_schema");
        crate::guided_log::note_attempt();
        return;
    };
    count("schema");
    for _ in &generated.undecodable {
        count("undecodable_policy");
    }
    let schema = generated.schema;
    crate::validation_drt::log_schema(&schema);
    let lean_ffi = CedarLeanFfi::new();
    let Some(lean_schema) = load_lean_schema_or_record(&lean_ffi, &schema) else {
        for _ in &generated.policies {
            if crate::guided_log::random_phase_spent() {
                break;
            }
            count("policy");
            crate::guided_log::note_attempt();
        }
        return;
    };
    let compiled_schema = CompiledSchema::new(&schema).ok();
    if compiled_schema.is_none() {
        count("compiled_schema_failed");
    }
    for policyset in generated.policies {
        // The random phase of a hybrid target makes exactly K1 attempts.
        if crate::guided_log::random_phase_spent() {
            break;
        }
        count("policy");
        let Some(compiled_schema) = compiled_schema.as_ref() else {
            crate::guided_log::note_attempt();
            continue;
        };
        let outcome = run_never_errors_drt(&lean_ffi, &schema, &lean_schema, compiled_schema, &policyset);
        if outcome.compiled_any() {
            count("policy_compiled");
        }
        log_outcome(&schema, &policyset, outcome);
    }
}

/// The body of the hybrid SymCC target (`symcc-term-drt-never-errors-specimen-hybrid-normalized`) on
/// one input: the same as `symcc-term-drt-never-errors-specimen-guided-normalized`'s.
#[cfg(feature = "specimen-gen")]
pub fn fuzz_never_errors_specimen_bytes(data: &[u8]) {
    cedar_drt::logger::initialize_log();
    crate::validation_drt::count("input");
    let (size, budget, count) = crate::validation_drt::SPECIMEN_BYTES_PARAMS;
    let generated = CedarLeanFfi::new()
        .generate_schema_policies_from_bytes(data, size, budget, count)
        .expect("the derived generators failed");
    fuzz_never_errors_generated(generated);
}

/// The schema, after the measurement hook (`validation_drt::log_schema`) has seen it.
fn logged(schema: Schema) -> Schema {
    crate::validation_drt::log_schema(&schema);
    schema
}

/// Limit on the number of request envs the schema may define. We also do not
/// allow the number of _actions_ to exceed that number, even in schemas that
/// comply with the request env limit (e.g., because most actions have no
/// `appliesTo` and therefore no request envs).  As of this writing, Lean
/// performance for many targets is cubic in the number of actions / request
/// envs, just considering that `ActionSchema.validateWellFormed` is at least
/// quadratic in the number of actions (if actions have "large" ancestor lists)
/// and that we call it once per request env.
pub type MaxRequestEnvs = usize;

/// Settings shared by all SymCC fuzz targets that use `FuzzTargetInput`s
/// declared in this file.
///
/// See comments on the `MaxRequestEnvs` type.
const fn settings(max_request_envs: MaxRequestEnvs) -> ABACSettings {
    ABACSettings {
        max_depth: 3,
        max_width: 3,
        total_action_request_env_limit: max_request_envs,
        max_actions: max_request_envs,
        ..ABACSettings::type_directed()
    }
}

/// Input to SymCC fuzz targets that need a single policy.
///
/// See comments on the `MaxRequestEnvs` type.
#[derive(Debug, Clone)]
pub struct SinglePolicyFuzzTargetInput<const MAX_REQUEST_ENVS: MaxRequestEnvs> {
    /// generated schema
    schema: schema::Schema,
    /// generated policy
    policy: StaticABACPolicy,
}

impl<const MAX_REQUEST_ENVS: MaxRequestEnvs> SinglePolicyFuzzTargetInput<MAX_REQUEST_ENVS> {
    /// Get the `cedar_policy::Schema` and `cedar_policy::Policy` that were generated
    pub fn into_inputs(self) -> Result<(Schema, Policy), cedar_policy::SchemaError> {
        Ok((
            logged(Schema::try_from(self.schema)?),
            self.policy.into_static_policy(),
        ))
    }

    /// Get the `cedar_policy::Schema` and singleton `cedar_policy::PolicySet` that were generated
    pub fn into_inputs_as_pset(self) -> Result<(Schema, PolicySet), cedar_policy::SchemaError> {
        Ok((
            logged(Schema::try_from(self.schema)?),
            self.policy.into_policy_set(),
        ))
    }
}

impl<'a, const MAX_REQUEST_ENVS: MaxRequestEnvs> Arbitrary<'a>
    for SinglePolicyFuzzTargetInput<MAX_REQUEST_ENVS>
{
    fn arbitrary(u: &mut Unstructured<'a>) -> arbitrary::Result<Self> {
        let schema = schema::Schema::arbitrary(settings(MAX_REQUEST_ENVS), u)?;
        let hierarchy = schema.arbitrary_hierarchy(u)?;
        let policy = schema.arbitrary_static_policy(&hierarchy, u)?;

        Ok(Self { schema, policy })
    }

    fn try_size_hint(
        depth: usize,
    ) -> std::result::Result<(usize, Option<usize>), MaxRecursionReached> {
        Ok(arbitrary::size_hint::and_all(&[
            schema::Schema::arbitrary_size_hint(depth)?,
            HierarchyGenerator::size_hint(depth),
        ]))
    }
}

fn arbitrary_policies(
    schema: &schema::Schema,
    hierarchy: &Hierarchy,
    u: &mut Unstructured<'_>,
) -> arbitrary::Result<Vec<StaticABACPolicy>> {
    let len = weighted_generate!(u,
        1 => 0, // very rarely, try the empty-policyset case
        0 => 1, // other targets cover the single-policy case
        50 => 2,
        40 => 3,
        30 => 4,
        20 => 5,
        10 => 6,
        8 => 7,
        6 => 8,
        4 => 9,
        2 => 10
    );
    let mut policies: Vec<StaticABACPolicy> = Vec::with_capacity(len);
    for _ in 0..len {
        policies.push(schema.arbitrary_static_policy(hierarchy, u)?);
    }
    // we want to ensure that the policies all have unique IDs.
    // this will be a list of policy IDs that we have seen (and will ensure there are no duplicates of)
    let mut seen = HashSet::with_capacity(policies.len());
    // to avoid mutating-while-iterating, we collect a list of updates we need to make:
    // an entry in `updates` indicates we need to update the policy at the given index to have the given policy ID.
    let mut updates: Vec<(usize, PolicyID)> = Vec::new();
    for (idx, id) in policies.iter().map(|p| p.0.id()).enumerate() {
        if !seen.insert(id.clone()) {
            // If we've seen this ID already, we need to change it.
            // We'll do this by appending `_{idx}` to the ID.
            let mut new_id = format!("{id}_{idx}");
            while !seen.insert(PolicyID::from_string(new_id.clone())) {
                // uh-oh -- the policyid we just tried is _also_ already-seen.
                // we'll try again by appending `*` to the ID.
                new_id.push('*');
            }
            // the above loop can run at most `policies.len()` iterations.
            // now that it's done, we know that `new_id` is unique, and we've marked it as `seen`.
            // we will assign it to the policy that originally had the conflicting ID.
            updates.push((idx, PolicyID::from_string(new_id)));
        }
    }
    // now apply the updates
    for (idx, id) in updates {
        policies[idx].0.set_id(id);
    }
    Ok(policies)
}

/// Input to SymCC fuzz targets that need a single policyset (containing 0 or more policies).
///
/// See comments on the `MaxRequestEnvs` type.
#[derive(Debug, Clone)]
pub struct SinglePolicySetFuzzTargetInput<const MAX_REQUEST_ENVS: MaxRequestEnvs> {
    /// generated schema
    schema: schema::Schema,
    /// generated policyset
    pset: Vec<StaticABACPolicy>,
}

impl<const MAX_REQUEST_ENVS: MaxRequestEnvs> SinglePolicySetFuzzTargetInput<MAX_REQUEST_ENVS> {
    /// Get the `cedar_policy::Schema` and `cedar_policy::PolicySet` that were generated
    pub fn into_inputs(self) -> Result<(Schema, PolicySet), cedar_policy::SchemaError> {
        Ok((
            logged(Schema::try_from(self.schema)?),
            PolicySet::from_policies(self.pset.into_iter().map(|p| p.into_static_policy()))
                .expect("creating a policyset from the generated policies should not fail"),
        ))
    }
}

impl<'a, const MAX_REQUEST_ENVS: MaxRequestEnvs> Arbitrary<'a>
    for SinglePolicySetFuzzTargetInput<MAX_REQUEST_ENVS>
{
    fn arbitrary(u: &mut Unstructured<'a>) -> arbitrary::Result<Self> {
        let schema = schema::Schema::arbitrary(settings(MAX_REQUEST_ENVS), u)?;
        let hierarchy = schema.arbitrary_hierarchy(u)?;
        let pset = arbitrary_policies(&schema, &hierarchy, u)?;

        Ok(Self { schema, pset })
    }

    fn try_size_hint(
        depth: usize,
    ) -> std::result::Result<(usize, Option<usize>), MaxRecursionReached> {
        Ok(arbitrary::size_hint::and_all(&[
            schema::Schema::arbitrary_size_hint(depth)?,
            HierarchyGenerator::size_hint(depth),
        ]))
    }
}

/// Input to SymCC fuzz targets that need two individual policies.
///
/// See comments on the `MaxRequestEnvs` type.
#[derive(Debug, Clone)]
pub struct TwoPolicyFuzzTargetInput<const MAX_REQUEST_ENVS: MaxRequestEnvs> {
    /// generated schema
    schema: schema::Schema,
    /// generated policy
    policy1: StaticABACPolicy,
    /// generated policy
    policy2: StaticABACPolicy,
}

impl<const MAX_REQUEST_ENVS: MaxRequestEnvs> TwoPolicyFuzzTargetInput<MAX_REQUEST_ENVS> {
    /// Get the `cedar_policy::Schema` and both `cedar_policy::Policy`s that were generated
    pub fn into_inputs(self) -> Result<(Schema, Policy, Policy), cedar_policy::SchemaError> {
        Ok((
            logged(Schema::try_from(self.schema)?),
            self.policy1.into_static_policy(),
            self.policy2.into_static_policy(),
        ))
    }

    /// Get the `cedar_policy::Schema` and both singleton `cedar_policy::PolicySet`s that were generated
    pub fn into_inputs_as_psets(
        self,
    ) -> Result<(Schema, PolicySet, PolicySet), cedar_policy::SchemaError> {
        let mut pset1 = PolicySet::new();
        pset1
            .add(self.policy1.into_static_policy())
            .expect("creating a singleton policyset should not fail");
        let mut pset2 = PolicySet::new();
        pset2
            .add(self.policy2.into_static_policy())
            .expect("creating a singleton policyset should not fail");
        Ok((logged(Schema::try_from(self.schema)?), pset1, pset2))
    }
}

impl<'a, const MAX_REQUEST_ENVS: MaxRequestEnvs> Arbitrary<'a>
    for TwoPolicyFuzzTargetInput<MAX_REQUEST_ENVS>
{
    fn arbitrary(u: &mut Unstructured<'a>) -> arbitrary::Result<Self> {
        let schema = schema::Schema::arbitrary(settings(MAX_REQUEST_ENVS), u)?;
        let hierarchy = schema.arbitrary_hierarchy(u)?;
        let policy1 = schema.arbitrary_static_policy(&hierarchy, u)?;
        let policy2 = schema.arbitrary_static_policy(&hierarchy, u)?;

        Ok(Self {
            schema,
            policy1,
            policy2,
        })
    }

    fn try_size_hint(
        depth: usize,
    ) -> std::result::Result<(usize, Option<usize>), MaxRecursionReached> {
        Ok(arbitrary::size_hint::and_all(&[
            schema::Schema::arbitrary_size_hint(depth)?,
            HierarchyGenerator::size_hint(depth),
        ]))
    }
}

/// Input to SymCC fuzz targets that need two policysets (each containing 0 or more policies).
///
/// See comments on the `MaxRequestEnvs` type.
#[derive(Debug, Clone)]
pub struct TwoPolicySetFuzzTargetInput<const MAX_REQUEST_ENVS: MaxRequestEnvs> {
    /// generated schema
    schema: schema::Schema,
    /// generated policyset
    pset1: Vec<StaticABACPolicy>,
    /// generated policyset
    pset2: Vec<StaticABACPolicy>,
}

impl<const MAX_REQUEST_ENVS: MaxRequestEnvs> TwoPolicySetFuzzTargetInput<MAX_REQUEST_ENVS> {
    /// Get the `cedar_policy::Schema` and both `cedar_policy::PolicySet`s that were generated
    pub fn into_inputs(self) -> Result<(Schema, PolicySet, PolicySet), cedar_policy::SchemaError> {
        Ok((
            logged(Schema::try_from(self.schema)?),
            PolicySet::from_policies(self.pset1.into_iter().map(|p| p.into_static_policy()))
                .expect("creating a policyset from the generated policies should not fail"),
            PolicySet::from_policies(self.pset2.into_iter().map(|p| p.into_static_policy()))
                .expect("creating a policyset from the generated policies should not fail"),
        ))
    }
}

impl<'a, const MAX_REQUEST_ENVS: MaxRequestEnvs> Arbitrary<'a>
    for TwoPolicySetFuzzTargetInput<MAX_REQUEST_ENVS>
{
    fn arbitrary(u: &mut Unstructured<'a>) -> arbitrary::Result<Self> {
        let schema = schema::Schema::arbitrary(settings(MAX_REQUEST_ENVS), u)?;
        let hierarchy = schema.arbitrary_hierarchy(u)?;
        let pset1 = arbitrary_policies(&schema, &hierarchy, u)?;
        let pset2 = arbitrary_policies(&schema, &hierarchy, u)?;

        Ok(Self {
            schema,
            pset1,
            pset2,
        })
    }

    fn try_size_hint(
        depth: usize,
    ) -> std::result::Result<(usize, Option<usize>), MaxRecursionReached> {
        Ok(arbitrary::size_hint::and_all(&[
            schema::Schema::arbitrary_size_hint(depth)?,
            HierarchyGenerator::size_hint(depth),
        ]))
    }
}

/// For DRT purposes we use a wrapper around `LocalSolver` that allows us to
/// also inspect the raw model if we want
pub struct WrappedLocalSolver {
    pub solver: LocalSolver,
    /// Copy of the raw model generated by the most recent call to `check_sat_with_model()`.
    ///
    /// If `check_sat_with_model()` returned anything other than `Ok(Sat)`, or
    /// if `check_sat_with_model()` has never been called, this will be `None`.
    pub raw_model: Option<String>,
}

impl WrappedLocalSolver {
    fn new(solver: LocalSolver) -> Self {
        Self {
            solver,
            raw_model: None,
        }
    }
}

impl solver::Solver for WrappedLocalSolver {
    fn smtlib_input(&mut self) -> &mut (dyn tokio::io::AsyncWrite + Unpin + Send) {
        self.solver.smtlib_input()
    }
    async fn enable_models(&mut self) -> Result<(), SolverError> {
        self.solver.enable_models().await
    }
    async fn check_sat(&mut self) -> Result<solver::Decision, SolverError> {
        self.solver.check_sat().await
    }
    async fn check_sat_with_model(&mut self) -> Result<solver::DecisionWithModel, SolverError> {
        let dec = self.solver.check_sat_with_model().await?;
        if let DecisionWithModel::Sat { model } = &dec {
            self.raw_model = Some(model.clone());
        }
        Ok(dec)
    }
}

pub struct SymCCWithUsageLimit {
    pub symcc: CedarSymCompiler<WrappedLocalSolver>,
    /// Maximum number of `CedarSymCompiler` calls (more specifically, calls of
    /// `get_solver()`, not all of which are actual solver interactions) before
    /// we kill the solver process and start a new one
    usage_count: usize,
}

impl SymCCWithUsageLimit {
    const SOLVER_USAGE_LIMIT: usize = 10_000;

    /// Kill the solver process and start new one. Automatically called after
    /// `SOLVER_USAGE_LIMIT` calls, but can also be called manually if the
    /// solver is in a bad state.
    pub async fn restart(&mut self) {
        let _ = self.symcc.solver_mut().solver.clean_up().await;
        self.symcc = new_symcc();
        self.usage_count = 0;
    }
}

fn new_symcc() -> CedarSymCompiler<WrappedLocalSolver> {
    let solver = local_solver().expect("CVC5 should exist");
    CedarSymCompiler::new(WrappedLocalSolver::new(solver))
        .expect("CedarSymCompiler construction should succeed")
}

static SOLVER: LazyLock<Mutex<SymCCWithUsageLimit>> = LazyLock::new(|| {
    Mutex::new(SymCCWithUsageLimit {
        symcc: new_symcc(),
        usage_count: 0,
    })
});

pub async fn get_solver() -> MutexGuard<'static, SymCCWithUsageLimit> {
    let mut guard = SOLVER.lock().await;
    guard.usage_count += 1;
    if guard.usage_count >= SymCCWithUsageLimit::SOLVER_USAGE_LIMIT {
        guard.restart().await;
    }
    guard
}

/// Solver timeout used for `get_cex()`
const TIMEOUT_DUR: Duration = Duration::from_secs(300);

pub enum CexError {
    /// Successfully executed, but no counterexample because the property holds
    NoCex,
    /// Known benign error that fuzz testing should ignore
    Benign,
    /// Solver time out. This is expected on some inputs, but fuzz target need
    /// to handle this by restarting the solver process.
    Timeout,
}

/// Run the given future (producing `Result<Option<Env>>`), and return the
/// counterexample if one was successfully generated.
///
/// Panics on unexpected errors. Expected errors, timeouts, and successful queries
/// which do not produce a counter example are forwarded as `Err` results.
/// These should not generally cause a fuzz target to fail. Callers should
/// handle timeouts by restarting the solver process if they intend to make any
/// subsequent queries.
pub async fn get_cex(
    f: impl Future<Output = cedar_policy_symcc::err::Result<Option<Env>>>,
) -> Result<Env, CexError> {
    match timeout(TIMEOUT_DUR, f).await {
        Ok(Ok(None)) => Err(CexError::NoCex), // successfully executed, no counterexample because the property holds
        Ok(Ok(Some(cex))) => Ok(cex),
        Err(err) => {
            // Exceeded timeout for solver. Skip this and continue testing, it
            // should still be reported as a slow-unit since out solver timeout
            // is longer than libfuzzers default (10s, I think).
            debug!(
                "found a slow unit (solver took more than {secs:.2} sec) probably worth investigating: {err}",
                secs = TIMEOUT_DUR.as_secs_f32()
            );
            Err(CexError::Timeout)
        }
        Ok(Err(Error::SolverError(err))) => panic!("solver failed: {err}"),
        Ok(Err(Error::EncodeError(EncodeError::EncodeStringFailed(_))))
        | Ok(Err(Error::EncodeError(EncodeError::EncodePatternFailed(_)))) => {
            // Encoding errors are benign -- SMTLIB doesn't support full unicode
            // but our generators generate full unicode
            Err(CexError::Benign)
        }
        Ok(Err(err)) => panic!("{err}"), // other errors are unexpected
    }
}

/// Return the `Decision` produced by the Cedar (Rust) authorizer on the given
/// `policies` given a concrete `Env`
pub fn reproduce(env: &Env, policies: &PolicySet) -> cedar_policy::Decision {
    Authorizer::new()
        .is_authorized(&env.request, policies, &env.entities)
        .decision()
}

pub trait ValidationTask: Sync {
    type RawInput: Send + Sync + Display;
    type CompiledInput: Send;

    /// Constructs a `CompiledInput` from the specified `RawInput`.
    fn compile(
        &self,
        schema: &CompiledSchema,
        env: &RequestEnv,
        raw_input: &Self::RawInput,
    ) -> Result<Self::CompiledInput, Box<Error>>;

    /// Executes this task.
    fn execute(
        &self,
        compiler: &mut CedarSymCompiler<LocalSolver>,
        input: &Self::CompiledInput,
    ) -> impl std::future::Future<Output = Result<bool, Error>> + Send;

    /// Checks that when this task is performed on input that successfully compiles, it either times out or produces a value.
    fn check_ok(
        &self,
        schema: Schema,
        raw_input: Self::RawInput,
    ) -> impl std::future::Future<Output = Result<(), Box<Error>>> + Send {
        async move {
            // Use LocalSolver::cvc5_with_args to remove the timeout.
            let solver = LocalSolver::cvc5_with_args(Vec::<String>::new())
                .map_err(|e| Box::new(e.into()))?;
            let mut compiler = CedarSymCompiler::new(solver)?;
            let check_result = self
                .check_ok_inner(&mut compiler, &schema, &raw_input)
                .await;
            // Ensure the solver process is reaped.
            let clean_up_result = compiler.solver_mut().clean_up().await;
            let check_result = match check_result {
                Ok(_) => Ok(()),
                // SMT-LIB only supports a limited set of unicode
                Err(err)
                    if matches!(
                        err.as_ref(),
                        Error::EncodeError(EncodeError::EncodePatternFailed(_))
                            | Error::EncodeError(EncodeError::EncodeStringFailed(_))
                    ) =>
                {
                    Ok(())
                }
                Err(err) => Err(err),
            };
            check_result?;
            clean_up_result.map_err(|e| Box::new(e.into()))
        }
    }

    fn check_ok_inner(
        &self,
        compiler: &mut CedarSymCompiler<LocalSolver>,
        schema: &Schema,
        raw_input: &Self::RawInput,
    ) -> impl std::future::Future<Output = Result<(), Box<Error>>> + Send {
        async move {
            // As with policy compilation below, we warn-and-skip if this fails.
            let Ok(compiled_schema) = CompiledSchema::new(schema) else {
                warn!("Schema compilation failed for schema generated by our generators");
                return Ok(());
            };
            for env in schema.request_envs() {
                // Compilation should succeed for inputs generated by our generators, but for now if compilation returns an error we just warn-and-skip.
                let Ok(compiled_input) = self.compile(&compiled_schema, &env, raw_input) else {
                    warn!(
                        "Compilation failed for input generated by our generators:\n\nschema:\n<as of this writing, no good way to print a cedar_policy::Schema object>\n\nenv:\n({p}, {a}, {r})\n\npolicies:\n{raw_input}\n",
                        p = env.principal(),
                        a = env.action(),
                        r = env.resource()
                    );
                    continue;
                };
                // Perform the verification check; timeout after one second.
                let result = tokio::time::timeout(
                    std::time::Duration::from_secs(1),
                    self.execute(compiler, &compiled_input),
                )
                .await;
                // Allow timeouts.
                if let Ok(result) = result {
                    // The task should produce a value; propagate the error
                    result?;
                }
            }
            Ok(())
        }
    }
}

/// A SymCC verification task that is performed on a single policy set.
pub enum PolicySetTask {
    CheckAlwaysAllows,
    CheckAlwaysDenies,
}

impl ValidationTask for PolicySetTask {
    type RawInput = PolicySet;
    type CompiledInput = CompiledPolicySet;

    fn compile(
        &self,
        schema: &CompiledSchema,
        env: &RequestEnv,
        raw_input: &Self::RawInput,
    ) -> Result<Self::CompiledInput, Box<Error>> {
        CompiledPolicySet::compile(raw_input, env, schema).map_err(Box::new)
    }

    async fn execute(
        &self,
        compiler: &mut CedarSymCompiler<LocalSolver>,
        input: &Self::CompiledInput,
    ) -> Result<bool, Error> {
        match self {
            Self::CheckAlwaysAllows => compiler.check_always_allows_opt(input).await,
            Self::CheckAlwaysDenies => compiler.check_always_denies_opt(input).await,
        }
    }
}

/// A SymCC verification task that is performed on a single policy.
pub enum PolicyTask {
    CheckNeverErrors,
}

impl ValidationTask for PolicyTask {
    type RawInput = Policy;
    type CompiledInput = CompiledPolicy;

    fn compile(
        &self,
        schema: &CompiledSchema,
        env: &RequestEnv,
        raw_input: &Self::RawInput,
    ) -> Result<Self::CompiledInput, Box<Error>> {
        CompiledPolicy::compile(raw_input, env, schema).map_err(Box::new)
    }

    async fn execute(
        &self,
        compiler: &mut CedarSymCompiler<LocalSolver>,
        input: &Self::CompiledInput,
    ) -> Result<bool, Error> {
        match self {
            Self::CheckNeverErrors => compiler.check_never_errors_opt(input).await,
        }
    }
}

/// A SymCC verification task that is performed on a pair of policy sets.
pub enum PolicySetPairTask {
    CheckImplies,
    CheckEquivalent,
    CheckDisjoint,
}

pub struct PolicySetPair {
    pub pset1: PolicySet,
    pub pset2: PolicySet,
}

impl Display for PolicySetPair {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        writeln!(
            f,
            "pset1:\n{pset1}\n\npset2:\n{pset2}\n",
            pset1 = self.pset1,
            pset2 = self.pset2
        )
    }
}

impl ValidationTask for PolicySetPairTask {
    type RawInput = PolicySetPair;
    type CompiledInput = (CompiledPolicySet, CompiledPolicySet);

    fn compile(
        &self,
        schema: &CompiledSchema,
        env: &RequestEnv,
        raw_input: &Self::RawInput,
    ) -> Result<Self::CompiledInput, Box<Error>> {
        Ok((
            CompiledPolicySet::compile(&raw_input.pset1, env, schema)?,
            CompiledPolicySet::compile(&raw_input.pset2, env, schema)?,
        ))
    }

    async fn execute(
        &self,
        compiler: &mut CedarSymCompiler<LocalSolver>,
        (pset1, pset2): &Self::CompiledInput,
    ) -> Result<bool, Error> {
        match self {
            PolicySetPairTask::CheckImplies => compiler.check_implies_opt(pset1, pset2).await,
            PolicySetPairTask::CheckEquivalent => compiler.check_equivalent_opt(pset1, pset2).await,
            PolicySetPairTask::CheckDisjoint => compiler.check_disjoint_opt(pset1, pset2).await,
        }
    }
}
