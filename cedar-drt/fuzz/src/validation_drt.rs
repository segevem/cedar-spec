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

use cedar_drt::{
    logger::{TOTAL_MSG, initialize_log},
    tests::{ValOutcome, run_val_test_classified},
};

use cedar_lean_ffi::CedarLeanFfi;
use cedar_policy::{PolicySet, Schema, ValidationMode, Validator};

use cedar_policy_generators::{
    abac::ABACPolicy, hierarchy::HierarchyGenerator, schema, schema_gen::SchemaGen,
    settings::ABACSettings,
};
use cedar_testing::cedar_test_impl::time_function;
use libfuzzer_sys::Corpus;
use libfuzzer_sys::arbitrary::{self, Arbitrary, Unstructured};
use log::{debug, info, warn};

/// Measurement hook: with `DRT_SCHEMA_LOG` set to a file, append every `DRT_SCHEMA_LOG_EVERY`-th
/// schema a target tests (default every one) to it, as a Cedar JSON schema on one line.
pub fn log_schema(schema: &Schema) {
    use std::io::Write;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::{Mutex, OnceLock};
    static FILE: OnceLock<Option<(Mutex<std::fs::File>, u64)>> = OnceLock::new();
    static COUNT: AtomicU64 = AtomicU64::new(0);
    let Some((file, every)) = FILE.get_or_init(|| {
        let path = std::env::var("DRT_SCHEMA_LOG").ok()?;
        let every = std::env::var("DRT_SCHEMA_LOG_EVERY").ok().and_then(|v| v.parse().ok()).unwrap_or(1);
        let f = std::fs::OpenOptions::new().create(true).append(true).open(path).ok()?;
        Some((Mutex::new(f), every))
    }) else {
        return;
    };
    if COUNT.fetch_add(1, Ordering::Relaxed) % every != 0 {
        return;
    }
    if let Ok(frag) = schema.as_ref().to_json_schema() {
        if let Ok(line) = serde_json::to_string(&frag) {
            let _ = writeln!(file.lock().unwrap(), "{line}");
        }
    }
}

/// Whether the Rust strict validator accepts `policies` with no errors. The coverage experiment's
/// well-typed filter (`cedar-drt/coverage/src/target.rs`, `is_well_typed`) must stay the same
/// predicate, so that the guided fuzzer and the experiment reject exactly the same inputs.
pub fn is_well_typed(schema: &Schema, policies: &PolicySet) -> bool {
    Validator::new(schema.clone())
        .validate(policies, ValidationMode::Strict)
        .validation_passed()
}

/// Encode `(schema, policies)` as `[schema_len:u32-le | schema-proto | policies-proto]`, the
/// framing of the experiment's corpus, so that the experiment can replay what a guided run counted
/// as valid through the coverage-instrumented binary.
pub fn encode_replayable(schema: &Schema, policies: &PolicySet) -> Vec<u8> {
    use cedar_policy::proto::traits::Protobuf;
    let schema_bytes = schema.encode().expect("schema encodes");
    let policy_bytes = policies.encode().expect("policies encode");
    let mut out = Vec::with_capacity(4 + schema_bytes.len() + policy_bytes.len());
    out.extend_from_slice(&(schema_bytes.len() as u32).to_le_bytes());
    out.extend_from_slice(&schema_bytes);
    out.extend_from_slice(&policy_bytes);
    out
}

/// Start of every guided validation target: the stats thread and the at-exit flush of
/// `guided_log` (once per process).
pub fn start_guided_log() {
    static INIT: std::sync::Once = std::sync::Once::new();
    INIT.call_once(crate::guided_log::install_stats_at_exit);
}

/// Record a Rust-vs-Lean disagreement on `(schema, policies)` (see `guided_log::record_violation`):
/// it is a finding, kept for the experiment's results, and it must not end the run.
pub fn record_violation(schema: &Schema, policies: &PolicySet, message: &str) {
    use cedar_policy::proto::traits::Protobuf;
    let schema_bytes = schema.encode().unwrap_or_default();
    let policy_bytes = policies.encode().unwrap_or_default();
    crate::guided_log::record_violation(message, &schema_bytes, &policy_bytes);
}

/// As [`record_violation`], for a disagreement the action-spelling check explains (counted apart
/// as `known_action_spelling`, not a violation; see `tests::run_val_test_classified`).
pub fn record_known_action_spelling(schema: &Schema, policies: &PolicySet, message: &str) {
    use cedar_policy::proto::traits::Protobuf;
    let schema_bytes = schema.encode().unwrap_or_default();
    let policy_bytes = policies.encode().unwrap_or_default();
    crate::guided_log::record_known_action_spelling(message, &schema_bytes, &policy_bytes);
}

/// Run the Rust-vs-Lean comparison on one `(schema, policies)` input and record it for the
/// coverage experiment, the same way for every validation arm. The comparison runs on every input
/// (a mismatch on an input the validator rejects is a bug too). An input is VALID, and is logged
/// for the experiment's drain, iff its schema converted to a `cedar_policy::Schema` (callers only
/// get here with one) and the generator produced a policy set: ill-typed policies are valid inputs
/// (the validator's error paths are part of what the target covers). Whether the Rust strict
/// validator accepted the policies is only a per-input property (`strict_valid`, tag bit 2 of
/// `feature_hist`), counted in the stats (`guided_log::note_strict_valid`); the well-typed arms
/// filter on it before they get here (`fuzz_target_welltyped`). Every input is an attempt.
///
/// A DISAGREEMENT does not panic (a panic aborts the whole libFuzzer process, and with it the rest
/// of a long rep): it is recorded (`record_violation`: counted, and its input saved when
/// `CEDAR_FUZZ_VIOLATION_DIR` is set), the input is an attempt that is NOT valid and NOT logged, so
/// the corpus, and the coverage replay of it, never holds a disagreeing input. A disagreement that
/// is the known `action` spelling divergence (Lean substitutes the action literal for `action`
/// before typechecking, Rust keeps the variable, and Rust accepts the policies with the literal
/// substituted) is counted as `known_action_spelling` (a few inputs saved), not as a violation, and the input stays
/// an ordinary valid input.
fn run_and_record(def_impl: &CedarLeanFfi, schema: Schema, policyset: &PolicySet) -> bool {
    count("input");
    let (res, total_dur) = time_function(|| {
        run_val_test_classified(def_impl, schema.clone(), policyset, ValidationMode::Strict)
    });
    info!("{}{}", TOTAL_MSG, total_dur.as_nanos());
    match res {
        ValOutcome::Agree { strict_valid } => {
            if strict_valid {
                crate::guided_log::note_strict_valid();
            }
        }
        ValOutcome::KnownActionSpelling(msg) => {
            // The known Lean-vs-Rust `action` spelling divergence: counted apart and a few inputs
            // saved, but not a violation. The input is an ordinary valid input (Rust rejects it,
            // like any ill-typed policy), so it is logged to the corpus as usual.
            count("known_action_spelling");
            record_known_action_spelling(&schema, policyset, &msg);
        }
        ValOutcome::Violation(msg) => {
            count("violation");
            record_violation(&schema, policyset, &msg);
            crate::guided_log::note_attempt();
            return false;
        }
    }
    count("valid");
    // The valid count must be raised before the snapshot that note_attempt may take.
    crate::guided_log::log_input(&encode_replayable(&schema, policyset));
    crate::guided_log::note_attempt();
    true
}

/// Input for validation DRT fuzz targets
#[derive(Debug, Clone)]
pub struct FuzzTargetInput<const TYPE_DIRECTED: bool> {
    /// generated schema
    pub schema: schema::Schema,
    /// generated policy
    pub policy: ABACPolicy,
}

impl<const TYPE_DIRECTED: bool> FuzzTargetInput<TYPE_DIRECTED> {
    pub const fn settings() -> ABACSettings {
        ABACSettings {
            enable_additional_attributes: true,
            ..if TYPE_DIRECTED {
                ABACSettings::type_directed()
            } else {
                ABACSettings::undirected()
            }
        }
    }
}

impl<'a, const TYPE_DIRECTED: bool> Arbitrary<'a> for FuzzTargetInput<TYPE_DIRECTED> {
    fn arbitrary(u: &mut Unstructured<'a>) -> arbitrary::Result<Self> {
        let schema: schema::Schema = schema::Schema::arbitrary(Self::settings(), u)?;
        let hierarchy = schema.arbitrary_hierarchy(u)?;
        let policy = schema.arbitrary_policy(&hierarchy, u)?;
        Ok(Self { schema, policy })
    }

    fn try_size_hint(
        depth: usize,
    ) -> arbitrary::Result<(usize, Option<usize>), arbitrary::MaxRecursionReached> {
        Ok(arbitrary::size_hint::and_all(&[
            schema::Schema::arbitrary_size_hint(depth)?,
            HierarchyGenerator::size_hint(depth),
            schema::Schema::arbitrary_policy_size_hint(&Self::settings(), depth),
        ]))
    }
}

pub fn fuzz_target<const TYPE_DIRECTED: bool>(input: FuzzTargetInput<TYPE_DIRECTED>) {
    initialize_log();
    start_guided_log();
    let def_impl = CedarLeanFfi::new();

    // generate a schema
    let Ok(schema) = Schema::try_from(input.schema) else {
        count("no_schema");
        crate::guided_log::note_no_schema();
        crate::guided_log::note_attempt();
        return;
    };
    debug!("Schema: {:?}", schema);
    log_schema(&schema);

    // generate a policy
    let policyset = input.policy.into_policy_set();
    debug!("Policies: {policyset}");

    // run the policy through both validators and compare the result
    run_and_record(&def_impl, schema, &policyset);
}

/// As [`fuzz_target`], but the target rejects (`Corpus::Reject`) every input the Rust strict
/// validator rejects (`is_well_typed`, the experiment's predicate of a valid input), so that
/// libFuzzer keeps and mutates only well-typed inputs. The rejected inputs do not reach Lean.
pub fn fuzz_target_welltyped<const TYPE_DIRECTED: bool>(
    input: FuzzTargetInput<TYPE_DIRECTED>,
) -> Corpus {
    initialize_log();
    start_guided_log();
    let Ok(schema) = Schema::try_from(input.schema) else {
        crate::guided_log::note_no_schema();
        crate::guided_log::note_attempt();
        return Corpus::Reject;
    };
    log_schema(&schema);
    let policyset = input.policy.into_policy_set();
    if !is_well_typed(&schema, &policyset) {
        crate::guided_log::note_attempt();
        return Corpus::Reject;
    }
    let def_impl = CedarLeanFfi::new();
    run_and_record(&def_impl, schema, &policyset);
    Corpus::Keep
}

/// `fuzz_target_specimen`, with the generators' draws read from the fuzzer's input (Basalt's
/// `FuzzGen`) rather than from a seed, so that coverage guides the generators' choices.
#[cfg(feature = "specimen-gen")]
pub fn fuzz_target_specimen_bytes(data: &[u8]) {
    fuzz_target_specimen_bytes_with(data, None)
}

/// The size, request-environment budget and policy count of the byte-driven Specimen targets.
pub const SPECIMEN_BYTES_PARAMS: (u32, u32, u32) = (8, 8, 4);

/// `fuzz_target_specimen_bytes`, with the rewinding/extending run when `flags` is given (bit 0
/// rewinds failed branches, bit 1 extends the input past its end).
#[cfg(feature = "specimen-gen")]
pub fn fuzz_target_specimen_bytes_with(data: &[u8], flags: Option<u32>) {
    initialize_log();
    start_guided_log();
    let def_impl = CedarLeanFfi::new();
    let (size, budget, npolicies) = SPECIMEN_BYTES_PARAMS;
    let generated = match flags {
        None => def_impl.generate_schema_policies_from_bytes(data, size, budget, npolicies),
        Some(f) => def_impl.generate_schema_policies_from_bytes_t(data, size, budget, npolicies, f),
    };
    let Some(generated) = generated.expect("the derived generators failed") else {
        count("no_schema");
        crate::guided_log::note_no_schema();
        crate::guided_log::note_attempt();
        return;
    };
    let schema = generated.schema;
    debug!("Schema: {:?}", schema);
    log_schema(&schema);
    for e in generated.undecodable {
        warn!("generated policy not decoded by Rust: {e}");
    }
    for policyset in generated.policies {
        // The random phase of a hybrid target makes exactly K1 attempts.
        if crate::guided_log::random_phase_spent() {
            break;
        }
        // The experiment's unguided derived arm drops empty policy sets before they become inputs
        // (`DerivedGenerator`), so they are not attempts here either.
        if policyset.is_empty() {
            continue;
        }
        debug!("Policies: {policyset}");
        run_and_record(&def_impl, schema.clone(), &policyset);
    }
}

/// Validation DRT on inputs from the generators Specimen derives from the relational specification:
/// a schema, and policies valid for it, drawn by Lean from `seed`. Every policy is valid by
/// construction (`validate_generated`), so this checks that Rust agrees with Lean on valid inputs.
#[cfg(feature = "specimen-gen")]
pub fn fuzz_target_specimen(seed: u64) {
    initialize_log();
    start_guided_log();
    let def_impl = CedarLeanFfi::new();
    let (size, budget, npolicies) = (8, 8, 4);
    let Some(generated) = def_impl
        .generate_schema_policies(seed, size, budget, npolicies)
        .expect("the derived generators failed")
    else {
        count("no_schema");
        crate::guided_log::note_no_schema();
        crate::guided_log::note_attempt();
        return;
    };
    let schema = generated.schema;
    debug!("Schema: {:?}", schema);
    log_schema(&schema);
    for e in generated.undecodable {
        warn!("generated policy not decoded by Rust: {e}");
    }
    for policyset in generated.policies {
        // The experiment's unguided derived arm drops empty policy sets before they become inputs
        // (`DerivedGenerator`), so they are not attempts here either.
        if policyset.is_empty() {
            continue;
        }
        debug!("Policies: {policyset}");
        run_and_record(&def_impl, schema.clone(), &policyset);
    }
}

/// Measurement hook: with `DRT_STATS` set, `count` tallies named events and prints the tallies to
/// stderr every `DRT_STATS` (a number, default 2000) calls of `count("input")`.
pub fn count(name: &'static str) {
    use std::collections::BTreeMap;
    use std::sync::{Mutex, OnceLock};
    static STATS: OnceLock<Option<(Mutex<BTreeMap<&'static str, u64>>, u64)>> = OnceLock::new();
    let Some((tallies, every)) = STATS.get_or_init(|| {
        let v = std::env::var("DRT_STATS").ok()?;
        Some((Mutex::new(BTreeMap::new()), v.parse().unwrap_or(2000)))
    }) else {
        return;
    };
    let mut t = tallies.lock().unwrap();
    let n = t.entry(name).or_insert(0);
    *n += 1;
    if name == "input" && *n % every == 0 {
        eprintln!("DRT_STATS {t:?}");
    }
}
