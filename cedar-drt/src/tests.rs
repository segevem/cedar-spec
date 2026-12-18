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

use cedar_testing::cedar_test_impl::{
    CedarTestImplementation, ErrorComparisonMode, TestResult, TestValidationResult,
    ValidationComparisonMode, time_function,
};

use cedar_policy::{
    AuthorizationError, Authorizer, Entities, Expression, PolicySet, Request, Response, Schema,
    ValidationError, ValidationMode, ValidationResult, Validator, eval_expression, ffi,
};

use itertools::Itertools;
use libfuzzer_sys::arbitrary::{self, Unstructured};
use log::info;
use miette::miette;
use std::collections::HashSet;

/// Times for cedar-policy authorization and validation.
pub const RUST_AUTH_MSG: &str = "rust_auth (ns) : ";
pub const RUST_VALIDATION_MSG: &str = "rust_validation (ns) : ";
pub const RUST_ENT_VALIDATION_MSG: &str = "rust_entity_validation (ns) : ";
pub const RUST_REQ_VALIDATION_MSG: &str = "rust_request_validation (ns) : ";

pub fn run_eval_test(
    custom_impl: &impl CedarTestImplementation,
    request: &Request,
    expr: &Expression,
    entities: &Entities,
) {
    let expected = eval_expression(request, entities, expr).ok();

    // `custom_impl.interpret()` returns true when the result of evaluating `expr`
    // matches `expected`
    let definitional_res = custom_impl.interpret(request, entities, expr, expected.clone());

    match definitional_res {
        TestResult::Failure(err) => {
            // TODO(#175): Ignore cases where the definitional code returned an error due to
            // an unknown extension function.
            if err.contains("unknown extension function") {
                return;
            }
            // No other errors are expected
            panic!("Unexpected error for {request}\nExpression: {expr}\nError: {err}");
        }
        TestResult::Success(response) => {
            // The definitional interpreter response should be `true`
            assert!(
                response,
                "Incorrect evaluation result for {request}\nExpression: {expr}\nEntities:\n{}\nExpected value:\n{:?}\n",
                entities.as_ref(),
                expected
            )
        }
    }
}

/// Compare the behavior of the authorizer in `cedar-policy` against a custom Cedar
/// implementation. Panics if the two do not agree. Returns the response that
/// the two agree on.
pub fn run_auth_test(
    custom_impl: &impl CedarTestImplementation,
    request: &Request,
    policies: &PolicySet,
    entities: &Entities,
) -> Response {
    let authorizer = Authorizer::new();
    let (rust_res, rust_auth_dur) =
        time_function(|| authorizer.is_authorized(request, policies, entities));
    info!("{}{}", RUST_AUTH_MSG, rust_auth_dur.as_nanos());

    let definitional_res = custom_impl.is_authorized(request, policies, entities);

    match definitional_res {
        TestResult::Failure(err) => {
            // TODO(#175): For now, ignore cases where the Lean code returned an error due to
            // an unknown extension function.
            if err.contains("unknown extension function") {
                rust_res
            } else {
                panic!(
                    "Unexpected error for {request}\nPolicies:\n{}\nEntities:\n{}\nError: {err}",
                    policies,
                    entities.as_ref()
                );
            }
        }
        TestResult::Success(definitional_res) => {
            let rust_res_for_comparison: ffi::Response = {
                let errors = match custom_impl.error_comparison_mode() {
                    ErrorComparisonMode::Ignore => HashSet::new(),
                    ErrorComparisonMode::PolicyIds => rust_res
                        .diagnostics()
                        .errors()
                        .cloned()
                        .map(|err| match err {
                            AuthorizationError::PolicyEvaluationError(err) => {
                                ffi::AuthorizationError::new_from_report(
                                    err.policy_id().clone(),
                                    miette!("{}", err.policy_id()),
                                )
                            }
                        })
                        .collect(),
                    ErrorComparisonMode::Full => rust_res
                        .diagnostics()
                        .errors()
                        .cloned()
                        .map(Into::into)
                        .collect(),
                };
                ffi::Response::new(
                    rust_res.decision(),
                    rust_res.diagnostics().reason().cloned().collect(),
                    errors,
                )
            };
            assert_eq!(
                rust_res_for_comparison,
                definitional_res.response,
                "Mismatch for {request}, with error comparison mode {ecmode:?}\nPolicies:\n{policies}\nEntities:\n{es}",
                ecmode = custom_impl.error_comparison_mode(),
                es = entities.as_ref(),
            );
            rust_res
        }
    }
}

/// Compare the behavior of the validator in `cedar-policy` against a custom Cedar
/// implementation. Panics if the two do not agree.
pub fn run_val_test(
    custom_impl: &impl CedarTestImplementation,
    schema: Schema,
    policies: &PolicySet,
    mode: ValidationMode,
) {
    run_val_test_reporting(custom_impl, schema, policies, mode);
}

/// [`run_val_test`], returning whether the Rust validator accepted the policies with no errors at
/// all (`ValidationResult::validation_passed`). That is what the coverage experiment calls a valid
/// input for validation, for every arm. Panics if the two validators do not agree.
pub fn run_val_test_reporting(
    custom_impl: &impl CedarTestImplementation,
    schema: Schema,
    policies: &PolicySet,
    mode: ValidationMode,
) -> bool {
    let validator = Validator::new(schema.clone());
    let (rust_res, rust_validation_dur) = time_function(|| validator.validate(policies, mode));
    info!("{}{}", RUST_VALIDATION_MSG, rust_validation_dur.as_nanos());
    let passed = rust_res.validation_passed();
    let definitional_res = custom_impl.validate(&schema, policies, mode);
    compare_validation_results(
        policies,
        &schema,
        ValidationComparisonMode::AgreeOnAll,
        rust_res,
        definitional_res,
    );
    passed
}

/// Non-panicking variant of [`compare_validation_results`]: returns `Err(msg)`
/// on a mismatch instead of `panic!`-ing. Used by long-running experiment
/// harnesses so a discovered mismatch is captured as data and the run
/// continues, rather than aborting the process (panic unwinding is unreliable
/// in the Lean-linked binary — a Lean-object `Drop` during unwind double-faults).
pub fn compare_validation_results_checked(
    policies: &PolicySet,
    schema: &Schema,
    comparison_mode: ValidationComparisonMode,
    rust_res: ValidationResult,
    definitional_res: TestResult<TestValidationResult>,
) -> Result<(), String> {
    match definitional_res {
        TestResult::Failure(err) => {
            if !err.contains("unknown extension function")
                && !err.contains("unknown extension type")
            {
                return Err(format!(
                    "Unexpected error\nPolicies:\n{}\nSchema:\n{}\nError: {err}",
                    policies,
                    schema_debug_repr(schema)
                ));
            }
            Ok(())
        }
        TestResult::Success(definitional_res) => {
            let rust_passed = rust_res
                .validation_errors()
                .all(|e| matches!(e, ValidationError::InvalidActionApplication(_)));
            if rust_passed {
                if !definitional_res.validation_passed() {
                    return Err(format!(
                        "Mismatch for Policies:\n{}\nSchema:\n{}\ncedar-policy response: {:?}\nTest engine response: {:?}\n",
                        policies,
                        schema_debug_repr(schema),
                        miette::Report::new(rust_res),
                        definitional_res,
                    ));
                }
                Ok(())
            } else {
                match comparison_mode {
                    ValidationComparisonMode::AgreeOnAll => {
                        // Known discrepancy: Rust is stricter on linked policies (#945).
                        if policies.num_of_templates() != 0 {
                            return Ok(());
                        }
                        if definitional_res.validation_passed() {
                            return Err(format!(
                                "Mismatch for Policies:\n{}\nSchema:\n{}\ncedar-policy response:\n{:?}\nTest engine response: {:?}\n",
                                policies,
                                schema_debug_repr(schema),
                                miette::Report::new(rust_res),
                                definitional_res,
                            ));
                        }
                        Ok(())
                    }
                    ValidationComparisonMode::AgreeOnValid => Ok(()),
                }
            }
        }
    }
}

/// Non-panicking variant of [`run_val_test`]: returns `Err(msg)` on a DRT
/// mismatch instead of asserting. See [`compare_validation_results_checked`].
pub fn run_val_test_checked(
    custom_impl: &impl CedarTestImplementation,
    schema: Schema,
    policies: &PolicySet,
    mode: ValidationMode,
) -> Result<(), String> {
    run_val_test_checked_reporting(custom_impl, schema, policies, mode).map(|_| ())
}

/// [`run_val_test_checked`], returning on success whether the Rust validator accepted the policies
/// with no errors at all (see [`run_val_test_reporting`]).
pub fn run_val_test_checked_reporting(
    custom_impl: &impl CedarTestImplementation,
    schema: Schema,
    policies: &PolicySet,
    mode: ValidationMode,
) -> Result<bool, String> {
    let validator = Validator::new(schema.clone());
    let (rust_res, _) = time_function(|| validator.validate(policies, mode));
    let passed = rust_res.validation_passed();
    let definitional_res = custom_impl.validate(&schema, policies, mode);
    compare_validation_results_checked(
        policies,
        &schema,
        ValidationComparisonMode::AgreeOnAll,
        rust_res,
        definitional_res,
    )
    .map(|()| passed)
}

/// The outcome of a validation comparison, with the known "action spelling" divergence told apart
/// from real disagreements (see [`action_spelling_explains`]).
#[derive(Debug, Clone)]
pub enum ValOutcome {
    /// The two validators agree; `strict_valid` is whether Rust accepted the policies.
    Agree { strict_valid: bool },
    /// Lean accepts, Rust rejects, and Rust accepts every action-substituted variant of the
    /// policies. Not a violation; counted separately.
    KnownActionSpelling(String),
    /// Any other disagreement.
    Violation(String),
}

/// [`run_val_test_checked_reporting`], classifying the one known divergence.
///
/// Lean's `typecheckPolicy` substitutes the `action` variable by the request's action literal
/// before typechecking (`Validator.lean`, `substituteAction`); Rust keeps `Var::Action`, so
/// capabilities (`hasTag`/`has` against `getTag`/`getAttr`) and `if` branches that spell the same
/// action once as `action` and once as the literal differ for Rust only. A disagreement is
/// `KnownActionSpelling` iff Lean accepted, Rust rejected, and Rust accepts the policies with
/// `action` replaced by each action literal. Every other disagreement (and the opposite direction
/// altogether) is a `Violation`.
pub fn run_val_test_classified(
    custom_impl: &impl CedarTestImplementation,
    schema: Schema,
    policies: &PolicySet,
    mode: ValidationMode,
) -> ValOutcome {
    let validator = Validator::new(schema.clone());
    let (rust_res, _) = time_function(|| validator.validate(policies, mode));
    let passed = rust_res.validation_passed();
    let rust_rejects = !rust_res
        .validation_errors()
        .all(|e| matches!(e, ValidationError::InvalidActionApplication(_)));
    let definitional_res = custom_impl.validate(&schema, policies, mode);
    let lean_accepts = matches!(&definitional_res, TestResult::Success(r) if r.validation_passed());
    match compare_validation_results_checked(
        policies,
        &schema,
        ValidationComparisonMode::AgreeOnAll,
        rust_res,
        definitional_res,
    ) {
        Ok(()) => ValOutcome::Agree { strict_valid: passed },
        Err(msg) => {
            if lean_accepts && rust_rejects && action_spelling_explains(&schema, policies, mode) {
                ValOutcome::KnownActionSpelling(msg)
            } else {
                ValOutcome::Violation(msg)
            }
        }
    }
}

/// Replace every `{"Var":"action"}` of an EST expression by the entity literal `lit`; returns
/// whether there was one.
fn subst_action_var(v: &mut serde_json::Value, lit: &serde_json::Value) -> bool {
    use serde_json::Value;
    match v {
        Value::Object(m) => {
            if m.len() == 1 && m.get("Var").and_then(Value::as_str) == Some("action") {
                *v = lit.clone();
                return true;
            }
            let mut found = false;
            for (_, x) in m.iter_mut() {
                found |= subst_action_var(x, lit);
            }
            found
        }
        Value::Array(a) => {
            let mut found = false;
            for x in a.iter_mut() {
                found |= subst_action_var(x, lit);
            }
            found
        }
        _ => false,
    }
}

/// Whether Rust accepts `policies` with each free `action` variable of the conditions replaced by
/// an action literal, for every action of the schema (see [`run_val_test_classified`]).
///
/// For an action `A`, the variant keeps each policy whose action scope admits `A` (`A` is the
/// scope's action, or a descendant of one of its actions), narrows its scope to `action == A`, and
/// replaces `action` in its conditions by `A`: exactly what Lean typechecks in the request
/// environments of `A`. A policy without an `action` variable is kept as it is, so a rejection
/// that has another cause remains one. The answer is `false` (conservative: the disagreement stays
/// a violation) when the policies have templates, when no policy mentions `action`, when a
/// variant cannot be built, or when some action has no variant that can be tested.
pub fn action_spelling_explains(schema: &Schema, policies: &PolicySet, mode: ValidationMode) -> bool {
    use cedar_policy::{EntityUid, Policy};
    use serde_json::{Value, json};
    if policies.num_of_templates() != 0 {
        return false;
    }
    let Ok(action_entities) = schema.action_entities() else {
        return false;
    };
    let actions: Vec<EntityUid> = schema.actions().cloned().collect();
    // (policy, its EST, whether its conditions mention `action`)
    let mut ests: Vec<(&Policy, Value, bool)> = Vec::new();
    for p in policies.policies() {
        let Ok(est) = p.to_json() else { return false };
        let mentions = est
            .get("conditions")
            .map(|c| subst_action_var(&mut c.clone(), &Value::Null))
            .unwrap_or(false);
        ests.push((p, est, mentions));
    }
    if !ests.iter().any(|(_, _, m)| *m) {
        return false;
    }
    let uid_json = |u: &EntityUid| json!({"type": u.type_name().to_string(), "id": u.id().unescaped()});
    let mut tested_any = false;
    for a in &actions {
        let lit = json!({"Value": {"__entity": uid_json(a)}});
        let mut variant = PolicySet::new();
        let mut changed = false;
        for (p, est, mentions) in &ests {
            if !*mentions {
                if variant.add((*p).clone()).is_err() {
                    return false;
                }
                continue;
            }
            // Does the policy's action scope admit `a`?
            let scope = &est["action"];
            let is_x = |x: &Value| -> bool {
                x["type"].as_str() == Some(&a.type_name().to_string())
                    && x["id"].as_str() == Some(a.id().unescaped().as_ref())
            };
            // `action in X` admits `X` and its descendants (`a`'s ancestors are the groups it is in).
            let admits_in = |x: &Value| -> bool {
                is_x(x)
                    || action_entities
                        .ancestors(a)
                        .map(|mut it| {
                            it.any(|u| {
                                x["type"].as_str() == Some(&u.type_name().to_string())
                                    && x["id"].as_str() == Some(u.id().unescaped().as_ref())
                            })
                        })
                        .unwrap_or(false)
            };
            let admitted = match scope["op"].as_str() {
                Some("All") => true,
                Some("==") => is_x(&scope["entity"]),
                Some("in") => match (scope.get("entity"), scope.get("entities")) {
                    (Some(e), _) => admits_in(e),
                    (_, Some(Value::Array(es))) => es.iter().any(admits_in),
                    _ => return false,
                },
                _ => return false,
            };
            if !admitted {
                continue;
            }
            let mut est = est.clone();
            est["action"] = json!({"op": "==", "entity": uid_json(a)});
            if let Some(c) = est.get_mut("conditions") {
                subst_action_var(c, &lit);
            }
            let Ok(np) = Policy::from_json(Some(p.id().clone()), est) else {
                return false;
            };
            if variant.add(np).is_err() {
                return false;
            }
            changed = true;
        }
        if !changed {
            continue;
        }
        tested_any = true;
        let res = Validator::new(schema.clone()).validate(&variant, mode);
        if !res
            .validation_errors()
            .all(|e| matches!(e, ValidationError::InvalidActionApplication(_)))
        {
            return false;
        }
    }
    tested_any
}

pub fn run_level_val_test(
    custom_impl: &impl CedarTestImplementation,
    schema: Schema,
    policies: &PolicySet,
    mode: ValidationMode,
    level: i32,
) {
    let validator = Validator::new(schema.clone());
    let (rust_res, rust_validation_dur) =
        time_function(|| validator.validate_with_level(policies, mode, level as u32));
    info!("{}{}", RUST_VALIDATION_MSG, rust_validation_dur.as_nanos());
    let definitional_res = custom_impl.validate_with_level(&schema, policies, mode, level);
    compare_validation_results(
        policies,
        &schema,
        ValidationComparisonMode::AgreeOnAll,
        rust_res,
        definitional_res,
    );
}

/// Characterize a schema for mismatch reporting: declared entity types vs.
/// actions vs. action groups. This makes it obvious whether a type referenced
/// in a policy (e.g. `name`) is a real declared entity type or only an action
/// type — the distinction cedar-policy's validator enforces.
fn schema_debug_repr(schema: &Schema) -> String {
    let ets: Vec<String> = schema.entity_types().map(|e| e.to_string()).collect();
    let acts: Vec<String> = schema.actions().map(|a| a.to_string()).collect();
    let groups: Vec<String> = schema.action_groups().map(|a| a.to_string()).collect();
    format!(
        "entity_types: {ets:?}\nactions: {acts:?}\naction_groups: {groups:?}\n--- Debug ---\n{schema:?}"
    )
}

fn compare_validation_results(
    policies: &PolicySet,
    schema: &Schema,
    comparison_mode: ValidationComparisonMode,
    rust_res: ValidationResult,
    definitional_res: TestResult<TestValidationResult>,
) {
    match definitional_res {
        TestResult::Failure(err) => {
            // TODO(#175): For now, ignore cases where the Lean code returned an error due to
            // an unknown extension function.
            if !err.contains("unknown extension function")
                && !err.contains("unknown extension type")
            {
                panic!(
                    "Unexpected error\nPolicies:\n{policies}\nSchema:\n{schema:?}\nError: {err}"
                );
            }
        }
        TestResult::Success(definitional_res) => {
            // `InvalidActionApplication` is never reported by Lean
            let rust_passed = rust_res
                .validation_errors()
                .all(|e| matches!(e, ValidationError::InvalidActionApplication(_)));
            if rust_passed {
                // If `cedar-policy` does not return an error, then the spec should not return an error.
                // This implies type soundness of the `cedar-policy` validator since type soundness of the
                // spec is formally proven.
                //
                // In particular, we have proven that if the spec validator does not return an error (B),
                // then there are no authorization-time errors modulo some restrictions (C). So (B) ==> (C).
                // DRT checks that if the `cedar-policy` validator does not return an error (A), then neither
                // does the spec validator (B). So (A) ==> (B). By transitivity then, (A) ==> (C).
                assert!(
                    definitional_res.validation_passed(),
                    "Mismatch for Policies:\n{}\nSchema:\n{}\ncedar-policy response: {:?}\nTest engine response: {:?}\n",
                    &policies,
                    schema_debug_repr(schema),
                    miette::Report::new(rust_res),
                    definitional_res,
                );
            } else {
                // If `cedar-policy` returns an error, then only check the spec response
                // if the validation comparison mode is `AgreeOnAll`.
                match comparison_mode {
                    ValidationComparisonMode::AgreeOnAll => {
                        // Workaround for known discrepancy where Rust is more strict when typechecking linked policies.
                        // https://github.com/cedar-policy/cedar-spec/issues/945
                        if policies.num_of_templates() != 0 {
                            return;
                        }
                        assert!(
                            !definitional_res.validation_passed(),
                            "Mismatch for Policies:\n{}\nSchema:\n{}\ncedar-policy response:\n{:?}\nTest engine response: {:?}\n",
                            &policies,
                            schema_debug_repr(schema),
                            miette::Report::new(rust_res),
                            definitional_res,
                        );
                    }
                    ValidationComparisonMode::AgreeOnValid => {} // ignore
                };
            }
        }
    }
}

pub fn run_ent_val_test(
    custom_impl: &impl CedarTestImplementation,
    schema: Schema,
    entities: Entities,
) {
    let (rust_res, rust_auth_dur) =
        time_function(|| Entities::from_entities(entities.iter().cloned(), Some(&schema)));
    info!("{}{}", RUST_ENT_VALIDATION_MSG, rust_auth_dur.as_nanos());
    match custom_impl.validate_entities(&schema, &entities) {
        TestResult::Failure(e) => {
            panic!("failed to execute entity validation: {e}");
        }
        TestResult::Success(definitional_res) => {
            if let Ok(rust_res) = rust_res {
                assert!(
                    definitional_res.validation_passed(),
                    "Definitional Errors: {:?}\n, Rust output: {:?}",
                    definitional_res.errors,
                    rust_res
                );
            } else {
                assert!(
                    !definitional_res.validation_passed(),
                    "Errors: {:?}",
                    definitional_res.errors
                );
            }
        }
    }
}

pub fn run_req_val_test(
    custom_impl: &impl CedarTestImplementation,
    schema: Schema,
    request: Request,
) {
    let (rust_res, rust_auth_dur) = time_function(|| {
        Request::new(
            request.principal().unwrap().clone(),
            request.action().unwrap().clone(),
            request.resource().unwrap().clone(),
            request.context().unwrap().clone(),
            Some(&schema),
        )
    });
    info!("{}{}", RUST_REQ_VALIDATION_MSG, rust_auth_dur.as_nanos());

    match custom_impl.validate_request(&schema, &request) {
        TestResult::Failure(e) => {
            panic!("failed to execute request validation: {e}");
        }
        TestResult::Success(definitional_res) => {
            if let Ok(rust_res) = rust_res {
                assert!(
                    definitional_res.validation_passed(),
                    "Definitional Errors: {:?}\n, Rust output: {:?}",
                    definitional_res.errors,
                    rust_res
                );
            } else {
                assert!(
                    !definitional_res.validation_passed(),
                    "Errors: {:?}",
                    definitional_res.errors
                );
            }
        }
    }
}

/// Randomly drop some of the entities from the list so the generator can produce
/// some invalid references.
pub fn drop_some_entities(
    entities: Entities,
    u: &mut Unstructured<'_>,
) -> arbitrary::Result<Entities> {
    let should_drop: bool = u.arbitrary()?;
    if should_drop {
        let mut set: Vec<_> = vec![];
        // sort entities so decisions for what entity to drop happen in a consistent order.
        for entity in entities.iter().sorted_by_key(|e| e.uid()) {
            match u.int_in_range(0..=9)? {
                0 => (),
                _ => {
                    set.push(entity.clone());
                }
            }
        }
        Ok(Entities::from_entities(set, None).expect("Should be valid"))
    } else {
        Ok(entities)
    }
}
