use std::path::Path;

use tla_checker::checker::{CheckResult, check};
use tla_checker::eval::EvalError;
use tla_checker::load::prepare_from_path;

const ENGINES: [bool; 2] = [false, true];

fn check_invariant(definition: &str, use_inference_engine: bool) -> CheckResult {
    let path = Path::new("test_cases/should_error/comparison_unspecified.tla");
    let mut prepared = prepare_from_path(path, None, &[]).expect("fixture prepares");
    let (_, body) = &prepared.spec.definitions[definition];
    prepared.spec.invariants = vec![body.as_ref().clone()];
    prepared.spec.invariant_names = vec![Some(definition.into())];
    let mut config = prepared.checker_config;
    config.use_inference_engine = use_inference_engine;
    config.allow_deadlock = true;
    check(&prepared.spec, &prepared.domains, &config)
}

/// No difference between comparable values settles `{1, "a"} = {1}`, and TLA+ does
/// not specify `1 = "a"`: TLC's error, in whatever order the members are compared.
/// `{"a", "b"} \subseteq {1}` is FALSE whatever `1 = "a"` is, but TLC looks for each
/// member alone, and the error is kept.
#[test]
fn a_comparison_no_comparable_difference_settles_is_an_error() {
    for definition in [
        "SetsLonger",
        "SetsShorter",
        "Subset",
        "SubsetOfAll",
        "SetsOfSets",
        "MemberFirst",
        "MemberLast",
        "MemberShorter",
        "MemberRecord",
        "MemberOfUnion",
        "MemberOfUnionLast",
        "DomainsLonger",
    ] {
        for use_inference_engine in ENGINES {
            let result = check_invariant(definition, use_inference_engine);
            assert!(
                matches!(
                    &result,
                    CheckResult::InvariantError(EvalError::Incomparable { .. }, ..)
                ),
                "{definition} (inference engine: {use_inference_engine}): {result:?}"
            );
        }
    }
}

/// Comparisons a difference between comparable values, or a match, settles. TLC
/// reports an error for some, where it reaches values it cannot compare first.
#[test]
fn a_comparable_difference_settles_a_comparison() {
    let path = Path::new("test_cases/should_pass/comparison_settled.tla");
    for use_inference_engine in ENGINES {
        let prepared = prepare_from_path(path, None, &[]).expect("fixture prepares");
        let mut config = prepared.checker_config;
        config.use_inference_engine = use_inference_engine;
        let result = check(&prepared.spec, &prepared.domains, &config);
        assert!(matches!(result, CheckResult::Ok(_)), "{result:?}");
    }
}
