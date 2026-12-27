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

/// Checks `expression` in an initial state of a spec whose constants are typed model values
/// `p_1`, `p_2` and `q_1` and `m`, which has no type.
fn check_typed(expression: &str, use_inference_engine: bool) -> CheckResult {
    let engine = if use_inference_engine {
        "inference"
    } else {
        "default"
    };
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("typed_model_values_{engine}"));
    std::fs::create_dir_all(&dir).unwrap();
    let text = format!(
        "---- MODULE Typed ----\nEXTENDS Naturals, Sequences, TLC\nCONSTANTS p_1, p_2, q_1, m\n\
         VARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nHolds == {expression}\n====\n"
    );
    let path = dir.join("Typed.tla");
    std::fs::write(&path, text).unwrap();
    let cfg = "CONSTANTS\np_1 = p_1\np_2 = p_2\nq_1 = q_1\nm = m\nINIT Init\nNEXT Next\n\
               INVARIANT Holds\n";
    std::fs::write(dir.join("Typed.cfg"), cfg).unwrap();
    let prepared = prepare_from_path(&path, None, &[]).expect("spec prepares");
    let mut config = prepared.checker_config;
    config.use_inference_engine = use_inference_engine;
    config.allow_deadlock = true;
    check(&prepared.spec, &prepared.domains, &config)
}

/// A model value whose name starts with a character and an underscore has that type. TLC
/// compares it only with model values of the same type and with those that have none.
#[test]
fn a_typed_model_value_compares_only_with_model_values_of_its_type() {
    for expression in [
        r#""s" # p_1"#,
        r#"p_1 # "s""#,
        "p_1 # 1",
        "p_1 # q_1",
        "p_1 # {p_1}",
        "p_1 # <<>>",
        "{p_1} # {q_1}",
        "[f |-> p_1] # [f |-> TRUE]",
        "p_1 \\notin {m, q_1}",
        "p_1 \\notin {1, 2}",
        "1 \\notin {m, p_1}",
        "p_1 \\notin Nat",
        "p_1 \\notin 1..3",
        "p_1 \\notin STRING",
        "p_1 \\notin Seq(Nat)",
        "p_1 \\notin [{1} -> {1}]",
        "p_1 \\notin [f : {1}]",
        "p_1 \\notin {1} \\X {2}",
        "[(p_1 :> 1) EXCEPT ![q_1] = 2] = (p_1 :> 1)",
    ] {
        for use_inference_engine in ENGINES {
            let result = check_typed(expression, use_inference_engine);
            assert!(
                matches!(
                    &result,
                    CheckResult::InvariantError(EvalError::Incomparable { .. }, ..)
                ),
                "{expression} (inference engine: {use_inference_engine}): {result:?}"
            );
        }
    }
    for expression in [
        "p_1 # p_2",
        "p_1 # m",
        "m # p_1",
        r#"m # "s""#,
        "p_1 = p_1",
        "p_1 \\in {m, p_1, p_2}",
        "p_1 \\notin {m, p_2}",
        "p_1 \\notin {}",
        "{p_1} # {p_2}",
        "{m} # {p_1}",
        "m \\notin Nat",
        "m \\notin {p_1, q_1}",
    ] {
        for use_inference_engine in ENGINES {
            let result = check_typed(expression, use_inference_engine);
            assert!(
                matches!(&result, CheckResult::Ok(..)),
                "{expression} (inference engine: {use_inference_engine}): {result:?}"
            );
        }
    }
}
