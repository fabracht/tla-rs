use std::path::Path;

use tla_checker::checker::{CheckResult, check};
use tla_checker::load::prepare_from_path;

const ENGINES: [bool; 2] = [false, true];

/// `S \cap T` is `{e \in S : e \in T}` and `S \ T` is `{e \in S : e \notin T}`, so an
/// element of `S` that is not in `T` and cannot be compared with one of its members is
/// the error it is for `\in`, and as in TLC. An error in the filter of `Nat \ {u \in U : P}`
/// is reported, also for a value that is not in `Nat`. `1 \in Nat \ {"a"}` compares `1`
/// with `"a"` also where the set was built before.
#[test]
fn an_element_that_cannot_be_compared_is_an_error() {
    let path = Path::new("test_cases/should_error/set_operators_incomparable.tla");
    let prepared = prepare_from_path(path, None, &[]).expect("fixture prepares");
    let names: Vec<_> = prepared
        .spec
        .definitions
        .into_keys()
        .filter(|name| !["Init", "Next", "Within", "Pairs", "Rows"].contains(&name.as_ref()))
        .collect();
    assert_eq!(names.len(), 25);
    for name in names {
        for use_inference_engine in ENGINES {
            let mut prepared = prepare_from_path(path, None, &[]).expect("fixture prepares");
            let (_, body) = &prepared.spec.definitions[&name];
            prepared.spec.invariants = vec![body.as_ref().clone()];
            prepared.spec.invariant_names = vec![Some(name.clone())];
            let mut config = prepared.checker_config;
            config.use_inference_engine = use_inference_engine;
            let result = check(&prepared.spec, &prepared.domains, &config);
            let CheckResult::InvariantError(error, ..) = result else {
                panic!("{name}, inference engine {use_inference_engine}: {result:?}");
            };
            let message = error.to_string();
            assert!(message.contains("Attempted to check"), "{name}: {message}");
        }
    }
}

/// A difference between comparable values, or a model value, settles whether an element
/// is in the other set.
#[test]
fn settled_elements_are_kept_or_dropped() {
    let path = Path::new("test_cases/should_pass/set_operators_settled.tla");
    for use_inference_engine in ENGINES {
        let prepared = prepare_from_path(path, None, &[]).expect("fixture prepares");
        let mut config = prepared.checker_config;
        config.use_inference_engine = use_inference_engine;
        let result = check(&prepared.spec, &prepared.domains, &config);
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 4),
            "inference engine {use_inference_engine}: {result:?}"
        );
    }
}
