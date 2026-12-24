use std::path::Path;

use tla_checker::checker::{CheckResult, CheckerConfig, LivenessEngine, check};
use tla_checker::load::{prepare_from_path, prepare_from_path_with_engine};

const ENGINES: [bool; 2] = [false, true];

fn check_fixture(name: &str, configure: impl FnOnce(&mut CheckerConfig)) -> CheckResult {
    let path = Path::new("test_cases").join(name);
    let prepared = prepare_from_path(&path, None, &[]).expect("fixture prepares");
    let mut config = prepared.checker_config;
    configure(&mut config);
    check(&prepared.spec, &prepared.domains, &config)
}

fn invariant_error(definition: &str, use_inference_engine: bool) -> String {
    let path = Path::new("test_cases/should_error/tuple_pattern_unspecified.tla");
    let mut prepared = prepare_from_path(path, None, &[]).expect("fixture prepares");
    let (_, body) = &prepared.spec.definitions[definition];
    prepared.spec.invariants = vec![body.as_ref().clone()];
    prepared.spec.invariant_names = vec![Some(definition.into())];
    let mut config = prepared.checker_config;
    config.use_inference_engine = use_inference_engine;
    config.allow_deadlock = true;
    match check(&prepared.spec, &prepared.domains, &config) {
        CheckResult::InvariantError(error, ..) => error.to_string(),
        other => panic!("{definition} should be an evaluation error, got {other:?}"),
    }
}

/// `\E <<p, q>> \in S : P` is `\E p, q : <<p, q>> \in S /\ P` (Specifying Systems,
/// page 294), so an element that equals no pair is not one of the values bound,
/// in `\A`, `CHOOSE` and `{<<p, q>> \in S : P}` too, and a function on `1..2` is a
/// pair. An expression one of whose bounds holds nothing to bind has the value it has
/// over nothing, whatever the members of its other bounds are.
#[test]
fn only_tuples_of_the_pattern_length_are_bound() {
    for use_inference_engine in ENGINES {
        let result = check_fixture("should_pass/tuple_pattern_length.tla", |config| {
            config.use_inference_engine = use_inference_engine;
        });
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 2),
            "inference engine: {use_inference_engine}: {result:?}"
        );
    }
}

/// That every member of a set is a pair is remembered, also for the set with a
/// member more: a triple added to it is still passed over.
#[test]
fn a_tuple_added_to_a_set_of_pairs_is_tested() {
    for use_inference_engine in ENGINES {
        let result = check_fixture("should_pass/tuple_pattern_growing.tla", |config| {
            config.use_inference_engine = use_inference_engine;
        });
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 4),
            "inference engine: {use_inference_engine}: {result:?}"
        );
    }
}

/// A set filtered by a tuple of names and a function's values are kept for the run:
/// each by its own pattern, and at points of different kinds, which `=` cannot
/// compare, without an error.
#[test]
fn constants_with_tuple_patterns_and_points_of_different_kinds_are_kept() {
    for use_inference_engine in ENGINES {
        let result = check_fixture(
            "should_pass/constant_expressions/tuple_patterns.tla",
            |config| config.use_inference_engine = use_inference_engine,
        );
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 5),
            "inference engine: {use_inference_engine}: {result:?}"
        );
    }
}

/// Actions, `ENABLED`, fairness and temporal properties bind the same tuples.
#[test]
fn only_tuples_of_the_pattern_length_take_steps() {
    let result = check_fixture("should_pass/tuple_pattern_liveness.tla", |config| {
        config.check_liveness = true;
        config.liveness_engine = LivenessEngine::Tableau;
    });
    assert!(
        matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 2),
        "{result:?}"
    );
}

fn check_fairness(cfg: &str, liveness_engine: LivenessEngine) -> CheckResult {
    let folder = Path::new("test_cases/should_pass");
    let prepared = prepare_from_path_with_engine(
        &folder.join("tuple_pattern_fairness.tla"),
        Some(&folder.join(cfg)),
        &[],
        liveness_engine,
    )
    .expect("fixture prepares");
    let mut config = prepared.checker_config;
    config.liveness_engine = liveness_engine;
    check(&prepared.spec, &prepared.domains, &config)
}

/// `\A <<p, q>> \in S : WF_v(A(p, q))` and recursive temporal operators over such
/// a pattern: the verdicts are those TLC gives for the pairs alone, with `Leads`
/// written out. It refuses the triples, and a recursive operator with `~>`.
#[test]
fn fairness_and_recursive_temporal_operators_bind_only_pairs() {
    for (cfg, engine) in [
        ("tuple_pattern_fairness.cfg", LivenessEngine::Tableau),
        ("tuple_pattern_fairness.cfg", LivenessEngine::Legacy),
        (
            "tuple_pattern_fairness_recursive.cfg",
            LivenessEngine::Tableau,
        ),
        (
            "tuple_pattern_fairness_recursive.cfg",
            LivenessEngine::Legacy,
        ),
        (
            "tuple_pattern_fairness_property.cfg",
            LivenessEngine::Tableau,
        ),
    ] {
        let result = check_fairness(cfg, engine);
        assert!(
            matches!(&result, CheckResult::Ok(stats) if stats.states_explored == 3),
            "{cfg}: {result:?}"
        );
    }
    let result = check_fairness(
        "tuple_pattern_fairness_violated.cfg",
        LivenessEngine::Tableau,
    );
    assert!(
        matches!(result, CheckResult::LivenessViolation(..)),
        "{result:?}"
    );
}

/// A string, a number, a set or a record of two fields cannot be compared with a
/// pair: TLC's error.
#[test]
fn an_element_not_comparable_with_a_tuple_is_an_error() {
    for (definition, value) in [
        ("ExistsString", "\"ab\""),
        ("ForallInteger", "5"),
        ("ExistsOfTwo", "5"),
        ("ChooseSet", "{1, 2}"),
        ("FilterRecord", "[a |-> 1, b |-> 2]"),
    ] {
        for use_inference_engine in ENGINES {
            let error = invariant_error(definition, use_inference_engine);
            let expected =
                format!("Attempted to check if the value: {value} is a tuple of the form <<_, _>>");
            assert!(error.contains(&expected), "{definition}: {error}");
        }
    }
}

/// `{e : <<p, q>> \in S}` and `[<<p, q>> \in S |-> e]` range over all of `S`
/// (Specifying Systems, pages 301 and 304), and an element that is no pair leaves
/// `p` and `q` without a specified value: TLC's error.
#[test]
fn a_map_or_function_over_an_element_that_is_no_tuple_is_an_error() {
    for (definition, value, pattern) in [
        ("MapLonger", "<<1, 2, 3>>", "<<_, _>>"),
        ("MapOfTwo", "<<1, 2, 3>>", "<<_, _>>"),
        ("MapFunction", "(2 :> 0 @@ 3 :> 0)", "<<_, _>>"),
        ("FunctionLonger", "<<1, 2, 3>>", "<<_, _>>"),
        ("FunctionDomain", "<<1, 2, 3>>", "<<_, _>>"),
        ("FunctionOfTwo", "<<<<1, 2, 3>>, 1>>", "<<<<_, _>>, _>>"),
    ] {
        for use_inference_engine in ENGINES {
            let error = invariant_error(definition, use_inference_engine);
            let expected = format!("the value {value} is not a tuple of the form {pattern}");
            assert!(error.contains(&expected), "{definition}: {error}");
        }
    }
}
