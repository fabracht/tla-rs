use std::process::Command;

const DIR: &str = "test_cases/exit_status";

fn exit_code(module: &str, extra: &[&str]) -> i32 {
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg(format!("{module}.tla"))
        .arg("--config")
        .arg(format!("{module}.cfg"))
        .args(extra)
        .current_dir(DIR)
        .output()
        .expect("tla runs");
    output.status.code().unwrap_or_else(|| {
        panic!(
            "{module} ended without an exit code\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

fn assert_exit(module: &str, extra: &[&str], expected: i32) {
    assert_eq!(
        exit_code(module, extra),
        expected,
        "{module} {extra:?} exits with TLC's status"
    );
}

#[test]
fn a_spec_that_passes_exits_0() {
    assert_exit("Pass", &[], 0);
    assert_exit("Pass", &["--json"], 0);
}

#[test]
fn an_assumption_that_is_false_or_fails_exits_10() {
    assert_exit("Assumption", &[], 10);
    assert_exit("AssumptionError", &[], 10);
}

#[test]
fn a_deadlock_exits_11() {
    assert_exit("Deadlock", &[], 11);
    assert_exit("Deadlock", &["--json"], 11);
}

#[test]
fn an_invariant_violation_exits_12() {
    assert_exit("Invariant", &[], 12);
    assert_exit("Invariant", &["--json"], 12);
    assert_exit("Invariant", &["--continue"], 12);
}

#[test]
fn an_action_or_initial_state_property_violation_exits_13() {
    assert_exit("ActionProperty", &[], 13);
    assert_exit("ActionProperty", &["--continue"], 13);
    assert_exit("InitialProperty", &[], 13);
}

#[test]
fn a_liveness_violation_exits_13() {
    assert_exit("Liveness", &[], 13);
    assert_exit("Liveness", &["--json"], 13);
}

#[test]
fn an_assertion_failing_in_next_exits_14() {
    assert_exit("AssertNext", &[], 14);
}

#[test]
fn an_assertion_failing_on_a_transition_exits_14() {
    assert_exit("AssertConstraint", &[], 14);
    assert_exit("AssertActionConstraint", &[], 14);
    assert_exit("AssertView", &[], 14);
    assert_exit("AssertActionProperty", &[], 14);
    assert_exit("AssertInvariantExcluded", &[], 14);
}

#[test]
fn an_assertion_failing_in_a_fairness_action_exits_14() {
    assert_exit("AssertFairness", &[], 14);
}

#[test]
fn an_assertion_failing_in_a_property_step_exits_14() {
    assert_exit("AssertPropertyStep", &[], 14);
}

#[test]
fn an_assertion_failing_in_a_liveness_state_predicate_past_the_initial_states_exits_14() {
    assert_exit("AssertPropertyStateLater", &[], 14);
    assert_exit("AssertEventuallyLater", &[], 14);
    assert_exit("AssertEnabledAtom", &[], 14);
}

#[test]
fn an_assertion_failing_in_a_temporal_assumption_exits_14() {
    assert_exit("AssertTemporalAssumption", &[], 14);
}

#[test]
fn an_assertion_failing_in_a_fairness_subscript_exits_14() {
    assert_exit("AssertFairnessSubscript", &[], 14);
}

#[test]
fn an_assertion_failing_in_a_liveness_action_on_an_initial_state_exits_14() {
    assert_exit("AssertEnabledInitial", &[], 14);
    assert_exit("AssertFairnessStepInitial", &[], 14);
}

#[test]
fn a_liveness_error_that_is_not_a_search_assertion_exits_255() {
    assert_exit("FairnessError", &[], 255);
    assert_exit("PropertyStateError", &[], 255);
    assert_exit("AssertPropertyInitial", &[], 255);
    assert_exit("AssertPropertyConstant", &[], 255);
}

#[test]
fn an_evaluation_error_during_the_search_exits_75() {
    assert_exit("NextError", &[], 75);
    assert_exit("InvariantError", &[], 75);
    assert_exit("InvariantErrorInit", &[], 75);
    assert_exit("InvariantErrorExcluded", &[], 75);
    assert_exit("MissingNext", &[], 75);
}

#[test]
fn an_evaluation_error_in_an_invariant_past_the_initial_states_exits_76() {
    assert_exit("InvariantErrorLater", &[], 76);
    assert_exit("AssertInvariantLater", &[], 76);
    assert_exit("InvariantErrorExplored", &[], 76);
}

#[test]
fn an_evaluation_error_checking_liveness_exits_255() {
    assert_exit("LivenessError", &[], 255);
}

#[test]
fn a_spec_that_does_not_parse_exits_150() {
    assert_exit("Unclosed", &[], 150);
    assert_exit("UnparsedInit", &[], 150);
    assert_exit("UnparsedInit", &["--validate"], 150);
}

#[test]
fn a_cfg_error_exits_151() {
    assert_exit("CfgSyntax", &[], 151);
    assert_exit("CfgUnknownInvariant", &[], 151);
    assert_exit("MissingConstant", &[], 151);
    assert_exit("MissingConstant", &["--validate"], 151);
    assert_exit("MissingInit", &[], 151);
    assert_exit("SpecificationWithoutInit", &[], 151);
}

#[test]
fn a_state_limit_without_violations_keeps_exiting_1() {
    assert_exit("Pass", &["--max-states", "2"], 1);
}
