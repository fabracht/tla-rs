use std::process::Command;

/// Scenario mode does not apply a cfg `ACTION_CONSTRAINT`, and says so, as main
/// warned before the model checker applied it.
#[test]
fn scenario_mode_warns_that_the_action_constraint_is_not_applied() {
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .args(["action_constraint.tla", "--scenario", "step: TRUE"])
        .current_dir("test_cases/should_pass/action_constraint")
        .output()
        .expect("tla runs");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("ACTION_CONSTRAINT is not applied in scenario"),
        "stderr: {stderr}"
    );
}

/// The model checker applies the `ACTION_CONSTRAINT`, so it no longer warns.
#[test]
fn model_checking_applies_the_action_constraint_without_a_warning() {
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .args(["action_constraint.tla"])
        .current_dir("test_cases/should_pass/action_constraint")
        .output()
        .expect("tla runs");
    let stderr = String::from_utf8_lossy(&output.stderr);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(!stderr.contains("ACTION_CONSTRAINT"), "stderr: {stderr}");
    assert!(stdout.contains("Reachable states: 7"), "stdout: {stdout}");
}
