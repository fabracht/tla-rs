use std::process::Command;

#[test]
fn a_named_action_after_every_variable_is_assigned_keeps_its_label() {
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .args(["assigned_action_labels.tla", "--scenario", "action: Up"])
        .current_dir("test_cases/should_violate/assigned_action_labels")
        .output()
        .expect("tla runs");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stdout.contains("Scenario completed successfully")
            || stderr.contains("Scenario completed successfully"),
        "stdout: {stdout}\nstderr: {stderr}"
    );
}
