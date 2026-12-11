use std::process::Command;

/// A named action keeps its label when every variable is assigned before the
/// walk reaches it: directly in a disjunct, and in a `\/` nested under `/\`, an
/// `\E` or a `CASE` arm, as on main (`action: Up` matches the first step).
#[test]
fn a_named_action_after_every_variable_is_assigned_keeps_its_label() {
    for spec in [
        "assigned_action_labels.tla",
        "nested_under_and.tla",
        "nested_under_exists.tla",
        "nested_under_case.tla",
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_tla"))
            .args([spec, "--scenario", "action: Up"])
            .current_dir("test_cases/should_violate/assigned_action_labels")
            .output()
            .expect("tla runs");
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stdout.contains("Scenario completed successfully")
                || stderr.contains("Scenario completed successfully"),
            "{spec}\nstdout: {stdout}\nstderr: {stderr}"
        );
    }
}
