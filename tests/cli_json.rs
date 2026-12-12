use std::process::Command;

fn json_stdout(args: &[&str]) -> serde_json::Value {
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .args(args)
        .output()
        .unwrap_or_else(|e| panic!("failed to run tla {args:?}: {e}"));
    let stdout = String::from_utf8_lossy(&output.stdout);
    serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("stdout of tla {args:?} is not JSON ({e}):\n{stdout}"))
}

#[test]
fn json_output_of_a_passing_run_is_only_the_json_object() {
    let report = json_stdout(&["test_cases/counter_with_guards.tla", "--json"]);
    assert_eq!(report["status"], "ok", "{report}");
}

#[test]
fn verbose_json_output_with_a_cfg_is_only_the_json_object() {
    let report = json_stdout(&["test_cases/official/TwoPhase.tla", "--json", "-v"]);
    assert_eq!(report["status"], "ok", "{report}");
}

#[test]
fn json_output_of_a_violation_is_only_the_json_object() {
    let report = json_stdout(&["test_cases/official/DieHard.tla", "--json"]);
    assert_eq!(report["status"], "invariant_violation", "{report}");
}

fn bounded_integer_warning_count(args: &[&str]) -> usize {
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .args(args)
        .output()
        .unwrap_or_else(|e| panic!("failed to run tla {args:?}: {e}"));
    String::from_utf8_lossy(&output.stderr)
        .matches("1000 \\in Nat was FALSE only because Nat is bounded")
        .count()
}

#[test]
fn bounded_nat_warning_is_printed_once_with_and_without_json() {
    let spec = "test_cases/bounded_integers/bounded_nat_membership.tla";
    assert_eq!(bounded_integer_warning_count(&[spec]), 1);
    assert_eq!(bounded_integer_warning_count(&[spec, "--json"]), 1);
    assert_eq!(
        bounded_integer_warning_count(&[spec, "--symbolic-integers"]),
        0
    );
}
