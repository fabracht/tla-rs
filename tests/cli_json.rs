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

/// `\A n \in Nat : P` is TLC's error in every output, and `--symbolic-integers`, which
/// earlier versions needed for it, is still accepted.
#[test]
fn a_quantifier_over_nat_is_an_error_with_and_without_json() {
    let spec = "test_cases/bounded_integers/bounded_nat_quantifier.tla";
    for args in [
        &[spec][..],
        &[spec, "--json"],
        &[spec, "--symbolic-integers"],
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_tla"))
            .args(args)
            .output()
            .unwrap_or_else(|e| panic!("failed to run tla {args:?}: {e}"));
        assert_eq!(output.status.code(), Some(75), "{args:?}");
        let shown = [output.stdout, output.stderr].concat();
        let shown = String::from_utf8_lossy(&shown);
        assert!(
            shown.contains("cannot enumerate the infinite set Nat"),
            "{args:?}: {shown}"
        );
    }
}
