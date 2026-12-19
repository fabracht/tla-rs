use std::process::Command;

/// The stdout and stderr of `tla` run on `spec` in the `assume_effects` fixtures
/// with `args`.
fn run(spec: &str, args: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg(spec)
        .args(args)
        .current_dir("test_cases/should_pass/assume_effects")
        .output()
        .expect("tla runs");
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

/// An ASSUME that enumerates `Nat` cannot be decided over the infinite set and is
/// evaluated again over the bounded one; its `PrintT` still prints once, as TLC
/// prints it once (TLC then fails on enumerating `Nat`, where tla-rs takes the
/// bounded set).
#[test]
fn an_assume_evaluated_again_prints_once() {
    let output = run("assume_print_once.tla", &[]);
    assert_eq!(output.matches("[Print]").count(), 1, "{output}");
}

/// A scenario reads `TLCGet("config").deadlock` from the cfg's `CHECK_DEADLOCK`, as
/// the check does.
#[test]
fn a_scenario_sees_check_deadlock_false_in_tlcget_config() {
    let output = run(
        "assume_config_deadlock.tla",
        &["--scenario", "step: x' = x"],
    );
    assert!(
        output.contains("Scenario completed successfully"),
        "{output}"
    );
}

/// `tla --validate`, which evaluates the ASSUMEs to translate a `PROPERTY`, reads
/// `TLCGet("config").deadlock` from the cfg's `CHECK_DEADLOCK FALSE`, as TLC
/// prints `<<"deadlock", FALSE>>`.
#[test]
fn validate_sees_check_deadlock_false_in_tlcget_config() {
    let output = run("assume_config_deadlock_property.tla", &["--validate"]).to_lowercase();
    assert!(output.contains("<<\"deadlock\", false>>"), "{output}");
    assert!(!output.contains("<<\"deadlock\", true>>"), "{output}");
}
