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

/// The `PrintT` of an ASSUME that then fails on enumerating `Nat` prints once, as in TLC.
#[test]
fn an_assume_that_fails_prints_once() {
    let output = run("assume_print_once.tla", &[]);
    assert_eq!(output.matches("[Print]").count(), 1, "{output}");
    assert!(
        output.contains("cannot enumerate the infinite set Nat"),
        "{output}"
    );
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
