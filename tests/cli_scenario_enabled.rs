use std::process::Command;

/// The output of a scenario on a spec without `ENABLED` whose one step is `step`.
fn run_step(step: &str) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .args(["enabled_primed_argument_scenario.tla", "--scenario", step])
        .current_dir("test_cases/should_pass/enabled_primed_argument")
        .output()
        .expect("tla runs");
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

/// An `ENABLED` written in a scenario step binds the primes of a `LET` binding or
/// an operator argument it reads, as in TLC, although the spec has no `ENABLED`:
/// `x' = 1` is never also `x' = 0`, so no transition matches (#276).
#[test]
fn an_enabled_in_a_scenario_step_substitutes_a_primed_binding() {
    for step in [
        "step: LET n == x' IN ENABLED (n = 1 /\\ x' = 0)",
        "step: LET Op(a) == ENABLED (a = 1 /\\ x' = 0) IN Op(x')",
    ] {
        let output = run_step(step);
        assert!(
            output.contains("no transition matches condition"),
            "{step}: {output}"
        );
    }
}
