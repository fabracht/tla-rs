use std::path::Path;
use std::process::Command;

struct Run {
    status: Option<i32>,
    stdout: String,
    stderr: String,
}

/// Checks `Post.tla`, which has 4 states and ends in a deadlock, with `directives`
/// as its cfg after `CONSTANT Limit = 4`.
fn check(name: &str, directives: &str, arguments: &[&str]) -> Run {
    let cfg = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("postcondition_{name}.cfg"));
    std::fs::write(&cfg, format!("CONSTANT Limit = 4\n{directives}\n")).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg("test_cases/postcondition/Post.tla")
        .arg("--config")
        .arg(&cfg)
        .args(arguments)
        .output()
        .expect("tla runs");
    Run {
        status: output.status.code(),
        stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
    }
}

fn check_only(postcondition: &str) -> Run {
    check(
        postcondition,
        &format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPOSTCONDITION {postcondition}"),
        &[],
    )
}

#[test]
fn a_postcondition_reads_what_the_search_leaves_behind() {
    for postcondition in ["AllFound", "Statistics", "StatisticsRecord", "Register"] {
        let run = check_only(postcondition);
        assert_eq!(run.status, Some(0), "{postcondition}: {}", run.stdout);
        assert!(run.stdout.contains("No errors found"), "{}", run.stdout);
        assert!(!run.stderr.contains("not yet supported"), "{}", run.stderr);
    }
}

#[test]
fn a_false_postcondition_exits_10() {
    let run = check_only("TooFew");
    assert_eq!(run.status, Some(10));
    assert!(run.stdout.contains("Postcondition TooFew is false."));
    assert!(!run.stdout.contains("No errors found"), "{}", run.stdout);
    assert!(run.stdout.contains("4 distinct states found"));
}

#[test]
fn a_postcondition_that_cannot_be_evaluated_exits_10() {
    for (postcondition, message) in [
        ("NotBoolean", "expected Bool, got Int"),
        ("Divides", "division by zero"),
        ("ReadsState", "undefined variable `x`"),
    ] {
        let run = check_only(postcondition);
        assert_eq!(run.status, Some(10), "{postcondition}");
        assert!(run.stdout.contains(message), "{}", run.stdout);
        assert!(
            run.stdout
                .contains(&format!("evaluating postcondition {postcondition}")),
            "{}",
            run.stdout
        );
    }
}

/// TLC refuses these when it reads the postcondition.
#[test]
fn a_postcondition_that_is_not_one_exits_255() {
    for (postcondition, message) in [
        (
            "Constant",
            "the postcondition Constant cannot be a constant",
        ),
        ("WithParameter", "must have zero parameters"),
        ("Missing", "not found in spec"),
    ] {
        let run = check_only(postcondition);
        assert_eq!(run.status, Some(255), "{postcondition}");
        assert!(run.stderr.contains(message), "{}", run.stderr);
    }
}

#[test]
fn postconditions_run_in_order_up_to_the_first_that_fails() {
    let run = check(
        "in_order",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPOSTCONDITIONS Printed TooFew\nPOSTCONDITION NotReached",
        &[],
    );
    assert_eq!(run.status, Some(10));
    let shown = format!("{}{}", run.stdout, run.stderr);
    assert_eq!(shown.matches("printed once").count(), 1, "{shown}");
    assert!(shown.contains("Postcondition TooFew is false."), "{shown}");
    assert!(!shown.contains("not reached"), "{shown}");
}

/// The exit status is that of the violation, and the postcondition is reported too.
#[test]
fn a_postcondition_is_checked_after_a_violation() {
    let behavior = "INIT Init\nNEXT Next";
    for (name, directives, status, violation) in [
        (
            "invariant",
            format!("{behavior}\nINVARIANT Small"),
            12,
            "violated!",
        ),
        ("deadlock", behavior.to_string(), 11, "Deadlock detected!"),
        (
            "liveness",
            "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\nPROPERTY Reaches9".to_string(),
            13,
            "Liveness property violated",
        ),
    ] {
        let run = check(name, &format!("{directives}\nPOSTCONDITION TooFew"), &[]);
        assert_eq!(run.status, Some(status), "{name}");
        assert!(run.stdout.contains(violation), "{}", run.stdout);
        assert!(
            run.stdout.contains("Postcondition TooFew is false."),
            "{}",
            run.stdout
        );
    }
}

/// `TLCGet("distinct") = 4` cannot be judged when the search stopped at a limit.
#[test]
fn a_postcondition_is_not_checked_after_a_limit() {
    let run = check(
        "limit",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPOSTCONDITION TooFew",
        &["--max-states", "2"],
    );
    assert_eq!(run.status, Some(1));
    assert!(run.stdout.contains("State limit reached"), "{}", run.stdout);
    assert!(!run.stdout.contains("Postcondition"), "{}", run.stdout);
}

#[test]
fn json_reports_a_failed_postcondition() {
    let directives = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPOSTCONDITION TooFew";
    let alone: serde_json::Value =
        serde_json::from_str(&check("json", directives, &["--json"]).stdout).unwrap();
    assert_eq!(alone["status"], "postcondition_violation");
    assert_eq!(alone["postcondition"]["name"], "TooFew");
    assert!(alone["postcondition"]["error"].is_null());

    let after: serde_json::Value = serde_json::from_str(
        &check(
            "json_invariant",
            &format!("{directives}\nINVARIANT Small"),
            &["--json"],
        )
        .stdout,
    )
    .unwrap();
    assert_eq!(after["status"], "invariant_violation");
    assert_eq!(after["stats"]["postcondition_failure"]["name"], "TooFew");
}

#[test]
fn a_sweep_fails_on_a_value_whose_postcondition_fails() {
    let directives = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPOSTCONDITION AllFound";
    let holds = check("sweep_holds", directives, &["--sweep", "Limit=4;4"]);
    assert_eq!(holds.status, Some(0), "{}", holds.stdout);
    let fails = check("sweep_fails", directives, &["--sweep", "Limit=4;5"]);
    assert_eq!(fails.status, Some(1), "{}", fails.stdout);
}
