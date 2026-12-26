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
    let directives = format!("CONSTANT Limit = 4\n{directives}");
    check_module("Post", name, &directives, arguments)
}

fn check_module(module: &str, name: &str, directives: &str, arguments: &[&str]) -> Run {
    check_with_engine("walker", module, name, directives, arguments)
}

fn check_with_engine(
    engine: &str,
    module: &str,
    name: &str,
    directives: &str,
    arguments: &[&str],
) -> Run {
    let cfg = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("postcondition_{name}.cfg"));
    std::fs::write(&cfg, format!("{directives}\n")).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .env("TLA_ENGINE", engine)
        .arg(format!("test_cases/postcondition/{module}.tla"))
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
    let named = fails.stdout.matches("Postcondition AllFound is false");
    assert_eq!(named.count(), 1, "{}", fails.stdout);
}

/// The statistics are those TLC has when the search ends, whatever ends it.
#[test]
fn the_final_statistics_are_those_of_tlc() {
    for (name, directives, status) in [
        (
            "outside_constraint",
            "INIT Zero\nNEXT Stay\nCONSTRAINT Positive\nPOSTCONDITION OneLevel",
            0,
        ),
        (
            "deadlock_above",
            "INIT OneOrTwo\nNEXT OnceFromOne\nPOSTCONDITIONS TwoInitial TwoLevels",
            11,
        ),
        (
            "initial_property",
            "INIT Repeated\nNEXT Stay\nPROPERTY Positive\nPOSTCONDITIONS OneLevel OneGenerated",
            13,
        ),
        (
            "initial_invariant",
            "INIT Repeated\nNEXT Stay\nINVARIANT Positive\nPOSTCONDITIONS OneLevel OneGenerated",
            12,
        ),
    ] {
        for engine in ["walker", "inference"] {
            let run = check_with_engine(engine, "Ends", name, directives, &[]);
            assert_eq!(run.status, Some(status), "{engine}, {name}: {}", run.stdout);
            assert!(!run.stdout.contains("Postcondition"), "{}", run.stdout);
        }
    }
}

/// `Init` generates the state with sum 1 twice, which `TLCGet("stats").initial` counts.
#[test]
fn equal_initial_states_are_counted_each_time() {
    let directives = "INIT Repeated\nNEXT Stay\nPOSTCONDITION SumsCounted";
    let run = check_module("Ends", "sums", directives, &[]);
    assert_eq!(run.status, Some(0), "{}{}", run.stdout, run.stderr);
}

#[test]
fn a_constant_that_is_not_a_boolean_exits_10() {
    let directives = "INIT Zero\nNEXT Stay\nPOSTCONDITION Text";
    let run = check_module("Ends", "text", directives, &[]);
    assert_eq!(run.status, Some(10), "{}{}", run.stdout, run.stderr);
}

/// As in TLC, which only evaluates the assumptions of such a module.
#[test]
fn a_postcondition_is_not_checked_without_a_search() {
    let run = check_module("NoVariables", "none", "POSTCONDITION Post", &[]);
    assert_eq!(run.status, Some(0), "{}{}", run.stdout, run.stderr);
}

/// `ASSUME TLCGet("distinct") = 0` holds for every value of a sweep.
#[test]
fn a_search_does_not_see_the_statistics_of_the_one_before() {
    let directives = "INIT Zero\nNEXT Stay\nPOSTCONDITION OneLevel";
    let run = check_module(
        "Ends",
        "sweep_assume",
        directives,
        &["--sweep", "Unused=1;2"],
    );
    assert_eq!(run.status, Some(0), "{}{}", run.stdout, run.stderr);
}

/// Each value of a sweep whose run finds a violation fails the sweep and is named.
#[test]
fn a_sweep_fails_on_a_violation() {
    let behavior = "INIT Init\nNEXT Next";
    for (name, directives, failure) in [
        (
            "sweep_invariant",
            format!("{behavior}\nCHECK_DEADLOCK FALSE\nINVARIANT Small"),
            "Invariant Small is violated",
        ),
        ("sweep_deadlock", behavior.to_string(), "Deadlock detected"),
        (
            "sweep_liveness",
            "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\nPROPERTY Reaches9".to_string(),
            "Liveness property Reaches9 is violated",
        ),
    ] {
        let run = check(name, &directives, &["--sweep", "Limit=4;5"]);
        assert_eq!(run.status, Some(1), "{name}: {}", run.stdout);
        assert_eq!(run.stdout.matches(failure).count(), 2, "{}", run.stdout);
    }
}

#[test]
fn a_sweep_counts_the_violations_it_continues_past() {
    let directives = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Small";
    let arguments = ["--sweep", "Limit=4;5", "--continue"];
    let run = check("sweep_continue", directives, &arguments);
    assert_eq!(run.status, Some(1), "{}", run.stdout);
    let named = run
        .stdout
        .matches("  Invariant Small is violated 2 time(s)\n");
    assert_eq!(named.count(), 2, "{}", run.stdout);
}

#[test]
fn a_sweep_fails_on_a_violated_refinement() {
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .args(["test_cases/postcondition/Refines.tla", "--sweep", "N=3;5"])
        .args(["--check-refinement", "Abstract"])
        .output()
        .expect("tla runs");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(1), "{stdout}");
    let named = stdout.matches("The refinement of Abstract is violated");
    assert_eq!(named.count(), 1, "{stdout}");
}
