//! TLC checks a state when it generates it, so what the states before an error in `Init`
//! (#808) or `Next` (#813) violate is reported, and the error only when they violate
//! nothing. Verdicts, counts and traces are TLC's, and so are the exit codes, except that TLC
//! exits 255 for an error in `Next`.

use std::path::PathBuf;
use std::process::Command;

const DEADLOCK_FREE: &str = "CHECK_DEADLOCK FALSE";
const INVARIANT_VIOLATED: i32 = 12;
const PROPERTY_VIOLATED: i32 = 13;
const ERROR: i32 = 75;
const INVARIANT_ERROR: i32 = 76;

const SPEC: &str = "---- MODULE Order ----
EXTENDS Integers, TLC
CONSTANTS m1, m2
VARIABLES x, y
Bad == 1 \\div 0
Swap == Permutations({m1, m2})
Init == x = 0 /\\ y = 0
Still == UNCHANGED <<x, y>>
InitThenBad == (x = 1 /\\ y = 0) \\/ (x = Bad /\\ y = 0)
InitTwo == (x = 1 /\\ y = 0) \\/ (x = 1 /\\ y = 0) \\/ (x = 2 /\\ y = 0) \\/ (x = Bad /\\ y = 0)
InitWitness == y = 0 /\\ \\E n \\in 0..2 : x = 6 \\div (2 - n)
InitPair == x \\in {0, 1} /\\ y = 1 \\div (1 - x)
InitModel == (x = m1 /\\ y = 0) \\/ (x = Bad /\\ y = 0)
InitNested == y = 0 /\\ (x \\in {4, 5} \\/ x = Bad)
InitSome == x \\in {2, 3, 4} /\\ y = 0
One == x' = 1 /\\ y' = y
Two == x' = 2 /\\ y' = y
Again == x' = x /\\ y' = y
Moved == x' = 1 /\\ y' = y + 1
Fails == x' = Bad /\\ y' = y
Step == One \\/ Fails
StepTwo == One \\/ Two \\/ One \\/ Fails
StepFirst == Fails \\/ One
StepAgain == Again \\/ Fails
StepMoved == Moved \\/ Fails
StepWitness == y' = y /\\ \\E n \\in 0..2 : x' = 6 \\div (2 - n)
StepPair == x' \\in {0, 1} /\\ y' = 1 \\div (1 - x')
StepSets == (One /\\ TLCSet(1, 1)) \\/ Fails
StepModel == (x' = m1 /\\ y' = y) \\/ Fails
StepNested == y' = y /\\ (x' = 7 \\/ x' = 8 \\/ x' = Bad)
StepGuarded == y' = y /\\ x > 5 /\\ x' = Bad
StepLater == (x > 2 /\\ x' = 9 /\\ y' = y) \\/ (x > 2 /\\ Fails)
StepDeep == (x < 4 /\\ x' = x + 1 /\\ y' = y) \\/ (x = 2 /\\ Fails)
StepStuck == (x > 5 /\\ One) \\/ Fails
NotOne == x # 1
NotTwo == x # 2
NotNine == x # 9
Below == x < 3
Zero == y = 0
NoModel == x \\notin {m1, m2}
Within == x < 1
Near == x' < 1
Fragile == 1 \\div (x - 1) < 9
Avoids == [][x' # 1]_<<x, y>>
AvoidsFragile == [][1 \\div (x' - 1) < 9]_<<x, y>>
Seen == y
====
";

struct Run {
    name: String,
    status: Option<i32>,
    stdout: String,
    stderr: String,
}

impl Run {
    fn says(&self, expected: &str) {
        let Run {
            name,
            stdout,
            stderr,
            ..
        } = self;
        assert!(
            stdout.contains(expected) || stderr.contains(expected),
            "{name}: expected `{expected}`: {stdout}{stderr}"
        );
    }

    fn does_not_say(&self, unexpected: &str) {
        let Run {
            name,
            stdout,
            stderr,
            ..
        } = self;
        assert!(
            !stdout.contains(unexpected) && !stderr.contains(unexpected),
            "{name}: unexpected `{unexpected}`: {stdout}{stderr}"
        );
    }
}

/// `tla` run on `SPEC` with each state generation engine.
fn runs(name: &str, cfg: &str, options: &[&str]) -> [Run; 2] {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("errors_in_order_{name}"));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Order.tla"), SPEC).unwrap();
    std::fs::write(
        dir.join("Order.cfg"),
        format!("CONSTANTS m1 = m1 m2 = m2\n{cfg}\n"),
    )
    .unwrap();
    ["walker", "inference"].map(|engine| {
        let output = Command::new(env!("CARGO_BIN_EXE_tla"))
            .arg("Order.tla")
            .args(options)
            .env("TLA_ENGINE", engine)
            .current_dir(&dir)
            .output()
            .unwrap();
        Run {
            name: format!("{name} {engine}"),
            status: output.status.code(),
            stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
            stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
        }
    })
}

/// Runs each case, a name, the cfg directives, the exit code and what the output says,
/// without the deadlock check.
fn assert_cases(cases: &[(&str, &str, i32, &[&str])]) {
    for (name, directives, status, expected) in cases {
        for run in runs(name, &format!("{directives}\n{DEADLOCK_FREE}"), &[]) {
            assert_eq!(run.status, Some(*status), "{}: {}", run.name, run.stderr);
            expected.iter().for_each(|text| run.says(text));
        }
    }
}

#[test]
fn a_violation_of_an_initial_state_comes_before_a_later_error() {
    assert_cases(&[
        (
            "init",
            "INIT InitThenBad\nNEXT Still\nINVARIANT NotOne",
            INVARIANT_VIOLATED,
            &["Invariant 0 (NotOne) violated!", "x = 1"],
        ),
        (
            "init_witness",
            "INIT InitWitness\nNEXT Still\nINVARIANT Below",
            INVARIANT_VIOLATED,
            &["Invariant 0 (Below) violated!", "x = 3"],
        ),
        (
            "init_pair",
            "INIT InitPair\nNEXT Still\nINVARIANT Zero",
            INVARIANT_VIOLATED,
            &["Invariant 0 (Zero) violated!", "y = 1"],
        ),
        (
            "init_outside",
            "INIT InitThenBad\nNEXT Still\nCONSTRAINT Within\nINVARIANT NotOne",
            INVARIANT_VIOLATED,
            &["Invariant 0 (NotOne) violated!"],
        ),
        (
            "init_symmetry",
            "INIT InitModel\nNEXT Still\nINVARIANT NoModel\nSYMMETRY Swap",
            INVARIANT_VIOLATED,
            &["Invariant 0 (NoModel) violated!"],
        ),
        (
            "init_property",
            "INIT InitThenBad\nNEXT Still\nPROPERTY NotOne",
            PROPERTY_VIOLATED,
            &["Property NotOne is violated by the initial state"],
        ),
        (
            "init_invariant_error",
            "INIT InitThenBad\nNEXT Still\nINVARIANT Fragile",
            ERROR,
            &["error occurred while evaluating invariant", "x = 1"],
        ),
    ]);
}

#[test]
fn an_error_of_init_is_reported_when_no_state_before_it_violates_anything() {
    let error: &[&str] = &["division by zero", "error occurred while evaluating Init"];
    assert_cases(&[
        (
            "init_clean",
            "INIT InitThenBad\nNEXT Still\nINVARIANT NotTwo",
            ERROR,
            error,
        ),
        (
            "init_nested",
            "INIT InitNested\nNEXT Still\nINVARIANT NotOne",
            ERROR,
            error,
        ),
        (
            "init_view",
            "INIT InitTwo\nNEXT Still\nINVARIANT NotTwo\nVIEW Seen",
            ERROR,
            error,
        ),
    ]);
}

#[test]
fn a_violation_of_a_successor_comes_before_a_later_error() {
    let two = "2 states generated, 2 distinct states found, 0 states left on queue.";
    assert_cases(&[
        (
            "step",
            "INIT Init\nNEXT Step\nINVARIANT NotOne",
            INVARIANT_VIOLATED,
            &["Invariant 0 (NotOne) violated!", "x = 1  (was: 0)", two],
        ),
        (
            "step_two",
            "INIT Init\nNEXT StepTwo\nINVARIANT NotTwo",
            INVARIANT_VIOLATED,
            &["x = 2  (was: 0)", "3 states generated, 3 distinct"],
        ),
        (
            "step_witness",
            "INIT Init\nNEXT StepWitness\nINVARIANT Below",
            INVARIANT_VIOLATED,
            &["x = 3  (was: 0)", two],
        ),
        (
            "step_pair",
            "INIT Init\nNEXT StepPair\nINVARIANT Zero",
            INVARIANT_VIOLATED,
            &["y = 1  (was: 0)", two],
        ),
        (
            "step_register",
            "INIT Init\nNEXT StepSets\nINVARIANT NotOne",
            INVARIANT_VIOLATED,
            &["x = 1  (was: 0)", two],
        ),
        (
            "step_outside",
            "INIT Init\nNEXT Step\nCONSTRAINT Within\nINVARIANT NotOne",
            INVARIANT_VIOLATED,
            &["x = 1  (was: 0)", "2 states generated, 1 distinct"],
        ),
        (
            "step_outside_action",
            "INIT Init\nNEXT Step\nACTION_CONSTRAINT Near\nINVARIANT NotOne",
            INVARIANT_VIOLATED,
            &["x = 1  (was: 0)", "2 states generated, 1 distinct"],
        ),
        (
            "step_symmetry",
            "INIT Init\nNEXT StepModel\nINVARIANT NoModel\nSYMMETRY Swap",
            INVARIANT_VIOLATED,
            &["Invariant 0 (NoModel) violated!", two],
        ),
        (
            "step_view",
            "INIT Init\nNEXT StepMoved\nINVARIANT NotOne\nVIEW Seen",
            INVARIANT_VIOLATED,
            &["x = 1  (was: 0)", two],
        ),
        (
            "step_property",
            "INIT Init\nNEXT Step\nPROPERTY Avoids",
            PROPERTY_VIOLATED,
            &["Action property Avoids is violated", "x = 1  (was: 0)", two],
        ),
        (
            "step_later",
            "INIT InitSome\nNEXT StepLater\nINVARIANT NotNine",
            INVARIANT_VIOLATED,
            &["x = 9  (was: 3)", "4 states generated, 4 distinct"],
        ),
    ]);
}

#[test]
fn an_error_of_a_check_on_a_successor_comes_before_a_later_error_of_next() {
    assert_cases(&[
        (
            "step_constraint_error",
            "INIT Init\nNEXT Step\nCONSTRAINT Fragile",
            ERROR,
            &["evaluating CONSTRAINT on a successor of Next", "x = 1"],
        ),
        (
            "step_property_error",
            "INIT Init\nNEXT Step\nPROPERTY AvoidsFragile",
            ERROR,
            &["evaluating an action PROPERTY on a successor", "x = 1"],
        ),
        (
            "step_invariant_error",
            "INIT Init\nNEXT Step\nINVARIANT Fragile",
            INVARIANT_ERROR,
            &["error occurred while evaluating invariant", "x = 1"],
        ),
    ]);
}

#[test]
fn an_error_of_next_is_reported_when_no_successor_before_it_violates_anything() {
    for (name, directives) in [
        ("step_clean", "NEXT StepTwo\nINVARIANT NotNine"),
        ("step_nested", "NEXT StepNested\nINVARIANT NotOne"),
        ("step_first", "NEXT StepFirst\nINVARIANT NotOne"),
        ("step_known", "NEXT StepAgain\nINVARIANT NotOne"),
        ("step_merged", "NEXT StepTwo\nINVARIANT NotOne\nVIEW Seen"),
        ("step_stuck", "NEXT StepStuck\nCHECK_DEADLOCK TRUE"),
        (
            "step_none_kept",
            "NEXT Step\nCONSTRAINT Within\nCHECK_DEADLOCK TRUE",
        ),
    ] {
        for run in runs(name, &format!("INIT Init\n{directives}"), &[]) {
            assert_eq!(run.status, Some(ERROR), "{}: {}", run.name, run.stderr);
            run.says("division by zero");
            run.says("error occurred while evaluating Next");
            run.says("State 0\n  x = 0\n  y = 0\n");
            run.does_not_say("State 1");
        }
    }
    let not_reached = "INIT Init\nNEXT StepGuarded\nCHECK_DEADLOCK FALSE";
    for run in runs("step_guarded", not_reached, &[]) {
        assert_eq!(run.status, Some(0), "{}: {}", run.name, run.stderr);
        run.says("1 states generated, 1 distinct");
    }
}

/// TLC `-continue` prints each violation when it finds it, and exits with the error's code.
#[test]
fn the_violations_before_an_error_are_reported_with_it_under_continue() {
    let evaluating_next = "error occurred while evaluating Next";
    let cases: &[(&str, &str, &[&str])] = &[
        (
            "continue_init",
            "INIT InitTwo\nNEXT Still\nINVARIANTS NotOne NotTwo",
            &[
                "NotOne: 1 violation(s)",
                "NotTwo: 1 violation(s)",
                "First violation trace (NotOne, 1 states)",
                "error occurred while evaluating Init",
            ],
        ),
        (
            "continue_step",
            "INIT Init\nNEXT StepTwo\nINVARIANTS NotOne NotTwo",
            &[
                "NotOne: 1 violation(s)",
                "NotTwo: 1 violation(s)",
                "First violation trace (NotOne, 2 states)",
                evaluating_next,
            ],
        ),
        (
            "continue_earlier_step",
            "INIT Init\nNEXT StepDeep\nINVARIANT NotOne",
            &[
                "NotOne: 1 violation(s)",
                "First violation trace (NotOne, 2 states)",
                evaluating_next,
            ],
        ),
        (
            "continue_property",
            "INIT Init\nNEXT Step\nPROPERTY Avoids",
            &[
                "Avoids: 1 violation(s)",
                "First property violation trace (Avoids, 2 states)",
                evaluating_next,
            ],
        ),
        (
            "continue_register",
            "INIT Init\nNEXT StepSets\nINVARIANT NotOne",
            &["NotOne: 1 violation(s)", evaluating_next],
        ),
    ];
    for (name, directives, expected) in cases {
        let cfg = format!("{directives}\n{DEADLOCK_FREE}");
        for run in runs(name, &cfg, &["--continue"]) {
            assert_eq!(run.status, Some(ERROR), "{}: {}", run.name, run.stderr);
            expected.iter().for_each(|text| run.says(text));
        }
    }
}

#[test]
fn json_lists_the_violations_before_an_error_under_continue() {
    let step = format!("INIT Init\nNEXT Step\nINVARIANT NotOne\n{DEADLOCK_FREE}");
    for run in runs("json", &step, &["--continue", "--json"]) {
        assert_eq!(run.status, Some(ERROR), "{}: {}", run.name, run.stderr);
        run.says(r#""status": "next_error""#);
        run.says(r#""violations_by_invariant": [{"name": "NotOne", "count": 1}]"#);
        run.says(r#""max_depth": 2"#);
    }
    let clean = format!("INIT Init\nNEXT Step\nINVARIANT NotNine\n{DEADLOCK_FREE}");
    for run in runs("json_clean", &clean, &["--continue", "--json"]) {
        run.says(r#""status": "next_error""#);
        run.does_not_say(r#""stats""#);
    }
}
