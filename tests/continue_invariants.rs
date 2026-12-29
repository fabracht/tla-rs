//! What a search reports that goes on after a violation or ends before it has seen every state.

use std::process::Command;

const COUNTER: &str = "---- MODULE Counter ----\nEXTENDS Integers, TLC\nCONSTANT N, Mode\n\
    VARIABLE x\nInit == x \\in {0, 7}\n\
    Next == \\/ x < N /\\ x' = x + 1\n        \\/ Mode = \"error\" /\\ x = N /\\ x' = x + \"a\"\n\
    NotSeven == x # 7 /\\ x # 1\nSmall == x < 1\nLast == x # 2 /\\ x < 7\n\
    Failing == x # 7 \\/ x + \"a\" = 1\nRemembers == TLCSet(1, x)\n\
    Remembered == TLCGet(1) < 7\nBelowTwo == x # 2\nEven == x % 2 = 0\n\
    Same == INSTANCE Abstract\n====\n";

const ABSTRACT: &str = "---- MODULE Abstract ----\nEXTENDS Integers\nVARIABLE x\n\
    Init == x \\in {0, 7}\nNext == x < 1 /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x\n====\n";

struct Outcome {
    code: Option<i32>,
    text: String,
}

impl Outcome {
    fn assert_shows(&self, expected: &str) {
        assert!(self.text.contains(expected), "{expected}: {}", self.text);
    }
}

fn run(name: &str, invariants: &str, args: &[&str]) -> [Outcome; 2] {
    ["walker", "inference"].map(|engine| {
        let dir = std::env::temp_dir().join(format!("tla_continue_{name}_{engine}"));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("Counter.tla"), COUNTER).unwrap();
        std::fs::write(dir.join("Abstract.tla"), ABSTRACT).unwrap();
        let cfg = format!("INIT Init\nNEXT Next\n{invariants}\n");
        std::fs::write(dir.join("Counter.cfg"), cfg).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_tla"))
            .arg("Counter.tla")
            .args(args)
            .env("TLA_ENGINE", engine)
            .current_dir(&dir)
            .output()
            .unwrap();
        let _ = std::fs::remove_dir_all(&dir);
        Outcome {
            code: output.status.code(),
            text: String::from_utf8_lossy(&[output.stdout, output.stderr].concat()).into_owned(),
        }
    })
}

const TWO: [&str; 4] = ["-c", "N=2", "-c", "Mode=\"ok\""];
const FAILING: [&str; 4] = ["-c", "N=2", "-c", "Mode=\"error\""];

/// `--continue` checks every invariant on an initial state and, on a successor, those up to the
/// first violated one, as TLC's `-continue` does (#469).
#[test]
fn an_initial_state_is_checked_for_every_invariant() {
    let args = [&TWO[..], &["--allow-deadlock", "--continue", "--json"]].concat();
    for outcome in run("all", "INVARIANTS NotSeven Small Last", &args) {
        outcome.assert_shows("\"violation_count\": 5");
        for violated in [
            "{\"name\": \"NotSeven\", \"count\": 2}",
            "{\"name\": \"Small\", \"count\": 2}",
            "{\"name\": \"Last\", \"count\": 1}",
        ] {
            outcome.assert_shows(violated);
        }
    }
}

/// An invariant after a violated one is evaluated on an initial state, so its error is reported
/// after the violation.
#[test]
fn an_error_after_a_violation_is_reported() {
    let args = [&TWO[..], &["--allow-deadlock", "--continue"]].concat();
    for outcome in run("error", "INVARIANTS NotSeven Failing", &args) {
        outcome.assert_shows("NotSeven: 1 violation(s)");
        outcome.assert_shows("error: type mismatch");
        assert_ne!(outcome.code, Some(0), "{}", outcome.text);
    }
}

/// The same holds where the invariants are evaluated as each state is generated, because they
/// use a register.
#[test]
fn invariants_with_registers_are_all_checked() {
    let args = [&TWO[..], &["--allow-deadlock", "--continue", "--json"]].concat();
    for outcome in run(
        "registers",
        "INVARIANTS Remembers NotSeven Remembered",
        &args,
    ) {
        outcome.assert_shows("{\"name\": \"NotSeven\", \"count\": 2}");
        outcome.assert_shows("{\"name\": \"Remembered\", \"count\": 1}");
    }
}

/// The states counted by `--count-satisfying` are reported however the search ends (#410).
#[test]
fn counts_are_reported_when_the_search_ends_early() {
    let unlimited = ["--count-satisfying", "Even"];
    let limited =
        |limit: &'static str, value: &'static str| [&unlimited[..], &[limit, value]].concat();
    for (name, constants, invariants, args, status, satisfied, total) in [
        ("deadlock", TWO, "", unlimited.to_vec(), "deadlock", 1, 2),
        (
            "states",
            TWO,
            "",
            [&limited("--max-states", "3")[..], &["--allow-deadlock"]].concat(),
            "max_states_exceeded",
            1,
            3,
        ),
        (
            "depth",
            TWO,
            "",
            [&limited("--max-depth", "1")[..], &["--allow-deadlock"]].concat(),
            "max_depth_exceeded",
            1,
            2,
        ),
        (
            "violation",
            TWO,
            "INVARIANT BelowTwo",
            [&unlimited[..], &["--allow-deadlock"]].concat(),
            "invariant_violation",
            1,
            3,
        ),
        (
            "step",
            FAILING,
            "",
            [&unlimited[..], &["--allow-deadlock"]].concat(),
            "next_error",
            2,
            4,
        ),
    ] {
        let args = [&constants[..], &args].concat();
        let in_json = [&args[..], &["--json"]].concat();
        for outcome in run(&format!("counts_{name}_json"), invariants, &in_json) {
            outcome.assert_shows(&format!("\"status\": \"{status}\""));
            outcome.assert_shows(&format!(
                "\"properties\": [{{\"name\": \"Even\", \"satisfied\": {satisfied}, "
            ));
            outcome.assert_shows(&format!("\"total\": {total}, "));
        }
        for outcome in run(&format!("counts_{name}"), invariants, &args) {
            outcome.assert_shows(&format!("Even: {satisfied}/{total} satisfied"));
        }
    }
}

#[test]
fn a_sweep_shows_the_counts_of_a_run_that_deadlocks() {
    let args = [
        "-c",
        "Mode=\"ok\"",
        "--sweep",
        "N=1;2",
        "--count-satisfying",
        "Even",
    ];
    for outcome in run("sweep", "", &args) {
        outcome.assert_shows("Even");
        assert!(!outcome.text.contains("n/a"), "{}", outcome.text);
    }
}

/// A row about a run that ended early says so, and one about an error has its counts too.
#[test]
fn a_sweep_says_when_a_row_is_about_a_part_of_the_states() {
    let early = "The search ended early: the row is about the";
    let sweep = ["--sweep", "N=1;2", "--count-satisfying", "Even"];
    let with = |mode, more: &[&'static str]| [&["-c", mode][..], &sweep, more].concat();
    let ok = "Mode=\"ok\"";
    for (name, args, is_early) in [
        ("complete", with(ok, &["--allow-deadlock"]), false),
        ("deadlock", with(ok, &[]), true),
        (
            "limit",
            with(ok, &["--allow-deadlock", "--max-states", "1"]),
            true,
        ),
    ] {
        for outcome in run(&format!("early_{name}"), "", &args) {
            assert_eq!(outcome.text.contains(early), is_early, "{}", outcome.text);
        }
    }
    let going_on = with(ok, &["--allow-deadlock", "--continue"]);
    let refining = [&going_on[..], &["--check-refinement", "Same"]].concat();
    for (name, checked, args, is_early) in [
        ("continued", "INVARIANT NotSeven", &going_on, false),
        ("initial", "PROPERTY Small", &going_on, true),
        ("refinement", "INVARIANT NotSeven", &refining, true),
    ] {
        for outcome in run(&format!("early_{name}"), checked, args) {
            assert_eq!(outcome.text.contains(early), is_early, "{}", outcome.text);
        }
    }
    let failing = [&FAILING[2..], &sweep, &["--allow-deadlock"]].concat();
    for outcome in run("early_error", "", &failing) {
        outcome.assert_shows("ERROR");
        outcome.assert_shows(early);
        assert!(outcome.text.contains("%)"), "{}", outcome.text);
    }
}

/// A state taken from the queue when a limit stops the search is not one it explored (#414).
#[test]
fn a_limit_does_not_count_the_state_it_stops_at() {
    for (name, limit, value, explored, left) in [
        ("states", "--max-states", "3", 3, 1),
        ("depth", "--max-depth", "1", 2, 1),
    ] {
        let args = [&TWO[..], &["--allow-deadlock", "--json", limit, value]].concat();
        for outcome in run(&format!("limit_{name}"), "", &args) {
            outcome.assert_shows(&format!("\"states_explored\": {explored},"));
            outcome.assert_shows(&format!("\"states_left_on_queue\": {left},"));
        }
    }
}
