//! A `VIEW` that has several values for one state, such as one that reads the level: the
//! search keeps an entry for each value, as TLC does (#756). The counts and verdicts are
//! TLC's, unless a test says otherwise.

use std::path::PathBuf;
use std::process::Command;

const HOLDS: i32 = 0;
const INVARIANT_VIOLATED: i32 = 12;
const PROPERTY_VIOLATED: i32 = 13;

const TURNS: &str = "---- MODULE Turns ----
EXTENDS Integers, TLC, Sequences, TLCExt
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
Fair == Init /\\ [][Next]_x /\\ WF_x(Next)
C == TLCGet(\"level\") < 6
ByLevel == <<x, TLCGet(\"level\")>>
ByFirstLevels == <<x, IF TLCGet(\"level\") < 4 THEN TLCGet(\"level\") ELSE 4>>
Early == TLCGet(\"level\") < 5
PathToHere == Len(Trace) = TLCGet(\"level\")
AtZero == x = 0
StaysZero == <>[](x = 0)
OftenOne == []<>(x = 1)
====
";

const HIDDEN: &str = "---- MODULE Hidden ----
EXTENDS Integers, TLC
VARIABLES x, h
Init == x = 0 /\\ h = 0
Next == x' = (x + 1) % 3 /\\ h' \\in {h, h + 1}
Fair == Init /\\ [][Next]_<<x, h>> /\\ WF_<<x, h>>(Next)
V == <<x, IF TLCGet(\"level\") < 6 THEN TLCGet(\"level\") ELSE 6>>
OftenOne == []<>(x = 1)
NeverTwo == <>[](x # 2)
====
";

const CHOICE: &str = "---- MODULE Choice ----
EXTENDS Integers, TLC
CONSTANTS a, b
VARIABLE p
Init == p \\in {a, b}
Next == p' \\in {a, b}
Renamings == Permutations({a, b})
C == TLCGet(\"level\") < 4
V == <<p, TLCGet(\"level\")>>
Early == TLCGet(\"level\") < 3
====
";

const COPIES: &str = "---- MODULE Copies ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\\ TLCSet(1, 0) /\\ TLCSet(2, 0)
InitTwice == \\E n \\in 1..2 : TLCSet(1, n) /\\ x = 0
Up == x < 2 /\\ x' = x + 1
Twice == \\/ x = 0 /\\ \\E n \\in 1..2 : TLCSet(1, n) /\\ x' = 1
         \\/ x = 1 /\\ TLCSet(2, TLCGet(2) + 1) /\\ x' = 1 + TLCGet(2)
Repeated == \\/ x = 0 /\\ x' \\in {1}
            \\/ x = 0 /\\ x' \\in {2}
            \\/ x = 0 /\\ x' \\in {1}
            \\/ x > 0 /\\ x' = 0
Steps == x < 4 /\\ \\E n \\in 1..2 : TLCSet(1, n) /\\ x' = x + n
ByRegister == <<x, TLCGet(1)>>
ByCount == <<x, TLCGet(\"distinct\")>>
RegisterAlone == TLCGet(1)
Itself == x
FourLevels == TLCGet(\"level\") < 5
SecondCopy == x = 0 \\/ TLCGet(1) = 2
Grows == x' >= x
Small == x < 3
BelowTwo == x < 2
TwoOrSecond == x \\in {0, 2} \\/ TLCGet(1) = 2
FewStates == TLCGet(\"distinct\") < 11
====
";

struct Outcome {
    exit_code: Option<i32>,
    stdout: String,
    stderr: String,
}

fn directory(name: &str, module: &str, source: &str, cfg: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("view_values_{name}"));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join(format!("{module}.tla")), source).unwrap();
    std::fs::write(dir.join(format!("{module}.cfg")), cfg).unwrap();
    dir
}

/// The outcome of each state generation engine with each liveness engine.
fn outcomes(name: &str, source: &str, cfg: &str, options: &[&str]) -> Vec<(String, Outcome)> {
    let module = source.split_whitespace().nth(2).unwrap();
    let dir = directory(name, module, source, cfg);
    let engines = ["walker", "inference"]
        .into_iter()
        .flat_map(|engine| [(engine, "tableau"), (engine, "legacy")]);
    engines
        .map(|(engine, liveness)| {
            let output = Command::new(env!("CARGO_BIN_EXE_tla"))
                .arg(format!("{module}.tla"))
                .args(["--liveness-engine", liveness])
                .args(options)
                .env("TLA_ENGINE", engine)
                .current_dir(&dir)
                .output()
                .unwrap();
            let outcome = Outcome {
                exit_code: output.status.code(),
                stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
                stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
            };
            (format!("{name} {engine} {liveness}"), outcome)
        })
        .collect()
}

fn assert_outcome(name: &str, source: &str, cfg: &str, exit_code: i32, counts: (usize, usize)) {
    let (generated, distinct) = counts;
    let found = format!("{generated} states generated, {distinct} distinct states found");
    for (run, outcome) in outcomes(name, source, cfg, &[]) {
        let Outcome { stdout, stderr, .. } = &outcome;
        assert_eq!(
            outcome.exit_code,
            Some(exit_code),
            "{run}: {stdout}{stderr}"
        );
        assert!(stdout.contains(&found), "{run}: {stdout}");
    }
}

const BY_LEVEL: &str = "INIT Init\nNEXT Next\nCONSTRAINT C\nVIEW ByLevel\n";

#[test]
fn a_state_is_explored_for_each_of_its_view_values() {
    assert_outcome("all", TURNS, BY_LEVEL, HOLDS, (6, 5));
    let late = format!("{BY_LEVEL}INVARIANT Early\n");
    assert_outcome("late", TURNS, &late, INVARIANT_VIOLATED, (5, 5));
    let bounded = "INIT Init\nNEXT Next\nVIEW ByFirstLevels\n";
    assert_outcome("bounded", TURNS, bounded, HOLDS, (6, 5));
}

/// `Trace`, the counterexample and the exported graph follow the path through the entries,
/// which passes the same state several times. TLC 1.8.0 has no `Trace`.
#[test]
fn a_path_can_pass_a_state_twice() {
    let traced = "INIT Init\nNEXT Next\nVIEW ByFirstLevels\nINVARIANT PathToHere\n";
    assert_outcome("path", TURNS, traced, HOLDS, (6, 5));
    let late = format!("{BY_LEVEL}INVARIANT Early\n");
    for (run, outcome) in outcomes("steps", TURNS, &late, &["--export-dot", "graph.dot"]) {
        for step in [
            "State 4 of 4 [FINAL]\n  x = 0  (was: 1) *",
            "State 3 of 4\n  x = 1",
        ] {
            assert!(outcome.stdout.contains(step), "{run}: {}", outcome.stdout);
        }
    }
    let graph = directory("steps", "Turns", TURNS, &late).join("graph.dot");
    let graph = std::fs::read_to_string(graph).unwrap();
    assert_eq!(graph.matches("[label=\"x=").count(), 5, "{graph}");
    assert!(graph.contains("s3 -> s4"), "{graph}");
}

/// The two violations are those at levels 5 and 6, the second outside the `CONSTRAINT`.
/// TLC has no property counts: they are over the states it calls distinct.
#[test]
fn every_entry_is_counted() {
    let cfg = format!("{BY_LEVEL}INVARIANT Early\n");
    let options = ["--continue", "--count-satisfying", "AtZero"];
    for (run, outcome) in outcomes("counted", TURNS, &cfg, &options) {
        for count in ["2 violation(s) found across 5 states", "AtZero: 3/5"] {
            assert!(outcome.stdout.contains(count), "{run}: {}", outcome.stdout);
        }
    }
}

/// Liveness is checked on the states and steps of the specification, whatever the `VIEW`
/// (*Specifying Systems*, page 244). TLC checks it on the entries, and passes `StaysZero`
/// under `ByLevel`, whose entries stop at the level that `C` allows.
#[test]
fn a_view_does_not_change_what_a_property_means() {
    let by_level = "SPECIFICATION Fair\nCONSTRAINT C\nVIEW ByLevel\nPROPERTY";
    let bounded = "SPECIFICATION Fair\nVIEW ByFirstLevels\nPROPERTY";
    for (name, cfg) in [("live_level", by_level), ("live_bounded", bounded)] {
        for (property, exit_code) in [("StaysZero", PROPERTY_VIOLATED), ("OftenOne", HOLDS)] {
            let name = format!("{name}_{property}");
            let cfg = format!("{cfg} {property}\n");
            assert_outcome(&name, TURNS, &cfg, exit_code, (6, 5));
        }
    }
}

/// `h` grows forever, so liveness is checked on the entries, with a warning.
#[test]
fn liveness_on_the_entries_tells_them_apart() {
    for (property, exit_code) in [("NeverTwo", PROPERTY_VIOLATED), ("OftenOne", HOLDS)] {
        let cfg = format!("SPECIFICATION Fair\nVIEW V\nPROPERTY {property}\n");
        let name = format!("hidden_{property}");
        assert_outcome(&name, HIDDEN, &cfg, exit_code, (17, 8));
        for (run, outcome) in outcomes(&name, HIDDEN, &cfg, &[]) {
            let warned = outcome.stderr.contains("on the states the VIEW keeps");
            assert!(warned, "{run}: {}", outcome.stderr);
        }
    }
}

#[test]
fn a_representative_state_is_explored_for_each_of_its_view_values() {
    let cfg = "CONSTANTS a = a b = b\nINIT Init\nNEXT Next\nCONSTRAINT C\nVIEW V\n";
    assert_outcome("choice", CHOICE, cfg, HOLDS, (14, 6));
    let symmetric = format!("{cfg}SYMMETRY Renamings\n");
    assert_outcome("symmetric", CHOICE, &symmetric, HOLDS, (8, 3));
    let late = format!("{symmetric}INVARIANT Early\n");
    assert_outcome("symmetric_late", CHOICE, &late, INVARIANT_VIOLATED, (5, 3));
}

/// A successor or an initial state generated twice is taken twice when the register or the
/// statistics its `VIEW` or `CONSTRAINT` reads changed in between.
#[test]
fn equal_states_of_one_step_are_told_apart() {
    for (name, cfg, exit_code, counts) in [
        (
            "initial",
            "INIT InitTwice\nNEXT Up\nVIEW ByRegister",
            HOLDS,
            (5, 4),
        ),
        (
            "registers",
            "INIT Init\nNEXT Twice\nVIEW ByRegister",
            HOLDS,
            (5, 5),
        ),
        (
            "registers_small",
            "INIT Init\nNEXT Twice\nVIEW ByRegister\nINVARIANT Small",
            INVARIANT_VIOLATED,
            (5, 5),
        ),
        (
            "count",
            "INIT Init\nNEXT Repeated\nVIEW ByCount\nCONSTRAINT FourLevels",
            HOLDS,
            (25, 16),
        ),
        (
            "count_few",
            "INIT Init\nNEXT Repeated\nVIEW ByCount\nCONSTRAINT FourLevels\nINVARIANT FewStates",
            INVARIANT_VIOLATED,
            (11, 11),
        ),
        (
            "second_copy",
            "INIT Init\nNEXT Twice\nVIEW Itself\nCONSTRAINT SecondCopy",
            HOLDS,
            (4, 3),
        ),
    ] {
        let cfg = format!("{cfg}\nCHECK_DEADLOCK FALSE\n");
        assert_outcome(name, COPIES, &cfg, exit_code, counts);
    }
}

/// The `VIEW` and the invariants are evaluated for each successor as it is generated also
/// with an `ACTION_CONSTRAINT`, so one that always holds changes nothing.
#[test]
fn an_action_constraint_that_holds_changes_nothing() {
    for (name, view, exit_code, counts) in [
        ("register", "VIEW ByRegister", HOLDS, (13, 9)),
        (
            "register_alone",
            "VIEW RegisterAlone\nINVARIANT BelowTwo",
            INVARIANT_VIOLATED,
            (3, 3),
        ),
        (
            "without_view",
            "INVARIANT TwoOrSecond",
            INVARIANT_VIOLATED,
            (2, 2),
        ),
    ] {
        for constraint in ["", "ACTION_CONSTRAINT Grows"] {
            let cfg =
                format!("INIT Init\nNEXT Steps\n{view}\n{constraint}\nCHECK_DEADLOCK FALSE\n");
            assert_outcome(name, COPIES, &cfg, exit_code, counts);
        }
    }
}
