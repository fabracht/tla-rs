//! Invariants whose conjuncts are not evaluated again with values they were TRUE with, and
//! expressions whose value is kept while the variables they read do not change. The outcomes and
//! the numbers of states are those of TLC 1.8.0.

use std::process::Command;

const HEADER: &str = r"EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x, y, s
Init == x = 0 /\ y = 0 /\ s = {}
Next == \/ x < 5 /\ x' = x + 1 /\ UNCHANGED <<y, s>>
        \/ y < 5 /\ y' = y + 1 /\ UNCHANGED <<x, s>>
        \/ Cardinality(s) < 2 /\ s' = s \cup {x} /\ UNCHANGED <<x, y>>
";

/// What a run of `Spec` prints and its exit code, with `definitions` after [`HEADER`].
fn run(name: &str, definitions: &str, cfg: &str) -> (Option<i32>, String) {
    let dir = std::env::temp_dir().join(format!("tla_remembered_values_{name}"));
    std::fs::create_dir_all(&dir).unwrap();
    let module = format!("---- MODULE Spec ----\n{HEADER}{definitions}\n====\n");
    std::fs::write(dir.join("Spec.tla"), module).unwrap();
    let cfg = format!("CHECK_DEADLOCK FALSE\n{cfg}\n");
    std::fs::write(dir.join("Spec.cfg"), cfg).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg("Spec.tla")
        .env_remove("TLA_ENGINE")
        .current_dir(&dir)
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let text = [output.stdout, output.stderr].concat();
    (
        output.status.code(),
        String::from_utf8_lossy(&text).into_owned(),
    )
}

/// Asserts the exit code of [`run`] and that it prints `expected`.
fn assert_run(name: &str, definitions: &str, cfg: &str, exit_code: i32, expected: &str) {
    let (code, text) = run(name, definitions, cfg);
    assert_eq!(code, Some(exit_code), "{name}: {text}");
    assert!(text.contains(expected), "{name}: {expected}\n{text}");
}

const PLAIN: &str = "INIT Init\nNEXT Next\n";

/// A conjunct that was TRUE with each value of `x` and of `y` is FALSE with a pair of them.
#[test]
fn conjunct_of_two_variables_is_violated() {
    assert_run(
        "two_variables",
        r"Inv == x \in 0..5 /\ y \in 0..5 /\ (x + y < 9 \/ s = {})",
        &format!("{PLAIN}INVARIANT Inv"),
        12,
        "(Inv) violated",
    );
}

/// The operators and functions a conjunct uses read variables that its text does not name.
#[test]
fn conjunct_reads_variables_through_definitions() {
    assert_run(
        "through_definitions",
        r"Sum == x + y
RECURSIVE Below(_)
Below(n) == IF n = 0 THEN Sum ELSE Below(n - 1)
Down[n \in 0..2] == IF n = 0 THEN Sum ELSE Down[n - 1]
Inv == x < 6 /\ Below(2) < 11 /\ Down[2] < 10",
        &format!("{PLAIN}INVARIANT Inv"),
        12,
        "(Inv) violated",
    );
}

/// A conjunct that has no value in some state stops the search there.
#[test]
fn conjunct_without_a_value() {
    assert_run(
        "without_a_value",
        r"Inv == y < 6 /\ <<1, 2, 3, 4, 5>>[x + 1] > 0",
        &format!("{PLAIN}INVARIANT Inv"),
        76,
        "out of bounds",
    );
}

/// A conjunct that prints does so in each of the 372 states.
#[test]
fn conjunct_that_prints_is_evaluated_in_each_state() {
    let (code, text) = run(
        "prints",
        r#"Inv == x < 6 /\ PrintT("seen")"#,
        &format!("{PLAIN}INVARIANT Inv"),
    );
    assert_eq!(code, Some(0), "{text}");
    let printed = text
        .lines()
        .filter(|line| line.ends_with("\"seen\""))
        .count();
    assert_eq!(printed, 372, "{text}");
    assert!(text.contains(" 372 distinct states found"), "{text}");
}

/// A set that reads `s` is kept from one state to the next and made again when `s` changes.
#[test]
fn kept_set_follows_a_variable() {
    assert_run(
        "follows",
        r"Largest == CHOOSE m \in s \cup {0} : \A o \in s : o <= m
Halves == {h \in SUBSET s : Cardinality(h) * 2 = Cardinality(s)}
Inv == \A i \in s : i <= Largest /\ (Halves = {} \/ Cardinality(Halves) # 1 \/ s = {})
Few == Cardinality(Halves) < 2",
        &format!("{PLAIN}INVARIANTS Inv Few"),
        12,
        "(Few) violated",
    );
}
