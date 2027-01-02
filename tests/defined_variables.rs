//! Definitions of an extended or instanced module that stand for a variable or for its next
//! value: `=` and `\in` give the variable its value, on both state engines.

use std::process::Command;

const NAMES: &str = "---- MODULE Names ----
EXTENDS Integers
VARIABLES b, c
Now == c
Later == c'
LaterAgain == Later
Primed == Now'
InLet == LET z == c' IN z
Entry == c'[1]
Assign(v) == Later = v
Choose(v) == Later \\in {v, v + 1}
====
";

/// Checks a spec with the variables `b` and `c` of [`NAMES`], which `import` brings in, and
/// expects it to pass with `states` distinct states.
fn assert_states(name: &str, import: &str, init: &str, next: &str, states: usize) {
    let found = format!(" {states} distinct states found");
    assert_run(name, (import, init, next), 0, &found);
}

fn assert_run(name: &str, (import, init, next): (&str, &str, &str), exit_code: i32, found: &str) {
    for engine in ["walker", "inference"] {
        let dir = std::env::temp_dir().join(format!("tla_defined_variables_{name}_{engine}"));
        std::fs::create_dir_all(&dir).unwrap();
        let module =
            format!("---- MODULE Spec ----\n{import}\nInit == {init}\nNext == {next}\n====\n");
        std::fs::write(dir.join("Spec.tla"), module).unwrap();
        std::fs::write(dir.join("Names.tla"), NAMES).unwrap();
        std::fs::write(
            dir.join("Spec.cfg"),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        )
        .unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_tla"))
            .arg("Spec.tla")
            .env("TLA_ENGINE", engine)
            .current_dir(&dir)
            .output()
            .unwrap();
        let _ = std::fs::remove_dir_all(&dir);
        let text = String::from_utf8_lossy(&[output.stdout, output.stderr].concat()).into_owned();
        assert_eq!(
            output.status.code(),
            Some(exit_code),
            "{name} {engine}: {text}"
        );
        assert!(text.contains(found), "{name} {engine}: {text}");
    }
}

const EXTENDED: &str = "EXTENDS Names";
const START: &str = "b = 0 /\\ c = 0";

#[test]
fn a_definition_that_stands_for_a_next_value_is_assigned() {
    for definition in ["Later", "LaterAgain", "Primed", "InLet"] {
        let equal = format!("b' \\in 0..2 /\\ {definition} = b'");
        assert_states(&format!("equal_{definition}"), EXTENDED, START, &equal, 3);
        let within = format!("b' \\in 0..2 /\\ {definition} \\in {{b', 5}}");
        assert_states(&format!("within_{definition}"), EXTENDED, START, &within, 6);
    }
}

#[test]
fn an_operator_assigns_through_such_a_definition() {
    for (name, next, states) in [
        ("equal", "b' \\in 0..2 /\\ Assign(b')", 3),
        ("within", "b' \\in 0..2 /\\ Choose(b')", 6),
        ("either", "b' \\in 0..2 /\\ (Later = b' \\/ Later = 7)", 6),
        ("again", "b' \\in 0..2 /\\ Later = b' /\\ Later = 1", 2),
        ("read", "b' \\in 0..2 /\\ Later = b' /\\ Later < 2", 2),
    ] {
        assert_states(&format!("operator_{name}"), EXTENDED, START, next, states);
    }
}

#[test]
fn a_definition_of_an_instance_is_assigned() {
    let variables = "EXTENDS Integers\nVARIABLES b, c";
    for (name, import, next) in [
        (
            "named",
            format!("{variables}\nI == INSTANCE Names"),
            "I!Later = b'",
        ),
        (
            "named_operator",
            format!("{variables}\nI == INSTANCE Names"),
            "I!Assign(b')",
        ),
        (
            "unnamed",
            format!("{variables}\nINSTANCE Names"),
            "Later = b'",
        ),
        (
            "local",
            variables.to_owned(),
            "LET I == INSTANCE Names IN I!Later = b'",
        ),
    ] {
        let next = format!("b' \\in 0..2 /\\ {next}");
        assert_states(&format!("instance_{name}"), &import, START, &next, 3);
    }
}

#[test]
fn a_definition_that_stands_for_a_variable_is_assigned_in_init() {
    for (name, init, states) in [
        ("equal", "b = 0 /\\ Now = 0", 1),
        ("within", "b = 0 /\\ Now \\in 0..3", 4),
    ] {
        let next = "UNCHANGED <<b, c>>";
        assert_states(&format!("init_{name}"), EXTENDED, init, next, states);
    }
}

/// An entry of a next value is not the variable: it is compared.
#[test]
fn an_entry_of_a_next_value_is_compared() {
    let next = "b' \\in 0..2 /\\ c' = [i \\in 1..2 |-> b'] /\\ Entry = 1";
    assert_states("entry", EXTENDED, "b = 0 /\\ c = <<0, 0>>", next, 2);
}

/// An equality with an entry of such a definition does not give the variable a value.
#[test]
fn an_entry_of_a_definition_is_not_assigned() {
    for (name, entries) in [
        ("one", "Later[1] = 1"),
        ("two", "Later[1] = 1 /\\ Later[2] = 2"),
        ("all", "\\A i \\in 1..2 : Later[i] = 1"),
    ] {
        let next = format!("b' = b /\\ {entries}");
        let spec = (EXTENDED, "b = 0 /\\ c = <<0, 0>>", next.as_str());
        assert_run(
            &format!("entry_{name}"),
            spec,
            75,
            "undefined variable `c'`",
        );
    }
    let next = "b' = b /\\ c' = <<1, 2>> /\\ Later[1] = 1 /\\ Later[2] = 2";
    assert_states("entry_after", EXTENDED, "b = 0 /\\ c = <<0, 0>>", next, 2);
}
