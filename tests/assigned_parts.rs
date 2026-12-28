//! What a conjunct about a part of a primed variable means, `f'[1] = 1`, and the variable that
//! `x' \subseteq S` gives its subsets, on both state engines.

use std::process::Command;

enum Expected {
    States(usize),
    Error(&'static str),
}

use Expected::{Error, States};

const PAIR: &str = "f = <<0, 0>>";
const NESTED: &str = "f = <<<<0, 0>>, 1>>";
const RECORD: &str = "f = [a |-> 0, b |-> 0]";
const EMPTY: &str = "f = {}";

fn assert_run(name: &str, init: &str, next: &str, expected: Expected) {
    for engine in ["walker", "inference"] {
        let dir = std::env::temp_dir().join(format!("tla_assigned_parts_{name}_{engine}"));
        std::fs::create_dir_all(&dir).unwrap();
        let module = format!(
            "---- MODULE Spec ----\nEXTENDS Integers\nVARIABLES b, f\nNewF == f'\n\
             Init == b = 0 /\\ {init}\nNext == {next}\n====\n"
        );
        std::fs::write(dir.join("Spec.tla"), module).unwrap();
        let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
        std::fs::write(dir.join("Spec.cfg"), cfg).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_tla"))
            .arg("Spec.tla")
            .env("TLA_ENGINE", engine)
            .current_dir(&dir)
            .output()
            .unwrap();
        let _ = std::fs::remove_dir_all(&dir);
        let text = String::from_utf8_lossy(&[output.stdout, output.stderr].concat()).into_owned();
        let (exit_code, found) = match expected {
            States(count) => (0, format!(" {count} distinct states found")),
            Error(message) => (75, message.to_owned()),
        };
        assert_eq!(
            output.status.code(),
            Some(exit_code),
            "{name} {engine}: {text}"
        );
        assert!(text.contains(&found), "{name} {engine}: {text}");
    }
}

/// A step that says what a part of a variable is and nothing about the others leaves the
/// variable without a next value (#356).
#[test]
fn a_part_does_not_give_the_variable_a_value() {
    for (name, init, parts, message) in [
        (
            "one",
            PAIR,
            "f'[1] = 1",
            "write f' = [f EXCEPT ![1] = ...] to keep the others",
        ),
        ("both", PAIR, "f'[1] = 1 /\\ f'[2] = 2", "not assigned"),
        ("all", PAIR, "\\A i \\in 1..2 : f'[i] = 1", "not assigned"),
        (
            "contradiction",
            PAIR,
            "f'[1] = 1 /\\ f'[1] = 2",
            "not assigned",
        ),
        ("same", PAIR, "f'[1] = f[1]", "not assigned"),
        ("member", PAIR, "f'[1] \\in {1, 2}", "not assigned"),
        ("field", RECORD, "f'.a = 1", "not assigned"),
        (
            "inner",
            NESTED,
            "f'[1] = <<5, 6>> /\\ f'[1][1] \\in {7} /\\ f'[2] = 1",
            "not assigned",
        ),
        (
            "enabled",
            PAIR,
            "f' = f /\\ ENABLED (b' = 1 /\\ f'[1] = 1)",
            "not assigned",
        ),
    ] {
        assert_run(name, init, &format!("b' = b /\\ {parts}"), Error(message));
    }
    let neither = Error("not assigned in action Next: b, f (f'[1] = ...");
    assert_run("neither", PAIR, "f'[1] = 1", neither);
}

/// With a value for the whole variable in another conjunct, a part is a condition on it,
/// wherever it is written.
#[test]
fn a_part_is_a_condition_on_the_value_of_the_variable() {
    for (name, init, part, whole, states) in [
        ("holds", PAIR, "f'[1] = 1", "f' = <<1, 2>>", 2),
        ("fails", PAIR, "f'[1] = 2", "f' = <<1, 2>>", 1),
        (
            "chooses",
            PAIR,
            "f'[1] = 2",
            "f' \\in {<<1, 2>>, <<2, 3>>, <<2, 4>>}",
            3,
        ),
        ("in_a_set", PAIR, "f'[1] \\in {1, 2}", "f' = <<1, 2>>", 2),
        ("unchanged", PAIR, "f'[1] = 0", "UNCHANGED f", 1),
        ("changed", PAIR, "f'[1] = 1", "UNCHANGED f", 1),
        (
            "field_kept",
            RECORD,
            "f'.a = 1",
            "f' = [f EXCEPT !.a = 1]",
            2,
        ),
        (
            "inner_holds",
            NESTED,
            "f'[1] = <<5, 6>> /\\ f'[1][1] \\in {5}",
            "f' = <<<<5, 6>>, 1>>",
            2,
        ),
    ] {
        let after = format!("b' = b /\\ {whole} /\\ {part}");
        assert_run(&format!("{name}_after"), init, &after, States(states));
        let before = format!("b' = b /\\ {part} /\\ {whole}");
        assert_run(&format!("{name}_before"), init, &before, States(states));
    }
}

/// `x' \subseteq S` gives `x` each subset of `S`, as `x' \in SUBSET S` does (#847).
#[test]
fn a_subset_relation_gives_each_subset() {
    for (name, next, expected) in [
        ("subsets", "f' \\subseteq {1, 2}", States(4)),
        ("definition", "NewF \\subseteq {1}", States(2)),
        (
            "witness",
            "\\E s \\in {{1}, {2, 3}} : f' \\subseteq s",
            States(5),
        ),
        ("condition", "f' = {3} /\\ f' \\subseteq {1, 2}", States(1)),
        (
            "read_by_another",
            "(f' = {3} \\/ f' \\subseteq {1, 2}) /\\ (\\E e \\in {f} : e = e /\\ f' = NewF)",
            States(5),
        ),
        (
            "read_by_itself",
            "(f' = {3} \\/ (f' \\subseteq {1, 2} /\\ f' = {n \\in f' : n > 0}))",
            States(5),
        ),
        (
            "large_condition",
            "f' = {1} /\\ f' \\subseteq 1..20",
            States(2),
        ),
        (
            "large_condition_first",
            "\\E e \\in {{1}} : f' \\in {e} /\\ (b = 0 /\\ f' \\subseteq 1..20)",
            States(2),
        ),
        (
            "enabled_subset",
            "f' = f /\\ ENABLED (b' = b /\\ f' \\subseteq {1})",
            States(1),
        ),
        ("infinite", "f' \\subseteq Nat", Error("Nat")),
        (
            "reversed",
            "{1} \\subseteq f'",
            Error("undefined variable `f'`"),
        ),
    ] {
        assert_run(name, EMPTY, &format!("b' = b /\\ {next}"), expected);
    }
    let copied = "(f' = {3} \\/ f' \\subseteq {1, 2}) /\\ b' = f'";
    assert_run("copied", EMPTY, copied, States(6));
    let of_another = "b' \\in {{1, 2}} /\\ (f' = {b} \\/ f' \\subseteq b')";
    assert_run("of_another", EMPTY, of_another, States(7));
    let stays = "UNCHANGED <<b, f>>";
    assert_run("initial", "f \\subseteq {1, 2}", stays, States(4));
    assert_run(
        "initial_condition",
        "f = {} /\\ f \\subseteq 1..20",
        stays,
        States(1),
    );
}
