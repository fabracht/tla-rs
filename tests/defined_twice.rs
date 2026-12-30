//! A module defines each name once: SANY refuses a second definition, and one of a name that the
//! module declares (#395).

use std::process::Command;

const ACCEPTED: i32 = 0;
const REFUSED: i32 = 150;

/// Checks `body` as the module `Root` beside the module `Other`, and gives the exit code and the
/// output.
fn check(name: &str, body: &str) -> (Option<i32>, String) {
    let dir = std::env::temp_dir().join(format!("tla_defined_twice_{name}"));
    std::fs::create_dir_all(&dir).unwrap();
    let root = format!(
        "---- MODULE Root ----\nEXTENDS Integers\nVARIABLE x\n{body}\n\
         Init == x = 0\nNext == UNCHANGED x\n====\n"
    );
    std::fs::write(dir.join("Root.tla"), root).unwrap();
    let other = "---- MODULE Other ----\nCONSTANT c\nValue == 9\n====\n";
    std::fs::write(dir.join("Other.tla"), other).unwrap();
    let given = "---- MODULE Given ----\nCONSTANT c\nValue == c\n====\n";
    std::fs::write(dir.join("Given.tla"), given).unwrap();
    let plain = "---- MODULE Plain ----\nValue == 9\n====\n";
    std::fs::write(dir.join("Plain.tla"), plain).unwrap();
    std::fs::write(dir.join("Root.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg("Root.tla")
        .current_dir(&dir)
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let text = String::from_utf8_lossy(&[output.stdout, output.stderr].concat()).into_owned();
    (output.status.code(), text)
}

#[test]
fn a_second_definition_is_refused() {
    for (name, body) in [
        ("other_value", "Foo == 1\nFoo == 2"),
        ("same_value", "Foo == 1\nFoo == 1"),
        ("other_arity", "Foo == 1\nFoo(a) == 2"),
        ("local", "LOCAL Foo == 1\nFoo == 2"),
        ("function", "Foo[i \\in 1..2] == 1\nFoo == 2"),
        ("infix", "a ++ b == 1\na ++ b == 2"),
        ("recursive", "RECURSIVE Foo(_)\nFoo(n) == 1\nFoo(n) == 2"),
        ("instance_first", "Foo == INSTANCE Plain\nFoo == 1"),
        ("instance_later", "Foo == 1\nFoo == INSTANCE Plain"),
        (
            "instance_of_another",
            "Foo == INSTANCE Other WITH c <- 1\nFoo == INSTANCE Plain",
        ),
        (
            "instance_arity",
            "Foo == INSTANCE Plain\nFoo(k) == INSTANCE Other WITH c <- k",
        ),
        ("theorem_first", "THEOREM Foo == TRUE\nFoo == 1"),
        ("theorem_later", "Foo == 1\nTHEOREM Foo == TRUE"),
        (
            "assume_prove",
            "THEOREM Foo == ASSUME NEW a PROVE a = a\nFoo == 1",
        ),
        ("lemma", "Foo == 1\nLEMMA Foo == TRUE"),
        ("assumption", "ASSUME Foo == TRUE\nFoo == 1"),
        (
            "after_unparsed",
            "Unused == TRUE -+-> TRUE\nFoo == 1\nFoo == 2",
        ),
        ("variable", "x == 1"),
        ("constant_later", "Foo == 1\nCONSTANT Foo"),
        ("variable_later", "Foo == 1\nVARIABLE Foo"),
        (
            "in_nested",
            "---- MODULE Inner ----\nFoo == 1\nFoo == 2\n====",
        ),
    ] {
        let (code, text) = check(name, body);
        assert_eq!(code, Some(REFUSED), "{name}: {text}");
        assert!(text.contains("multiple definitions of `"), "{name}: {text}");
    }
}

#[test]
fn a_second_declaration_of_a_recursive_operator_or_a_nested_module_is_refused() {
    let nested = "---- MODULE Inner ----\nFoo == 1\n====";
    for (name, body, message) in [
        (
            "recursive_twice",
            "RECURSIVE Foo(_)\nRECURSIVE Foo(_)\nFoo(n) == 1".to_string(),
            "multiple declarations of `Foo`",
        ),
        (
            "recursive_later",
            "Foo(n) == 1\nRECURSIVE Foo(_)".to_string(),
            "multiple definitions of `Foo`",
        ),
        (
            "nested_twice",
            format!("{nested}\n{nested}"),
            "multiple definitions of the module `Inner`",
        ),
    ] {
        let (code, text) = check(name, &body);
        assert_eq!(code, Some(REFUSED), "{name}: {text}");
        assert!(text.contains(message), "{name}: {text}");
    }
}

#[test]
fn a_nested_module_defined_twice_is_reported_at_its_header() {
    let body = "---- MODULE Inner ----\n====\n---- MODULE Inner ----\n====\nFoo == 1";
    let (code, text) = check("nested_header", body);
    assert_eq!(code, Some(REFUSED), "{text}");
    assert!(text.contains("Root.tla:6:6"), "{text}");
}

/// What SANY accepts: the definition of a `RECURSIVE` operator, an `INSTANCE` of the same module
/// again, of which the first counts, what a proof or the `LET` of a theorem defines, two
/// theorems of one name, and a name of its own in each nested module.
#[test]
fn a_name_that_sany_accepts_again_is_accepted() {
    for (name, body) in [
        ("recursive_defined", "RECURSIVE Foo(_)\nFoo(n) == 1"),
        (
            "same_instance",
            "Foo == INSTANCE Plain\nFoo == INSTANCE Plain\nASSUME Foo!Value = 9",
        ),
        (
            "instance_with",
            "Foo == INSTANCE Given WITH c <- 1\nFoo == INSTANCE Given WITH c <- 2\n\
             ASSUME Foo!Value = 1",
        ),
        (
            "instance_with_parameters",
            "Foo(k) == INSTANCE Given WITH c <- k\nFoo(j) == INSTANCE Given WITH c <- j + 1\n\
             ASSUME Foo(3)!Value = 3",
        ),
        (
            "theorem_recursive",
            "THEOREM LET RECURSIVE Foo(_) Foo(n) == 1 IN Foo(1) = 1\n\
             THEOREM LET RECURSIVE Foo(_) Foo(n) == 1 IN Foo(1) = 1\nRECURSIVE Foo(_)\nFoo(n) == n",
        ),
        (
            "proof_recursive",
            "THEOREM TRUE\n<1>1. LET RECURSIVE Foo(_) Foo(n) == 1 IN Foo(1) = 1 OBVIOUS\n\
             <1> DEFINE k == LET RECURSIVE Foo(_) Foo(n) == 1 IN Foo(1)\n<1> QED OBVIOUS\n\
             Foo(n) == n",
        ),
        (
            "proof_definitions",
            "THEOREM TRUE\n<1> P == 1\n    Foo(a) == a\n<1> QED OBVIOUS\nFoo(b) == 3\n\
             ASSUME Foo(1) = 3",
        ),
        ("two_theorems", "THEOREM Foo == TRUE\nTHEOREM Foo == TRUE"),
        ("instance_after", "Value == 9\nINSTANCE Plain"),
        (
            "nested_first",
            "---- MODULE Inner ----\nFoo == 1\n====\nFoo == 2\nASSUME Foo = 2",
        ),
        ("own_name", "Root == 1"),
        (
            "instance_after_open_let",
            "LOCAL Bar ==\n  LET Foo == INSTANCE Given WITH c <- 1\n      J == 1 IN TRUE -+-> TRUE\n\
             Foo == INSTANCE Given WITH c <- 7\nASSUME Foo!Value = 7",
        ),
    ] {
        let (code, text) = check(name, body);
        assert_eq!(code, Some(ACCEPTED), "{name}: {text}");
    }
}
