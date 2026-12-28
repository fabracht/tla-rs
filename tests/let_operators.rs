//! The operators, values and instances that a `LET` defines, primed, recursive and in a
//! property, on both state engines.

use std::process::Command;

const HOLDS: i32 = 0;
const INVARIANT_VIOLATED: i32 = 12;
const PROPERTY_VIOLATED: i32 = 13;

const INNER: &str = "---- MODULE Inner ----
EXTENDS Integers
VARIABLE w
Low == w < 2
Value == w
====
";

const OUTER: &str = "---- MODULE Outer ----
EXTENDS Integers
VARIABLE v
Grows == LET z == v M == INSTANCE Inner WITH w <- z IN M!Value' = z + 1
Shown == LET N(j) == INSTANCE Inner WITH w <- v + j IN N(0)!Value
====
";

/// `definitions` beside a counter `x` that goes from 0 to 3 by `Step`.
const HEADER: &str = "EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Step == x < 3 /\\ x' = x + 1";

/// Checks `definitions` after [`HEADER`] and expects the exit code and, in a run without
/// errors, the number of distinct states.
fn assert_run(name: &str, definitions: &str, cfg: &str, exit_code: i32, states: usize) {
    for engine in ["walker", "inference"] {
        let dir = std::env::temp_dir().join(format!("tla_let_operators_{name}_{engine}"));
        std::fs::create_dir_all(&dir).unwrap();
        let module = format!("---- MODULE Spec ----\n{HEADER}\n{definitions}\n====\n");
        std::fs::write(dir.join("Spec.tla"), module).unwrap();
        std::fs::write(dir.join("Inner.tla"), INNER).unwrap();
        std::fs::write(dir.join("Outer.tla"), OUTER).unwrap();
        let cfg = format!("CHECK_DEADLOCK FALSE\nINIT Init\n{cfg}\n");
        std::fs::write(dir.join("Spec.cfg"), cfg).unwrap();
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
        if exit_code == HOLDS {
            let found = format!(" {states} distinct states found");
            assert!(text.contains(&found), "{name} {engine}: {text}");
        }
    }
}

fn assert_invariant(name: &str, invariant: &str, exit_code: i32) {
    let definitions = format!("Inv == {invariant}");
    assert_run(name, &definitions, "NEXT Step\nINVARIANT Inv", exit_code, 4);
}

fn assert_property(name: &str, property: &str, exit_code: i32) {
    let definitions = format!("Prop == {property}");
    assert_run(name, &definitions, "NEXT Step\nPROPERTY Prop", exit_code, 4);
}

fn assert_next(name: &str, next: &str, states: usize) {
    let definitions = format!("Next == {next}");
    assert_run(name, &definitions, "NEXT Next", HOLDS, states);
}

/// A recursive definition without parameters is evaluated where it is used, when the ones
/// after it are known (#705).
#[test]
fn a_recursive_definition_needs_no_parameters() {
    let mutual = "LET RECURSIVE A, B
         A == IF x = 0 THEN B ELSE {1}
         B == IF x = 0 THEN {2} ELSE A";
    assert_invariant("mutual", &format!("{mutual} IN x > 0 \\/ 2 \\in A"), HOLDS);
    assert_invariant(
        "other",
        &format!("{mutual} IN 2 \\in A"),
        INVARIANT_VIOLATED,
    );
    let endless = "LET RECURSIVE D D == IF x = 0 THEN {1, 2} ELSE D";
    let not_needed = format!("{endless} IN x > 0 \\/ 1 \\in D");
    assert_invariant("not_needed", &not_needed, HOLDS);
    assert_invariant(
        "read_by_an_instance",
        "LET RECURSIVE A, B
              A == IF x > 1 THEN B ELSE 1
              B == IF x > 5 THEN A ELSE 1
              M == INSTANCE Inner WITH w <- B
         IN M!Value = A",
        HOLDS,
    );
    assert_property(
        "primed",
        "LET RECURSIVE A, B
              A == IF x = 0 THEN B ELSE x
              B == IF x = 0 THEN 0 ELSE A
         IN [][A' = A + 1]_x",
        HOLDS,
    );
}

/// `F(c)'` is `F(c)` when `F` reads no variable, before any has a next value (#719).
#[test]
fn a_primed_call_that_reads_no_variable_has_its_value() {
    let next = "LET g(a) == a + 1 h(b) == g(b) IN x < 2 /\\ x' = x + h(0)'";
    assert_next("constant_call", next, 3);
}

/// A property may prime a call of an operator whose `LET` is around the temporal formula
/// (#737).
#[test]
fn a_property_primes_a_call_of_a_let_operator() {
    for (name, property, exit_code) in [
        (
            "equal",
            "LET F(a) == a + 1 IN [][(F(x))' = x' + 1]_x",
            HOLDS,
        ),
        (
            "different",
            "LET F(a) == a + 1 IN [][(F(x))' = x']_x",
            PROPERTY_VIOLATED,
        ),
        (
            "through_another",
            "LET F(a) == a + x G(b) == F(b) IN [][(G(0))' = x + 1]_x",
            HOLDS,
        ),
    ] {
        assert_property(name, property, exit_code);
    }
}

/// An instance reads the next value of a `LET` name where its operator is primed, and the
/// name may be primed beside it (#792).
#[test]
fn a_let_instance_reads_the_next_value_of_a_let_name() {
    let instance = "LET y == x IN LET M == INSTANCE Inner WITH w <- y IN";
    for (name, next, states) in [
        (
            "beside",
            format!("x < 2 /\\ {instance} M!Low /\\ y' = x + 1"),
            3,
        ),
        ("low", format!("Step /\\ {instance} M!Low'"), 2),
        (
            "value",
            format!("Step /\\ {instance} M!Value' = y' /\\ M!Value = y"),
            4,
        ),
    ] {
        assert_next(name, &next, states);
    }
}

/// Two operators that use one another keep their values where the `LET` around them is primed
/// (#576).
#[test]
fn a_primed_let_has_mutually_recursive_operators() {
    let next = "Step /\\ (LET RECURSIVE Ev(_), Od(_)
                 Ev(n) == IF n = 0 THEN TRUE ELSE Od(n - 1)
                 Od(n) == IF n = 0 THEN FALSE ELSE Ev(n - 1)
             IN Ev(x))' = (x' % 2 = 0)";
    assert_next("mutual_in_prime", next, 4);
}

/// A definition that uses a recursive `LET` function is an argument and is used in a `LAMBDA`
/// (#696).
#[test]
fn a_recursive_let_function_is_reached_through_two_arguments() {
    let definitions = "Two == LET h[d \\in 0..3] == IF d = 0 THEN 0 ELSE h[d - 1] + 1 IN h[2]
Both(L(_), c) == (LET g[d \\in 0..3] == c IN g[Two]) + L(c)
Inv == Both(LAMBDA d : Two, 3) = 5";
    assert_run(
        "two_arguments",
        definitions,
        "NEXT Step\nINVARIANT Inv",
        HOLDS,
        4,
    );
}

/// An instance also reads the next value of a `LET` name where an operator, a function or
/// another name that uses it is primed, and that of a parameter around the `LET`.
#[test]
fn an_instance_reads_the_next_value_through_what_is_primed() {
    let instance = "LET y == x M == INSTANCE Inner WITH w <- y";
    for (name, next, states) in [
        (
            "operator",
            format!("{instance} F(n) == M!Value + n IN F(1)' = x + 2"),
            4,
        ),
        (
            "operator_differs",
            format!("{instance} F(n) == M!Value + n IN F(1)' = x + 1"),
            1,
        ),
        (
            "function",
            format!("{instance} f[n \\in 0..1] == M!Value + n IN f[1]' = x + 2"),
            4,
        ),
        (
            "value",
            format!("{instance} z == M!Value F(n) == z + n IN F(1)' = x + 2"),
            4,
        ),
        (
            "instance",
            format!("{instance} K == INSTANCE Inner WITH w <- M!Value IN K!Value' = x + 1"),
            4,
        ),
        (
            "nested",
            "LET y == x + 1 IN LET M == INSTANCE Outer WITH v <- y IN M!Grows".to_owned(),
            4,
        ),
    ] {
        assert_next(
            &format!("through_{name}"),
            &format!("Step /\\ {next}"),
            states,
        );
    }
    let definitions = "Grows(k) == LET M == INSTANCE Inner WITH w <- k IN M!Value' = k + 1
Next == Step /\\ Grows(x + 1)";
    assert_run("through_parameter", definitions, "NEXT Next", HOLDS, 4);
}

/// An operator is primed whose `LET` declares an instance that reads the parameter: through an
/// operator or a function of the `LET`, or in a module that primes something elsewhere.
#[test]
fn a_primed_operator_declares_an_instance_that_reads_its_parameter() {
    for (name, body) in [
        (
            "operator",
            "F(n) == a + n M == INSTANCE Inner WITH w <- F(0) IN M!Value",
        ),
        (
            "function",
            "f[n \\in 0..1] == a + n M == INSTANCE Inner WITH w <- f[0] IN M!Value",
        ),
        ("module", "M == INSTANCE Outer WITH v <- a IN M!Shown"),
    ] {
        for (kind, primed) in [("once", "A(x)' = x + 1"), ("twice", "A(A(x))' = x + 1")] {
            let definitions = format!("A(a) == LET {body}\nNext == Step /\\ {primed}");
            let name = format!("declares_{name}_{kind}");
            assert_run(&name, &definitions, "NEXT Next", HOLDS, 4);
        }
    }
}

/// A `LET` value beside a primed instance, or declared `RECURSIVE`, is evaluated once for a
/// state however often it is used.
#[test]
fn a_let_value_is_evaluated_once() {
    let instance = "M == INSTANCE Inner WITH w <- x IN M!Value' = x'";
    let chain = |first: &str| {
        let doubled: Vec<String> = (1..40)
            .map(|index| format!("a{index} == a{} + a{}", index - 1, index - 1))
            .collect();
        format!("LET {first} {}", doubled.join(" "))
    };
    let names: Vec<String> = (0..40).map(|index| format!("a{index}")).collect();
    for (name, next) in [
        (
            "random",
            format!("LET pick == RandomElement(1..1000000) {instance} /\\ pick = pick"),
        ),
        (
            "recursive",
            "LET RECURSIVE pick pick == RandomElement(1..1000000) IN pick = pick".to_owned(),
        ),
        (
            "chain",
            format!("{} {instance} /\\ a39 >= 0", chain("a0 == 0 * x")),
        ),
        (
            "recursive_chain",
            format!(
                "{} IN a39 >= 0",
                chain(&format!("RECURSIVE {} a0 == 0 * x", names.join(", ")))
            ),
        ),
    ] {
        assert_next(&format!("once_{name}"), &format!("Step /\\ {next}"), 4);
    }
}

/// The definitions of a `LET` are evaluated after those they use, wherever they are written,
/// also when the whole `LET` is primed.
#[test]
fn a_let_value_uses_a_later_recursive_definition() {
    assert_invariant(
        "between",
        "LET RECURSIVE A, B
             A == IF x > 0 THEN B ELSE 1
             h == 1 + A
             B == 2
         IN h = IF x > 0 THEN 3 ELSE 2",
        HOLDS,
    );
    assert_invariant(
        "between_operators",
        "LET RECURSIVE A(_), B(_)
             A(n) == IF n > 0 THEN B(n - 1) ELSE 1
             h == 1 + A(3)
             B(n) == IF n > 0 THEN A(n - 1) ELSE 5
         IN h = 6",
        HOLDS,
    );
    assert_invariant(
        "inner_name",
        "LET y == LET a == 1 IN a
             RECURSIVE F(_)
             a == F(y)
             M == INSTANCE Inner WITH w <- 1 + a
             F(n) == IF n <= 0 THEN y ELSE 1
         IN M!Value = 2",
        HOLDS,
    );
    for (name, primed) in [
        ("value", "LET RECURSIVE A, B A == B B == x IN A"),
        (
            "operator",
            "LET RECURSIVE F(_), B F(n) == IF n = 0 THEN B ELSE F(n - 1) B == x IN F(2)",
        ),
        (
            "cycle",
            "LET RECURSIVE A, B A == IF x > 0 THEN B ELSE 0 B == IF x <= 0 THEN A ELSE x IN A",
        ),
    ] {
        let next = format!("Step /\\ ({primed})' = x + 1");
        assert_next(&format!("primed_{name}"), &next, 4);
    }
}

/// Priming an operator of an instance whose body stands for a variable, through a `LET` name,
/// assigns the variable.
#[test]
fn a_primed_instance_operator_assigns_through_a_let_name() {
    let next = "LET y == x M == INSTANCE Inner WITH w <- y IN x < 3 /\\ M!Value' = y + 1";
    assert_next("assigned", next, 4);
}
