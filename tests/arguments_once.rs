//! An argument of an operator is evaluated once for each call, in actions too, and a `LET` in
//! an action at each use, as in TLC; what assigns a variable though TLC does not take it so.

use std::process::Command;

const HOLDS: i32 = 0;
const INVARIANT_VIOLATED: i32 = 12;

/// Runs `body` with `cfg` on `engine` and gives the exit code and the output.
fn run(name: &str, engine: &str, body: &str, cfg: &str) -> (Option<i32>, String) {
    let dir = std::env::temp_dir().join(format!("tla_arguments_once_{name}_{engine}"));
    std::fs::create_dir_all(&dir).unwrap();
    let reads = "---- MODULE Reads ----\nEXTENDS Naturals\nGo(e) == e >= 0\n\
                 VARIABLES p, q\nBoth(e) == p' = e /\\ q' = e\n====\n";
    std::fs::write(dir.join("Reads.tla"), reads).unwrap();
    let root = format!("---- MODULE Root ----\nEXTENDS Naturals, TLC\n{body}\n====\n");
    std::fs::write(dir.join("Root.tla"), root).unwrap();
    let cfg = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{cfg}\n");
    std::fs::write(dir.join("Root.cfg"), cfg).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg("Root.tla")
        .env("TLA_ENGINE", engine)
        .current_dir(&dir)
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let text = String::from_utf8_lossy(&[output.stdout, output.stderr].concat()).into_owned();
    (output.status.code(), text)
}

const ENGINES: [&str; 2] = ["walker", "inference"];

/// Six steps of `next`, which gives `x` and `y` random values, with the invariant `x = y`.
fn assert_equal_choices(name: &str, engines: &[&str], init: &str, next: &str, expected: i32) {
    let body = format!(
        "VARIABLES x, y, n\nR == 1..1000\nI == INSTANCE Reads WITH p <- x, q <- y\n\
         {init}\n{next}\nSame == x = y\nBound == n < 6"
    );
    for engine in engines {
        let (code, text) = run(name, engine, &body, "INVARIANT Same\nCONSTRAINT Bound");
        assert_eq!(code, Some(expected), "{name} {engine}: {text}");
    }
}

const ZERO: &str = "Init == x = 0 /\\ y = 0 /\\ n = 0";

/// Each use of a parameter has the value of one random choice.
#[test]
fn a_random_argument_is_chosen_once() {
    for (name, next) in [
        (
            "conjuncts",
            "Go(r) == x' = r /\\ y' = r\nNext == n' = n + 1 /\\ Go(RandomElement(R))",
        ),
        (
            "disjuncts",
            "Go(r) == (r > 500 /\\ x' = r /\\ y' = r) \\/ (r <= 500 /\\ x' = r /\\ y' = r)\n\
             Next == n' = n + 1 /\\ Go(RandomElement(R))",
        ),
        (
            "witness",
            "Go(r) == \\E k \\in {r} : x' = k /\\ y' = r\n\
             Next == n' = n + 1 /\\ Go(RandomElement(R))",
        ),
        (
            "function",
            "Go(r) == x' = [i \\in 0..3 |-> r][n % 4] /\\ y' = r\n\
             Next == n' = n + 1 /\\ Go(RandomElement(R))",
        ),
        (
            "function_after_use",
            "Go(r) == r > 0 /\\ x' = [i \\in 0..3 |-> r][n % 4] /\\ y' = r\n\
             Next == n' = n + 1 /\\ Go(RandomElement(R))",
        ),
        (
            "with_a_primed_variable",
            "Go(r) == r = r /\\ x' = r /\\ y' = r\n\
             Next == n' = n + 1 /\\ Go(n' + RandomElement(R))",
        ),
        (
            "handed_on",
            "In(q) == y' = q /\\ q = q\nGo(r) == x' = r /\\ In(r)\n\
             Next == n' = n + 1 /\\ Go(RandomElement(R))",
        ),
        (
            "let_operator",
            "Next == LET Go(r) == x' = r /\\ y' = r IN n' = n + 1 /\\ Go(RandomElement(R))",
        ),
        (
            "through_a_definition",
            "D(k) == k + RandomElement(R)\nGo(r) == x' = r /\\ y' = r\n\
             Next == n' = n + 1 /\\ Go(D(n))",
        ),
        (
            "through_a_state_definition",
            "D == n + RandomElement(R)\nGo(r) == x' = r /\\ y' = r\n\
             Next == n' = n + 1 /\\ Go(D)",
        ),
        (
            "within_a_tuple",
            "Go(r) == x' = r[1] /\\ y' = r[1]\nNext == n' = n + 1 /\\ Go(<<RandomElement(R), 1>>)",
        ),
        (
            "infix",
            "r ++ q == x' = r /\\ y' = r /\\ q = q\nNext == n' = n + 1 /\\ (RandomElement(R) ++ 1)",
        ),
        (
            "instance",
            "Next == n' = n + 1 /\\ I!Both(RandomElement(R))",
        ),
    ] {
        assert_equal_choices(name, &ENGINES, ZERO, next, HOLDS);
    }
    let recursive = "RECURSIVE Go(_, _)\n\
                     Go(r, k) == IF k = 0 THEN x' = r /\\ y' = r ELSE Go(r, k - 1)\n\
                     Next == n' = n + 1 /\\ Go(RandomElement(R), 2)";
    assert_equal_choices("recursive", &["walker"], ZERO, recursive, HOLDS);
}

#[test]
fn a_random_argument_is_the_set_that_its_element_is_in() {
    let body = "VARIABLE x\nInit == x = 0\nGo(S) == \\E v \\in S : v \\in S /\\ x' = v\n\
                Next == x = 0 /\\ Go({RandomElement(1..1000000)})";
    for engine in ENGINES {
        let (code, text) = run("element", engine, body, "");
        assert_eq!(code, Some(HOLDS), "{engine}: {text}");
        assert!(text.contains("2 distinct states"), "{engine}: {text}");
    }
}

/// The value counts for the branches after it, but one evaluated in a branch that has assigned
/// a variable does not count for the next branch.
#[test]
fn an_argument_is_evaluated_again_in_a_branch_that_assigned_a_variable() {
    let fresh = "Fresh == IF TLCSet(1, TLCGet(1) + 1) THEN TLCGet(1) ELSE 0";
    for (name, send, highest) in [
        ("element", "x' \\in 1..3 /\\ y' = v", 3),
        ("witness", "\\E k \\in 1..3 : x' = k /\\ y' = v", 3),
        (
            "disjuncts",
            "(x' = 1 /\\ y' = v) \\/ (x' = 2 /\\ y' = v)",
            2,
        ),
        ("value_first", "\\E k \\in 1..3 : y' = v /\\ x' = k", 1),
        (
            "used_before",
            "v > 0 /\\ \\E k \\in 1..3 : x' = k /\\ y' = v",
            1,
        ),
    ] {
        let body = format!(
            "VARIABLES x, y\nInit == x = 0 /\\ y = 0 /\\ TLCSet(1, 0)\n{fresh}\n\
             Send(v) == {send}\nNext == x = 0 /\\ Send(Fresh)\n\
             Below == y < {highest}\nWithin == y <= {highest}"
        );
        for engine in ENGINES {
            let name = format!("branch_{name}");
            let (code, text) = run(&name, engine, &body, "INVARIANT Within");
            assert_eq!(code, Some(HOLDS), "{name} {engine}: {text}");
            let (code, text) = run(&name, engine, &body, "INVARIANT Below");
            assert_eq!(code, Some(INVARIANT_VIOLATED), "{name} {engine}: {text}");
        }
    }
}

#[test]
fn a_random_argument_in_init_is_chosen_once() {
    let init = "Start(r) == x = r /\\ y = r /\\ n = 0\nInit == Start(RandomElement(R))";
    let next = "Next == UNCHANGED <<x, y, n>>";
    assert_equal_choices("init", &ENGINES, init, next, HOLDS);
}

/// Two calls make two choices, and so do two uses of a `LET` in an action.
#[test]
fn two_calls_and_two_uses_of_a_let_choose_twice() {
    for (name, next) in [
        (
            "two_calls",
            "X(r) == x' = r /\\ r = r\nY(r) == y' = r /\\ r = r\n\
             Next == n' = n + 1 /\\ X(RandomElement(R)) /\\ Y(RandomElement(R))",
        ),
        (
            "let",
            "Next == n' = n + 1 /\\ LET r == RandomElement(R) IN x' = r /\\ y' = r",
        ),
    ] {
        assert_equal_choices(name, &ENGINES, ZERO, next, INVARIANT_VIOLATED);
    }
}

/// A side effect of an argument happens once, also when the operator's body calls one of an
/// instance (#796).
#[test]
fn the_side_effect_of_an_argument_happens_once() {
    for (name, uses) in [
        ("instance_call", "J!Go(e) /\\ e = e"),
        ("two_instance_calls", "J!Go(e) /\\ J!Go(e)"),
        ("plain", "e >= 0 /\\ e = e"),
    ] {
        let body = format!(
            "VARIABLE a\nJ == INSTANCE Reads WITH p <- 0, q <- 0\nT(e) == {uses}\n\
             Bump == IF TLCSet(1, TLCGet(1) + 1) THEN a ELSE a\n\
             Init == a = 0 /\\ TLCSet(1, 0)\nNext == a < 5 /\\ a' = a + 1 /\\ T(Bump)\n\
             Once == TLCGet(1) = a"
        );
        for engine in ENGINES {
            let (code, text) = run(name, engine, &body, "INVARIANT Once");
            assert_eq!(code, Some(HOLDS), "{name} {engine}: {text}");
            assert!(
                text.contains("6 distinct states"),
                "{name} {engine}: {text}"
            );
        }
    }
}

/// An argument that is a step of the action takes each of its disjuncts, unless its value is
/// known from an earlier use.
#[test]
fn an_argument_that_is_a_step_takes_all_its_branches() {
    for (name, op, largest) in [
        ("conjunct", "Op(p) == p", 2),
        ("under_a_quantifier", "Op(p) == \\E d \\in {5} : p", 2),
        ("handed_on", "In(q) == q\nOp(p) == In(p)", 2),
        ("as_a_value", "Op(p) == p = TRUE", 1),
        ("after_a_use", "Op(p) == p = TRUE /\\ p", 1),
    ] {
        let body = format!(
            "VARIABLE x\n{op}\nD == TLCSet(1, 1) \\/ TLCSet(1, 2)\n\
             Init == x = 0 /\\ TLCSet(1, 0)\nNext == x = 0 /\\ Op(D) /\\ x' = TLCGet(1)\n\
             Small == x < 2"
        );
        let expected = if largest == 2 {
            INVARIANT_VIOLATED
        } else {
            HOLDS
        };
        for engine in ENGINES {
            let (code, text) = run(name, engine, &body, "INVARIANT Small");
            assert_eq!(code, Some(expected), "{name} {engine}: {text}");
        }
    }
}

/// Where an argument is a step of the action, its value is not kept, so it runs its side effect
/// again at the next use, as in TLC.
#[test]
fn an_argument_that_is_a_step_is_not_kept() {
    for (name, uses, largest) in [
        ("twice", "p /\\ p", 2),
        ("disjuncts", "(p \\/ p)", 2),
        ("conclusion", "(TRUE => p) /\\ p", 2),
        ("every", "(\\A j \\in 1..3 : p)", 3),
        ("before_a_value", "p /\\ p = TRUE /\\ p = TRUE", 2),
        ("values", "p = TRUE /\\ p = TRUE", 1),
    ] {
        let body = format!(
            "VARIABLE x\nOp(p) == {uses} /\\ x' = TLCGet(1)\nInit == x = 0 /\\ TLCSet(1, 0)\n\
             Next == x = 0 /\\ Op(TLCSet(1, TLCGet(1) + 1))\n\
             Within == x <= {largest}\nBelow == x < {largest}"
        );
        for engine in ENGINES {
            let name = format!("step_{name}");
            let (code, text) = run(&name, engine, &body, "INVARIANT Within");
            assert_eq!(code, Some(HOLDS), "{name} {engine}: {text}");
            let (code, text) = run(&name, engine, &body, "INVARIANT Below");
            assert_eq!(code, Some(INVARIANT_VIOLATED), "{name} {engine}: {text}");
        }
    }
}

/// The same in an operator without a prime. Once every variable has a value, the rest of the
/// action is a condition, and the argument is evaluated once there, as in TLC.
#[test]
fn an_argument_is_a_step_until_every_variable_has_a_value() {
    for (name, op, next, largest) in [
        ("no_prime", "p /\\ p", "Op(Tick) /\\ x' = TLCGet(1)", 2),
        (
            "no_prime_every",
            "\\A j \\in 1..3 : p",
            "Op(Tick) /\\ x' = TLCGet(1)",
            3,
        ),
        ("after", "x' = 1 /\\ p /\\ p", "Op(Tick)", 1),
        (
            "after_every",
            "x' = 1 /\\ \\A j \\in 1..3 : p",
            "Op(Tick)",
            1,
        ),
        ("after_recursive", "x' = 1 /\\ Again(p, 3)", "Op(Tick)", 1),
        (
            "handed_on",
            "Last(p, 2) /\\ p",
            "Op(Tick) /\\ x' = TLCGet(1)",
            2,
        ),
        (
            "enabled",
            "x' = 5 /\\ p /\\ p",
            "ENABLED Op(Tick) /\\ x' = 1",
            2,
        ),
        (
            "enabled_after_value",
            "x' = 5 /\\ p = TRUE /\\ p /\\ p",
            "ENABLED Op(Tick) /\\ x' = 1",
            3,
        ),
        (
            "unread",
            "Unread(Same(p)) /\\ p /\\ p",
            "Op(Tick) /\\ x' = TLCGet(1)",
            2,
        ),
        (
            "unread_let",
            "(LET a == Same(p) IN x = 5 => a = TRUE) /\\ p /\\ p",
            "Op(Tick) /\\ x' = TLCGet(1)",
            2,
        ),
    ] {
        let body = format!(
            "VARIABLE x\nTick == TLCSet(1, TLCGet(1) + 1)\nRECURSIVE Again(_, _)\n\
             Again(q, n) == IF n = 0 THEN TRUE ELSE q /\\ Again(q, n - 1)\nRECURSIVE Last(_, _)\n\
             Last(q, n) == IF n > 0 THEN Last(q, n - 1) ELSE q\n\
             Same(q) == q\nUnread(q) == x = 5 => q = TRUE\nOp(p) == {op}\n\
             Init == x = 0 /\\ TLCSet(1, 0)\nNext == x = 0 /\\ {next}\n\
             Runs == x = 0 \\/ TLCGet(1) = {largest}"
        );
        for engine in ENGINES {
            let (code, text) = run(&format!("until_{name}"), engine, &body, "INVARIANT Runs");
            assert_eq!(code, Some(HOLDS), "{name} {engine}: {text}");
        }
    }
}

/// A random argument that is a step inside a disjunction, a quantifier or a call is chosen again
/// at the next use, as in TLC, also when nothing in the action has a side effect.
#[test]
fn a_random_step_is_chosen_again_at_the_next_use() {
    for (name, step) in [
        ("disjunct", "(p \\/ FALSE)"),
        ("twice", "(p \\/ p)"),
        ("some", "\\E j \\in {1} : p"),
        ("every", "\\A j \\in {1} : p"),
        ("branch", "(IF x = 0 THEN p ELSE FALSE)"),
        ("call", "Same(p)"),
        (
            "recursive",
            "(IF x = 5 THEN Holds(Last(p, 1)) ELSE Last(p, 1))",
        ),
        ("unread", "((Unread(Same(p)) /\\ Same(p)) \\/ FALSE)"),
    ] {
        let body = format!(
            "VARIABLE x\nSame(q) == q\nHolds(q) == q = TRUE\nUnread(q) == x = 5 => q = TRUE\n\
             RECURSIVE Last(_, _)\nLast(q, n) == IF n > 0 THEN Last(q, n - 1) ELSE q\nOp(p) == {step} /\\ x' = IF p THEN 1 ELSE 2\nInit == x = 0\n\
             Next == x = 0 /\\ \\E i \\in 1..60 : Op(RandomElement(BOOLEAN))\nOne == x # 2"
        );
        let (code, text) = run(&format!("again_{name}"), "walker", &body, "INVARIANT One");
        assert_eq!(code, Some(INVARIANT_VIOLATED), "{name}: {text}");
    }
}

/// A random argument in the disjuncts of a condition does not multiply the work.
#[test]
fn an_argument_in_many_disjunctions_is_one_value() {
    let printing = "\\/ (x = 7 /\\ PrintT(x) /\\ x' = 8)";
    for (name, condition, is_after, other) in [
        ("after", "p", true, ""),
        ("before", "p", false, ""),
        ("call", "Same(p)", false, ""),
        ("case", "(CASE i > 0 -> p)", false, ""),
        ("effect_elsewhere", "p", false, printing),
    ] {
        let conditions = format!("\\A i \\in 1..40 : ({condition} \\/ i > 0)");
        let steps = match is_after {
            true => format!("x' = x + 1 /\\ {conditions}"),
            false => format!("{conditions} /\\ x' = x + 1"),
        };
        let body = format!(
            "VARIABLE x\nSame(q) == q\nGo(p) == {steps}\nInit == x = 0\n\
             Next == (x < 2 /\\ Go(RandomElement({{TRUE}}))) {other}"
        );
        for engine in ENGINES {
            let (code, text) = run(&format!("disjunctions_{name}"), engine, &body, "");
            assert_eq!(code, Some(HOLDS), "{name} {engine}: {text}");
            assert!(
                text.contains("3 distinct states"),
                "{name} {engine}: {text}"
            );
        }
    }
}

/// `x + 1 = x'` and `UNCHANGED Op(y)` say what `x'` and `y'` are, so they assign them. TLC
/// takes neither as an assignment and stops (#608, #556).
#[test]
fn an_equality_that_gives_a_next_value_assigns_it() {
    let same = "Op(a) == a\nTwice(a) == <<a, a>>\nInit == x = 0 /\\ y = 0\n";
    for (name, next, states) in [
        (
            "right_side",
            "Next == x < 3 /\\ x + 1 = x' /\\ UNCHANGED y",
            4,
        ),
        (
            "unchanged_operator",
            "Next == \\/ x < 2 /\\ x' = x + 1 /\\ UNCHANGED Op(y)\n\
             \x20       \\/ y < 2 /\\ y' = y + 1 /\\ x' = x",
            9,
        ),
        (
            "unchanged_tuple_operator",
            "Next == x < 3 /\\ x' = x + 1 /\\ UNCHANGED Twice(y)",
            4,
        ),
    ] {
        let body = format!("VARIABLES x, y\n{same}{next}");
        for engine in ENGINES {
            let (code, text) = run(name, engine, &body, "");
            assert_eq!(code, Some(HOLDS), "{name} {engine}: {text}");
            let found = format!("{states} distinct states");
            assert!(text.contains(&found), "{name} {engine}: {text}");
        }
    }
}

/// Only the points of a function that are used are evaluated, and an interval is not listed.
#[test]
fn an_argument_is_not_evaluated_whole_where_a_part_is_used() {
    let bound = "RandomElement({1})";
    for (name, go, argument) in [
        (
            "function",
            "Go(f) == x = f[1]",
            format!("[k \\in 1..3 |-> <<1, 2>>[k] * {bound}]"),
        ),
        (
            "interval",
            "Go(S) == 7 \\in S /\\ x = 1",
            format!("1..(1000000000 + {bound})"),
        ),
        (
            "chosen",
            "Go(S) == 7 \\in S /\\ x = 1",
            format!("IF {bound} = 1 THEN 1..(1000000000 + {bound}) ELSE {{}}"),
        ),
        (
            "records",
            "Go(S) == [a |-> 7, b |-> 7] \\in S /\\ x = 1",
            format!("[a : 1..(1000000000 + {bound}), b : 1..6000]"),
        ),
    ] {
        let body = format!("VARIABLE x\n{go}\nInit == Go({argument})\nNext == UNCHANGED x");
        let (code, text) = run(&format!("part_{name}"), "walker", &body, "");
        assert_eq!(code, Some(HOLDS), "{name}: {text}");
        assert!(text.contains("1 distinct states"), "{name}: {text}");
    }
}
