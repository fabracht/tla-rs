use std::process::Command;

const HOLDS: i32 = 0;
const INVARIANT_VIOLATED: i32 = 12;
const PROPERTY_VIOLATED: i32 = 13;
const NOT_EVALUATED: i32 = 75;
const DOES_NOT_PARSE: i32 = 150;

/// The exit code and output of `tla` with `engine` for the module `M` of the text `module`.
fn run(name: &str, engine: &str, module: &str, cfg: &str) -> (Option<i32>, String) {
    let dir = std::env::temp_dir().join(format!("tla_legal_syntax_{name}_{engine}"));
    std::fs::create_dir_all(&dir).unwrap();
    let text = format!("---- MODULE M ----\n{module}\n====\n");
    std::fs::write(dir.join("M.tla"), text).unwrap();
    std::fs::write(dir.join("M.cfg"), format!("{cfg}\nCHECK_DEADLOCK FALSE\n")).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg("M.tla")
        .env("TLA_ENGINE", engine)
        .current_dir(&dir)
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    (output.status.code(), text)
}

fn assert_exit(name: &str, module: &str, cfg: &str, expected: i32) {
    for engine in ["walker", "inference"] {
        let (code, output) = run(name, engine, module, cfg);
        assert_eq!(code, Some(expected), "{name} {engine}\n{output}");
    }
}

/// `definitions` beside a counter `x` that goes from 0 to 2.
fn counting(definitions: &str) -> String {
    format!(
        "EXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n{definitions}"
    )
}

/// An operator that a `LET` defines can have operators among its parameters (#423).
#[test]
fn a_let_operator_takes_operators() {
    for (name, invariant, expected) in [
        (
            "defined",
            r"LET Ap(g(_), a) == g(a)  Pos(v) == v >= 0 IN Ap(Pos, x)",
            HOLDS,
        ),
        (
            "violated",
            r"LET Ap(g(_), a) == g(a)  Low(v) == v < 2 IN Ap(Low, x)",
            INVARIANT_VIOLATED,
        ),
        (
            "two_arguments",
            r"LET Ap(g(_, _), a) == g(a, 1) IN Ap(LAMBDA u, w : u + w >= 1, x) /\ Ap(>=, 5)",
            HOLDS,
        ),
        (
            "nested",
            r"LET Ap(g(_), a) == LET In(h(_), b) == h(b) /\ g(a) IN In(g, a)
              IN Ap(LAMBDA v : v >= 0, x)",
            HOLDS,
        ),
        (
            "recursive",
            r"LET RECURSIVE Sum(_, _)
                  Sum(g(_), n) == IF n = 0 THEN 0 ELSE g(n) + Sum(g, n - 1)
              IN Sum(LAMBDA k : k * 2, x) = x * (x + 1)",
            HOLDS,
        ),
    ] {
        let module = counting(&format!("Inv == {invariant}"));
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv";
        assert_exit(name, &module, cfg, expected);
    }
}

#[test]
fn an_action_is_applied_through_an_operator_of_a_let() {
    let module = counting(
        "Step(v) == v' = v + 1\nSteps == LET Ap(g(_), a) == g(a) IN x < 2 /\\ Ap(Step, x)\nInv == x < 2",
    );
    let cfg = "INIT Init\nNEXT Steps\nINVARIANT Inv";
    assert_exit("action", &module, cfg, INVARIANT_VIOLATED);
}

/// `_` stands for an argument of a parameter and is no parameter itself, as in SANY.
#[test]
fn an_underscore_is_no_parameter() {
    for (name, definitions) in [
        ("in_let", "Inv == LET Ap(_, a) == a > 0 IN Ap(1, 2)"),
        ("in_module", "P(_, a) == a > 0\nInv == P(1, 2)"),
    ] {
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv";
        assert_exit(name, &counting(definitions), cfg, DOES_NOT_PARSE);
    }
}

#[test]
fn a_let_operator_takes_infix_operators() {
    for (name, invariant, expected) in [
        (
            "infix_first",
            r"LET F(_ \oplus _, a) == a \oplus a IN F(+, x) = 2 * x",
            HOLDS,
        ),
        (
            "infix_last",
            r"LET F(a, _ \prec _) == a \prec 2 IN F(x, <)",
            INVARIANT_VIOLATED,
        ),
    ] {
        let module = counting(&format!("Inv == {invariant}"));
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv";
        assert_exit(name, &module, cfg, expected);
    }
}

/// The keyword of a built-in operator is a name only as a record field. As a parameter of a
/// `LAMBDA` it would be the built-in in the body.
#[test]
fn a_lambda_parameter_can_have_the_name_of_an_operator() {
    for (name, invariant, expected) in [
        (
            "in_call",
            "Ap(LAMBDA k, EmptyBag : EmptyBag # <<2>>, 1, <<x>>)",
            INVARIANT_VIOLATED,
        ),
        (
            "in_brackets",
            "[f |-> Ap(LAMBDA k, EmptyBag : EmptyBag # <<2>>, 1, <<x>>)].f",
            INVARIANT_VIOLATED,
        ),
        (
            "in_index",
            "[b \\in BOOLEAN |-> b][LAMBDA k, EmptyBag : TRUE]",
            NOT_EVALUATED,
        ),
    ] {
        let module = counting(&format!("Ap(f(_, _), a, b) == f(a, b)\nInv == {invariant}"));
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv";
        assert_exit(name, &module, cfg, expected);
    }
}

#[test]
fn the_constant_subscript_of_a_fairness_condition_is_selected() {
    let module = counting("Fair == WF_TRUE(Next)\nInv == Fair!1 = TRUE");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv";
    assert_exit("subscript", &module, cfg, HOLDS);
}

/// The infix parameter of an operator is the one its body uses, also where a part of the body
/// is selected and in the `WITH` of an instance.
#[test]
fn an_infix_parameter_is_used_in_every_part_of_the_operator() {
    let nested = "---- MODULE Small ----\nEXTENDS Integers\nCONSTANT K\nHolds == K = 5\n====\n";
    let instance = "INSTANCE Small WITH K <- k / 2";
    for (name, module) in [
        (
            "selected_in_let",
            counting("Inv == LET F(_ / _, a) == <<a / 2, 0>> IN F(-, 7)!1 = 5"),
        ),
        (
            "selected",
            counting("F(_ / _, a) == <<a / 2, 0>>\nInv == F(-, 7)!1 = 5"),
        ),
        (
            "operator_in_let",
            counting("F(_ / _, a) == LET G(b) == b / 2 IN G(a)\nInv == F(-, 7) = 5"),
        ),
        (
            "with_in_let",
            nested.to_owned()
                + &counting(&format!(
                    "Inv == LET J(_ / _, k) == {instance} IN J(-, 7)!Holds"
                )),
        ),
        (
            "with",
            nested.to_owned()
                + &counting(&format!("J(_ / _, k) == {instance}\nInv == J(-, 7)!Holds")),
        ),
    ] {
        assert_exit(name, &module, "INIT Init\nNEXT Next\nINVARIANT Inv", HOLDS);
    }
}

/// A record field can have the name of an operator of a standard module, whether the module
/// extends it or not (#358).
#[test]
fn a_record_field_is_named_like_an_operator() {
    for (name, extends) in [
        ("beside", "EXTENDS Integers, Sequences, Bags\n"),
        ("alone", ""),
    ] {
        let module = format!(
            "{extends}VARIABLE r\n\
             Init == r = [Head |-> 0, Len |-> 0, EmptyBag |-> 1]\n\
             Next == r.Head = 0 /\\ r' = [r EXCEPT !.Head = 5]\n\
             Shape == r \\in [Head : {{0, 5}}, Len : {{0}}, EmptyBag : {{1}}]\n\
             Inv == r.Head = 0 /\\ r.EmptyBag = 1"
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Shape";
        assert_exit(&format!("{name}_shape"), &module, cfg, HOLDS);
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv";
        assert_exit(name, &module, cfg, INVARIANT_VIOLATED);
    }
}

/// The brackets of a selector do not enclose the fields after it (#839).
#[test]
fn a_field_named_like_an_operator_follows_a_selector() {
    for (name, selector) in [("first", "<<"), ("second", ">>")] {
        let module = counting(&format!(
            "F == <<1, 2>>\nInv == [f |-> F!{selector}, Len |-> 3].Len = 3"
        ));
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv";
        assert_exit(&format!("selector_{name}"), &module, cfg, HOLDS);
    }
}

/// No step changes `TRUE` or `FALSE`, so fairness with one of them as subscript asks for
/// nothing, and is always met (#429).
#[test]
fn fairness_over_a_constant_subscript_asks_for_nothing() {
    for (name, fairness, required, expected) in [
        ("weak", "WF_TRUE(Next)", "<>(x = 2)", PROPERTY_VIOLATED),
        ("strong", "SF_FALSE(Next)", "<>(x = 2)", PROPERTY_VIOLATED),
        ("variable", "WF_x(Next)", "<>(x = 2)", HOLDS),
        ("required", "TRUE", "SF_FALSE(Next)", HOLDS),
    ] {
        let module = counting(&format!(
            "Spec == Init /\\ [][Next]_x /\\ {fairness}\nProp == {required}"
        ));
        assert_exit(name, &module, "SPECIFICATION Spec\nPROPERTY Prop", expected);
    }
}
