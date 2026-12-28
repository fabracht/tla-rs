//! An identifier and an infix operator of the same letters, `o` and `\o`, are two names
//! (#475). The values and refusals are those of TLC 1.8.0.

use std::path::PathBuf;
use std::process::Command;

/// TLC refuses such a use when it reads the specification; `tla` where it evaluates it.
const NOT_EVALUATED: i32 = 75;
const REFUSED: i32 = 150;
const REFUSED_CFG: i32 = 151;

/// A specification whose invariant prints `<<"shown", shown>>`.
struct Spec {
    name: &'static str,
    extends: &'static str,
    behavior: &'static str,
    definitions: &'static str,
    shown: &'static str,
    others: &'static [(&'static str, &'static str)],
    constants: &'static str,
}

fn spec(name: &'static str, definitions: &'static str, shown: &'static str) -> Spec {
    Spec {
        name,
        extends: "TLC, Naturals",
        behavior: "VARIABLE x\nInit == x = 0\nNext == UNCHANGED x",
        definitions,
        shown,
        others: &[],
        constants: "",
    }
}

impl Spec {
    fn extending(self, extends: &'static str) -> Self {
        Self { extends, ..self }
    }

    fn behaving(self, behavior: &'static str) -> Self {
        Self { behavior, ..self }
    }

    fn among(self, others: &'static [(&'static str, &'static str)]) -> Self {
        Self { others, ..self }
    }

    fn configured(self, constants: &'static str) -> Self {
        Self { constants, ..self }
    }

    /// The exit code and the output of `tla` with `engine`.
    fn run(&self, engine: &str) -> (Option<i32>, String) {
        let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("infix_names_{}_{engine}", self.name));
        std::fs::create_dir_all(&dir).unwrap();
        let root = format!(
            "EXTENDS {}\n{}\n{}\nShown == PrintT(<<\"shown\", {}>>)",
            self.extends, self.behavior, self.definitions, self.shown
        );
        for (module, text) in self.others.iter().chain(&[("Root", root.as_str())]) {
            std::fs::write(
                dir.join(format!("{module}.tla")),
                format!("---- MODULE {module} ----\n{text}\n====\n"),
            )
            .unwrap();
        }
        let cfg = format!(
            "INIT Init\nNEXT Next\nINVARIANT Shown\n{}\n",
            self.constants
        );
        std::fs::write(dir.join("Root.cfg"), cfg).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_tla"))
            .arg("Root.tla")
            .env("TLA_ENGINE", engine)
            .current_dir(&dir)
            .output()
            .unwrap();
        std::fs::remove_dir_all(&dir).unwrap();
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        (output.status.code(), text)
    }

    /// What `tla` gives with an engine where it does not exit with `status` and show `text`.
    fn differences(&self, status: i32, text: &str) -> Vec<String> {
        ["walker", "inference"]
            .into_iter()
            .filter_map(|engine| {
                let (code, output) = self.run(engine);
                let agrees = code == Some(status) && output.contains(text);
                (!agrees).then(|| {
                    format!(
                        "{} {engine}: {code:?}, expected {status} {text}\n{output}",
                        self.name
                    )
                })
            })
            .collect()
    }
}

fn assert_shown(cases: &[(Spec, &str)]) {
    let wrong: Vec<String> = cases
        .iter()
        .flat_map(|(spec, values)| spec.differences(0, &format!("<<\"shown\", {values}>>\n")))
        .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

fn assert_refused(cases: &[(Spec, i32, &str)]) {
    let wrong: Vec<String> = cases
        .iter()
        .flat_map(|(spec, status, message)| spec.differences(*status, message))
        .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// An operator `preceq(a, b)` and `a \preceq b` in one module, in either order: each use
/// took the one defined last, without a message.
#[test]
fn a_module_defines_an_operator_and_an_infix_operator_of_one_name() {
    assert_shown(&[
        (
            spec(
                "operator_last",
                "a \\preceq b == a <= b\npreceq(a, b) == a > b",
                "1 \\preceq 2, preceq(1, 2)",
            ),
            "true, false",
        ),
        (
            spec(
                "infix_last",
                "preceq(a, b) == a > b\na \\preceq b == a <= b",
                "1 \\preceq 2, preceq(1, 2)",
            ),
            "true, false",
        ),
        (
            spec(
                "constant_operator",
                "a \\o b == a + b\no == 7",
                "2 \\o 3, o, o \\o o",
            ),
            "5, 7, 14",
        ),
        (
            spec(
                "passed",
                "a \\preceq b == a <= b\npreceq(a, b) == a > b\nA(f(_, _)) == f(1, 2)",
                "A(preceq), A(\\preceq)",
            ),
            "false, true",
        ),
        (
            spec(
                "recursive",
                "RECURSIVE _ \\preceq _\n\
                 a \\preceq b == IF a = 0 THEN b ELSE (a - 1) \\preceq (b + 1)\n\
                 RECURSIVE preceq(_)\n\
                 preceq(n) == IF n = 0 THEN 0 ELSE 2 + preceq(n - 1)",
                "2 \\preceq 3, preceq(3)",
            ),
            "5, 6",
        ),
        (
            spec(
                "function",
                "a \\preceq b == a + b\n\
                 preceq[n \\in 0..3] == IF n = 0 THEN 0 ELSE 2 \\preceq preceq[n - 1]",
                "2 \\preceq 3, preceq[3]",
            ),
            "5, 6",
        ),
    ]);
}

/// A parameter or a variable `o` beside `\o`: the parameter took the calls of the operator,
/// and the inference engine did not find the variable.
#[test]
fn a_parameter_and_a_variable_are_no_infix_operator() {
    assert_shown(&[
        (
            spec(
                "parameter",
                "a \\o b == a + b\nG(o(_, _)) == o(1, 2) + (1 \\o 2)\nM(a, b) == a * 10",
                "G(M)",
            ),
            "13",
        ),
        (
            spec("variable", "a \\o b == a + b", "2 \\o 3, o")
                .behaving("VARIABLES x, o\nInit == x = 0 /\\ o = 4\nNext == UNCHANGED <<x, o>>"),
            "5, 4",
        ),
    ]);
}

const BOTH: &str = "EXTENDS Naturals\na \\o b == a + b\no == 7\nV == <<2 \\o 3, o>>";

#[test]
fn an_instance_shows_both() {
    assert_shown(&[
        (
            spec("named", "I == INSTANCE M", "I!V, I!o, I!\\o(1, 2)").among(&[("M", BOTH)]),
            "<<5, 7>>, 7, 3",
        ),
        (
            spec(
                "named_operators",
                "I == INSTANCE M",
                "I!V, I!o(1, 2), I!\\o(1, 2)",
            )
            .among(&[(
                "M",
                "EXTENDS Naturals\na \\o b == a + b\no(a, b) == 7\nV == <<2 \\o 3, o(1, 2)>>",
            )]),
            "<<5, 7>>, 7, 3",
        ),
        (
            spec(
                "standard_symbol",
                "I == INSTANCE M",
                "I!leq(1, 2), I!\\leq(1, 2)",
            )
            .among(&[("M", "EXTENDS Naturals\nleq(a, b) == a > b")]),
            "false, true",
        ),
        (
            spec(
                "parameterized",
                "I(k) == INSTANCE M WITH c <- k",
                "I(5)!V, I(5)!o, I(5)!\\o(1, 2)",
            )
            .among(&[(
                "M",
                "EXTENDS Naturals\nCONSTANT c\na \\o b == a + b + c\no == 7\nV == <<2 \\o 3, o>>",
            )]),
            "<<10, 7>>, 7, 8",
        ),
        (
            spec(
                "substituted_by_name",
                "a \\preceq b == a * 10 + b\npreceq == 8\nJ == INSTANCE M",
                "J!V",
            )
            .among(&[(
                "M",
                "CONSTANT _ \\preceq _, preceq\nV == <<1 \\preceq 2, preceq>>",
            )]),
            "<<12, 8>>",
        ),
    ]);
}

/// The module that defines `o` takes `\o` from another one, the case of #475, or a module
/// takes the two from two others.
#[test]
fn a_module_defines_one_and_imports_the_other() {
    const BASE: (&str, &str) = ("B1", "EXTENDS Naturals\na \\o b == a + b");
    const EXTENDING: (&str, &str) = ("L1", "EXTENDS B1\no == 7");
    assert_shown(&[
        (
            spec("extended", "", "2 \\o 3, o")
                .extending("TLC, L1")
                .among(&[BASE, EXTENDING]),
            "5, 7",
        ),
        (
            spec("local_instance", "", "V")
                .extending("TLC, Mid")
                .among(&[
                    BASE,
                    EXTENDING,
                    ("Mid", "LOCAL INSTANCE L1\nV == <<2 \\o 3, o>>"),
                ]),
            "<<5, 7>>",
        ),
        (
            spec("unnamed_instance", "o == 4\nINSTANCE B1", "1 \\o 2, o").among(&[BASE]),
            "3, 4",
        ),
        (
            spec("two_modules", "", "1 \\o 2, o")
                .extending("TLC, B1, N")
                .among(&[BASE, ("N", "o == 4")]),
            "3, 4",
        ),
    ]);
}

#[test]
fn local_hides_only_the_name_it_defines() {
    assert_shown(&[
        (
            spec("local_infix", "", "V, o")
                .extending("TLC, M")
                .among(&[(
                    "M",
                    "EXTENDS Naturals\nLOCAL a \\o b == a + b\no == 6\nV == <<2 \\o 3, o>>",
                )]),
            "<<5, 6>>, 6",
        ),
        (
            spec("local_identifier", "", "V, 2 \\o 3")
                .extending("TLC, M")
                .among(&[(
                    "M",
                    "EXTENDS Naturals\na \\o b == a + b\nLOCAL o == 6\nV == <<2 \\o 3, o>>",
                )]),
            "<<5, 6>>, 5",
        ),
    ]);
}

#[test]
fn a_nested_module_sees_both_and_defines_either() {
    assert_shown(&[
        (
            spec(
                "nested_sees",
                "a \\preceq b == a * 10 + b\npreceq == 4\n---- MODULE In ----\n\
                 V == <<1 \\preceq 2, preceq>>\n====\nN == INSTANCE In",
                "N!V",
            ),
            "<<12, 4>>",
        ),
        (
            spec(
                "nested_identifier",
                "a \\preceq b == a * 10 + b\n---- MODULE In ----\npreceq == 4\n\
                 V == <<1 \\preceq 2, preceq>>\n====\nN == INSTANCE In",
                "N!V, N!preceq",
            ),
            "<<12, 4>>, 4",
        ),
        (
            spec(
                "nested_infix",
                "preceq == 4\n---- MODULE In ----\nEXTENDS Naturals\na \\preceq b == a * 10 + b\n\
                 V == <<1 \\preceq 2, preceq>>\n====\nN == INSTANCE In",
                "N!V, N!\\preceq(1, 2)",
            ),
            "<<12, 4>>, 12",
        ),
    ]);
}

#[test]
fn a_name_in_the_cfg_is_the_identifier() {
    assert_shown(&[
        (
            spec(
                "replaced",
                "a \\preceq b == a * 10 + b\npreceq == 4\nfive == 5",
                "1 \\preceq 2, preceq",
            )
            .configured("CONSTANT preceq <- five"),
            "12, 5",
        ),
        (
            spec(
                "replacing",
                "CONSTANT K\na \\preceq b == a * 10 + b\npreceq == 4",
                "1 \\preceq 2, K",
            )
            .configured("CONSTANT K <- preceq"),
            "12, 4",
        ),
    ]);
    assert_refused(&[
        (
            spec(
                "replaced_infix",
                "a \\preceq b == a * 10 + b\nother(a, b) == 5",
                "1 \\preceq 2",
            )
            .configured("CONSTANT preceq <- other"),
            REFUSED_CFG,
            "preceq",
        ),
        (
            spec(
                "replacing_infix",
                "CONSTANT K(_, _)\na \\preceq b == a * 10 + b",
                "K(1, 2)",
            )
            .configured("CONSTANT K <- preceq"),
            REFUSED_CFG,
            "preceq",
        ),
    ]);
}

/// A subexpression name follows an infix operator in prefix form.
#[test]
fn a_subexpression_name_selects_from_an_infix_definition() {
    assert_shown(&[
        (
            spec(
                "selected",
                "a \\preceq b == a + b\npreceq == 8 + 9",
                "\\preceq(3, 4)!1, preceq!1",
            ),
            "3, 8",
        ),
        (
            spec("selected_synonym", "a \\oplus b == a + b", "(+)(3, 4)!2"),
            "4",
        ),
        (
            spec(
                "selected_let",
                "V == LET a \\preceq b == a + b IN \\preceq(3, 4)!2",
                "V",
            ),
            "4",
        ),
        (
            spec(
                "selected_instance",
                "J == INSTANCE M",
                "J!\\preceq(3, 4)!1, J!preceq!1",
            )
            .among(&[(
                "M",
                "EXTENDS Naturals\na \\preceq b == a + b\npreceq == 8 + 9",
            )]),
            "3, 8",
        ),
    ]);
}

/// A use of one is no use of the other: both of these computed a value.
#[test]
fn one_does_not_define_the_other() {
    assert_refused(&[
        (
            spec("only_identifier", "preceq(a, b) == a + b", "1 \\preceq 2"),
            NOT_EVALUATED,
            "undefined custom operator: \\preceq",
        ),
        (
            spec("only_infix", "a \\preceq b == a + b", "preceq(1, 2)"),
            NOT_EVALUATED,
            "undefined variable `preceq`",
        ),
        (
            spec("only_infix_of_instance", "I == INSTANCE M", "I!o(1, 2)")
                .among(&[("M", "EXTENDS Naturals\na \\o b == a + b")]),
            NOT_EVALUATED,
            "operator o not found in instance I",
        ),
        (
            spec(
                "only_identifier_of_instance",
                "I == INSTANCE M",
                "I!\\o(1, 2)",
            )
            .among(&[("M", "EXTENDS Naturals\no(a, b) == a + b")]),
            NOT_EVALUATED,
            "operator \\o not found in instance I",
        ),
    ]);
}

/// `\o` and `\circ`, `(+)` and `\oplus` are one operator, which a module defines once.
#[test]
fn an_infix_operator_is_defined_once_by_any_of_its_symbols() {
    assert_refused(&[
        (
            spec(
                "twice",
                "a \\preceq b == a\na \\preceq b == b",
                "1 \\preceq 2",
            ),
            REFUSED,
            "multiple definitions of `\\preceq`: it is defined at line 6, column 1",
        ),
        (
            spec("circ", "a \\circ b == a + b\na \\o b == a - b", "1 \\o 2"),
            REFUSED,
            "multiple definitions of `\\o`",
        ),
        (
            spec("oplus", "a (+) b == a + b\na \\oplus b == a", "1 (+) 2"),
            REFUSED,
            "multiple definitions of `\\oplus`",
        ),
        (
            spec("symbols", "a ++ b == a\na ++ b == b", "1 ++ 2"),
            REFUSED,
            "multiple definitions of `++`",
        ),
        (
            spec(
                "constant",
                "CONSTANT _ \\preceq _\na \\preceq b == a",
                "1 \\preceq 2",
            ),
            REFUSED,
            "multiple definitions of `\\preceq`: it is declared as a constant",
        ),
    ]);
}

/// The definitions of a `LET` that starts in the column of the module's own belong to the
/// definition that did not parse, so `++` is defined once here.
#[test]
fn an_infix_operator_after_a_failed_definition_is_not_a_second_one() {
    assert_shown(&[
        (
            spec(
                "failed_let",
                "U == LET F(_ \\prec _) == 1\na ++ b == a\n      IN 1\na ++ b == b",
                "1 ++ 2",
            ),
            "2",
        ),
        (
            spec(
                "two_failed_lets",
                "U == LET F(_ \\prec _) == 1\na ++ b == a\n      IN 1\n\
                 V == LET F(_ \\prec _) == 1\na ++ b == b\n      IN 1",
                "7",
            ),
            "7",
        ),
    ]);
}

/// An infix parameter has the meaning the operator gives it, whatever an `INSTANCE` below
/// defines (#798).
#[test]
fn an_infix_parameter_hides_the_operator_of_a_later_instance() {
    assert_shown(&[(
        spec(
            "parameter_before_instance",
            "H(_ \\oplus _) == 1 \\oplus 2\nINSTANCE M",
            "H(LAMBDA a, b : <<a, b>>)",
        )
        .among(&[("M", "a \\oplus b == a")]),
        "<<1, 2>>",
    )]);
}

/// A `LET` operator `\preceq` of one module does not take the place of the one another module
/// defines where an operator passed to it is called.
#[test]
fn a_let_operator_does_not_capture_the_infix_operator_of_a_passed_operator() {
    const DEFINES: (&str, &str) = (
        "M1",
        "EXTENDS Integers\na \\preceq b == a + b\nF(z) == z \\preceq 10",
    );
    const BINDS: (&str, &str) = (
        "M2",
        "EXTENDS Integers\n\
         W(f(_)) == LET a \\preceq b == a - b IN <<f(3), 3 \\preceq 1>>\n\
         P(f(_), _ \\preceq _) == <<f(3), 3 \\preceq 1>>",
    );
    assert_shown(&[(
        spec("captured", "", "W(F), W(LAMBDA z : z \\preceq 5), P(F, -)")
            .extending("TLC, Integers, M1, M2")
            .among(&[DEFINES, BINDS]),
        "<<13, 2>>, <<8, 2>>, <<13, 2>>",
    )]);
}

/// The symbol of an infix parameter can contain `=`, also where an `INSTANCE` in a `LET`
/// reads the parameter.
#[test]
fn an_infix_parameter_with_an_equals_sign_is_read_by_a_let_instance() {
    let given = |name, definitions| {
        spec(name, definitions, "G(LAMBDA p, q : p * 10 + q)")
            .among(&[("N", "EXTENDS Naturals\nCONSTANT u\nV == u")])
    };
    assert_shown(&[
        (
            given(
                "equals_bar",
                "G(_ =| _) == LET J == INSTANCE N WITH u <- 5 =| 1 IN J!V",
            ),
            "51",
        ),
        (
            given(
                "colon_equals",
                "G(_ := _) == LET J == INSTANCE N WITH u <- 5 := 1 IN J!V",
            ),
            "51",
        ),
    ]);
}

/// A `LOCAL` operator is shown by its symbol too.
#[test]
fn a_local_infix_action_is_named_by_its_symbol() {
    let local = spec("local_action", "ASSUME TRUE", "x")
        .extending("TLC, A")
        .behaving("Init == x = 0\nLeft == x < 2 \\/ Assert(FALSE, \"two\")")
        .among(&[(
            "A",
            "EXTENDS Naturals\nVARIABLE x\nLOCAL a ++ b == x = a /\\ x' = b\n\
             Next == 0 ++ 1 \\/ 1 ++ 2",
        )])
        .configured("INVARIANT Left\n");
    let (_, output) = local.run("walker");
    assert!(output.contains("--[ ++ ]-->"), "{output}");
    assert!(!output.contains("\\++"), "{output}");
}

/// Two `LET`s of a property define `++`, and the operator of the outer one that is passed to
/// the inner one reads its own. The property was checked with the inner one's.
#[test]
fn a_let_operator_in_a_property_keeps_its_infix_operator() {
    let property = |name, definitions| {
        spec(name, definitions, "x")
            .behaving("VARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\nFair == WF_x(Next)")
            .configured("PROPERTY Prop\n")
    };
    let fails = property(
        "property_fails",
        "W(f(_), v) == LET a ++ b == a * 0 IN f(v) /\\ (v ++ 1) = 0\n\
         Prop == LET a ++ b == a + b\n             \
         F(z) == (z ++ 10) = 0\n         IN []W(F, x)",
    );
    let holds = property(
        "property_holds",
        "W(f(_), v) == LET a ++ b == a + b IN f(v) /\\ (v ++ 1) > 0\n\
         Prop == LET a ++ b == a * b\n             \
         F(z) == (z ++ 0) = 0\n         IN []W(F, x)",
    );
    assert_refused(&[(fails, 12, "Prop"), (holds, 0, "No errors found")]);
}
