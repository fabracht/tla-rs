use std::process::Command;

const INSTANCED: [(&str, &str); 32] = [
    (
        "Declares",
        "EXTENDS Naturals\nCONSTANT c\nVARIABLE v\nVal == c",
    ),
    ("Constant", "EXTENDS Naturals\nCONSTANT c\nVal == c"),
    ("Extending", "EXTENDS Constant\nW == Val"),
    ("Given", "INSTANCE Constant WITH c <- 4\nW == Val"),
    ("Missing", "INSTANCE Constant\nW == Val"),
    ("Defines", "c == 6"),
    ("Operator", "a \\oplus b == <<b, a>>"),
    (
        "UsesOperator",
        "LOCAL INSTANCE Operator\nJ == INSTANCE Constant WITH c <- <<2>> \\oplus <<5>>\n\
         Sum == J!Val",
    ),
    ("ExtendsUse", "EXTENDS UsesOperator"),
    (
        "Recursion",
        "EXTENDS Naturals\nCONSTANT Eval(_)\nDec(n) == IF n = 0 THEN 0 ELSE 1 + Eval(n - 1)",
    ),
    (
        "TakesOperators",
        "CONSTANT _ \\oplus _, _ ++ _, _ @@ _\nVal == 1",
    ),
    ("ShowsBags", "EXTENDS Bags, TLC\na ++ b == a"),
    ("Orders", "a \\prec b == b"),
    ("TakesNat", "CONSTANT Nat\nVal == 1"),
    ("InfixConstants", "CONSTANTS _ \\oplus _, _ @@ _"),
    ("ExtendsConstants", "EXTENDS InfixConstants"),
    (
        "UsesConstants",
        "EXTENDS ExtendsConstants\nBag == <<6>> \\oplus <<4>>\n\
         Function == <<1>> @@ <<5, 2>>",
    ),
    (
        "SelectsConstants",
        "EXTENDS ExtendsConstants, Naturals\nBag == <<6>> \\oplus <<4>>\nPlain == 4 + 5",
    ),
    (
        "SelectsOperator",
        "EXTENDS Operator, Naturals\nBag == <<6>> \\oplus <<4>>\nPlain == 4 + 5",
    ),
    ("Bars", "a | b == <<b, a>>\na $ b == <<b, a>>"),
    ("ExtendsBars", "EXTENDS Bars, Naturals"),
    (
        "SelectsBars",
        "EXTENDS ExtendsBars\nBar == 7 | 2\nDollar == 8 $ 3\nTHEOREM Holds == 7 | 2 = <<2, 7>>",
    ),
    (
        "UsesBarInLet",
        "EXTENDS ExtendsBars\nOp(_ \\preceq _) == LET M == INSTANCE Compares IN M!Val | 1\n\
         Given(c) == LET M == INSTANCE Constant IN M!Val | 1\n\
         Infix == Op(LAMBDA a, b : <<a, b>>)\nPlain == Given(3)",
    ),
    ("Pair", "Both == <<4, 5>>"),
    (
        "AsksBesideBar",
        "EXTENDS ExtendsBars\nI == INSTANCE Pair\nPart == 1 | I!Both!1",
    ),
    ("Compares", "CONSTANT _ \\preceq _\nVal == 1 \\preceq 2"),
    (
        "ComparesBeside",
        "CONSTANT _ \\preceq _\npreceq(a, b) == 7\nVal == 1 \\preceq 2",
    ),
    (
        "PassesOn",
        "CONSTANT _ \\preceq _\nM == INSTANCE Compares\nNamed == M!Val",
    ),
    (
        "PassesOperator",
        "CONSTANT _ \\preceq _\nApply(Op(_, _)) == Op(1, 2)\nVal == Apply(\\preceq)",
    ),
    ("DefinesInfix", "a \\preceq b == <<b, a, 3>>"),
    ("DefinesIdentifier", "preceq(a, b) == <<b, a>>"),
    (
        "ExtendsInfix",
        "EXTENDS DefinesInfix\nM == INSTANCE Compares\nNamed == M!Val",
    ),
];

/// The exit code and the output of `tla` for a module with `declarations` that prints
/// `value`, next to the modules of [`INSTANCED`].
fn run(name: &str, declarations: &str, value: &str) -> (Option<i32>, String) {
    run_with("walker", name, declarations, value)
}

fn run_with(engine: &str, name: &str, declarations: &str, value: &str) -> (Option<i32>, String) {
    let thread = std::thread::current();
    let test = thread.name().unwrap_or("main");
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("instance_substitutions")
        .join(test)
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    for (module, text) in INSTANCED {
        let text = format!("---- MODULE {module} ----\n{text}\n====\n");
        std::fs::write(dir.join(format!("{module}.tla")), text).unwrap();
    }
    let root = format!(
        "---- MODULE Root ----\nEXTENDS Naturals, TLC\nVARIABLE x\n{declarations}\n\
         Init == x = 0\nNext == UNCHANGED x\nShown == PrintT(<<\"shown\", {value}>>)\n====\n"
    );
    std::fs::write(dir.join("Root.tla"), root).unwrap();
    std::fs::write(
        dir.join("Root.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Shown\n",
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg("Root.tla")
        .env("TLA_ENGINE", engine)
        .current_dir(&dir)
        .output()
        .unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    (output.status.code(), text)
}

fn assert_rejected(name: &str, declarations: &str, value: &str, error: &str) {
    let (code, output) = run(name, declarations, value);
    assert_eq!(code, Some(150), "{name}: {output}");
    assert!(output.contains(error), "{name}: {output}");
}

/// Fails unless [`run`] prints `shown` for `value` with each engine.
fn assert_shown(name: &str, declarations: &str, value: &str, shown: &str) {
    for engine in ["walker", "inference"] {
        let (code, output) = run_with(engine, name, declarations, value);
        assert_eq!(code, Some(0), "{name} {engine}: {output}");
        let expected = format!("<<\"shown\", {shown}>>");
        assert!(output.contains(&expected), "{name} {engine}: {output}");
    }
}

/// A `WITH` can only give what the instanced module, or one it extends, declares, and each
/// name once (#498).
#[test]
fn a_substitution_of_what_the_module_does_not_declare_is_an_error() {
    for (name, declarations, value, target) in [
        (
            "undeclared",
            "M == INSTANCE Declares WITH c <- 1, zz <- 3, v <- x",
            "M!Val",
            "zz",
        ),
        (
            "defined",
            "M == INSTANCE Constant WITH c <- 1, Val <- 3",
            "M!Val",
            "Val",
        ),
        (
            "unnamed",
            "INSTANCE Constant WITH c <- 2, q <- 1",
            "Val",
            "q",
        ),
        ("instanced", "M == INSTANCE Given WITH c <- 9", "M!W", "c"),
        (
            "parameter",
            "M(q) == INSTANCE Constant WITH q <- 1, c <- 2",
            "M(1)!Val",
            "q",
        ),
        (
            "infix",
            "G(a, b) == a\nM == INSTANCE Constant WITH c <- 1, ++ <- G",
            "M!Val",
            "++",
        ),
        ("standard", "M == INSTANCE Naturals WITH q <- 1", "7", "q"),
        (
            "let",
            "Op == LET I == INSTANCE Constant WITH c <- 2, d <- 3 IN I!Val",
            "Op",
            "d",
        ),
        (
            "let_parameter",
            "c == 100\nOp(max) == LET I == INSTANCE Constant WITH cc <- max IN I!Val",
            "Op(3)",
            "cc",
        ),
    ] {
        let error = format!("Identifier '{target}' is not a legal target of a substitution");
        assert_rejected(name, declarations, value, &error);
    }
    assert_rejected(
        "twice",
        "M == INSTANCE Constant WITH c <- 1, c <- 2",
        "M!Val",
        "Multiple substitutions for symbol 'c'",
    );
    assert_rejected(
        "twice_let_parameter",
        "Op(d, e) == LET I == INSTANCE Constant WITH c <- d, c <- e IN I!Val",
        "Op(1, 2)",
        "Multiple substitutions for symbol 'c'",
    );
}

/// What a `WITH` leaves out must be visible where the `INSTANCE` is written, not only
/// where that module is used (#594).
#[test]
fn a_constant_without_a_substitution_is_an_error() {
    for (name, declarations, value, symbol) in [
        ("missing", "M == INSTANCE Constant", "M!Val", "c"),
        (
            "missing_variable",
            "M == INSTANCE Declares WITH c <- 1",
            "M!Val",
            "v",
        ),
        ("missing_below", "M(c) == INSTANCE Missing", "M(3)!W", "c"),
        (
            "defined_later",
            "M == INSTANCE Constant\nc == 5",
            "M!Val",
            "c",
        ),
        (
            "declared_later",
            "M == INSTANCE Declares WITH c <- 1\nVARIABLE v",
            "7",
            "v",
        ),
        (
            "an_instance",
            "c == INSTANCE Defines\nM == INSTANCE Constant",
            "M!Val",
            "c",
        ),
        (
            "infix_later",
            "M == INSTANCE TakesOperators\na \\oplus b == a\na ++ b == a",
            "7",
            "++",
        ),
        (
            "instanced_later",
            "M == INSTANCE Constant\nINSTANCE Defines",
            "M!Val",
            "c",
        ),
        (
            "missing_in_let",
            "Op == LET I == INSTANCE Constant IN I!Val",
            "Op",
            "c",
        ),
        (
            "bound_later",
            "Op == LET I == INSTANCE Constant c == 7 IN I!Val",
            "Op",
            "c",
        ),
        (
            "bound_at_the_use",
            "Op == LET I == INSTANCE Constant IN {I!Val : c \\in {7}}",
            "Op",
            "c",
        ),
        (
            "bound_at_a_selector",
            "Op == LET a == (LET I == INSTANCE Constant IN I!Val) + 2 IN LET c == 5 IN a!1",
            "Op",
            "c",
        ),
        (
            "own_definition",
            "c == LET I == INSTANCE Constant IN I!Val",
            "c",
            "c",
        ),
        (
            "own_operator",
            "c(n) == LET I == INSTANCE Constant IN 5",
            "c(1)",
            "c",
        ),
        ("infix", "M == INSTANCE Compares", "M!Val", "\\preceq"),
        (
            "infix_identifier",
            "preceq(a, b) == a\nM == INSTANCE Compares",
            "M!Val",
            "\\preceq",
        ),
        (
            "infix_identifier_imported",
            "INSTANCE DefinesIdentifier\nM == INSTANCE Compares",
            "M!Val",
            "\\preceq",
        ),
        (
            "infix_identifier_around",
            "preceq(a, b) == a\n---- MODULE In ----\nM == INSTANCE Compares\nZ == M!Val\n====\n\
             N == INSTANCE In",
            "N!Z",
            "\\preceq",
        ),
        (
            "infix_in_let",
            "Op == LET M == INSTANCE Compares IN M!Val",
            "Op",
            "\\preceq",
        ),
        (
            "infix_later_in_let",
            "Op == LET M == INSTANCE Compares a \\preceq b == a IN M!Val",
            "Op",
            "\\preceq",
        ),
        (
            "infix_in_another_let",
            "One == LET a \\preceq b == a IN 1 \\preceq 2\n\
             Op == LET M == INSTANCE Compares IN M!Val",
            "Op",
            "\\preceq",
        ),
        (
            "missing_in_nested",
            "---- MODULE In ----\nINSTANCE Constant\nZ == Val\n====\nc == 8\nM == INSTANCE In",
            "M!Z",
            "c",
        ),
    ] {
        let error = format!("Substitution missing for symbol {symbol} of module");
        assert_rejected(name, declarations, value, &error);
    }
}

#[test]
fn a_visible_name_is_substituted_for_itself() {
    for (name, declarations, value, shown) in [
        ("defined", "c == 5\nM == INSTANCE Constant", "M!Val", 5),
        (
            "imported",
            "LOCAL INSTANCE Defines\nM == INSTANCE Constant",
            "M!Val",
            6,
        ),
        ("own_parameter", "M(c) == INSTANCE Constant", "M(3)!Val", 3),
        ("extended", "M == INSTANCE Extending WITH c <- 9", "M!W", 9),
        ("given_below", "M == INSTANCE Given", "M!W", 4),
        (
            "operator_parameter",
            "Op(c) == LET I == INSTANCE Constant IN I!Val",
            "Op(4)",
            4,
        ),
        (
            "let_definition",
            "Op == LET c == 3 IN LET I == INSTANCE Constant IN I!Val",
            "Op",
            3,
        ),
        (
            "recursive",
            "RECURSIVE Eval(_)\nM == INSTANCE Recursion\nEval(n) == M!Dec(n)",
            "Eval(3)",
            3,
        ),
        (
            "standard_operators",
            "LOCAL INSTANCE ShowsBags\nM == INSTANCE TakesOperators",
            "M!Val",
            1,
        ),
        (
            "operators_around",
            "LOCAL INSTANCE Bags\na ++ b == a\n---- MODULE In ----\nINSTANCE TakesOperators\n\
             Z == Val\n====\nM == INSTANCE In",
            "M!Z",
            1,
        ),
        ("standard_set", "M == INSTANCE TakesNat", "M!Val", 1),
        (
            "proof",
            "LEMMA L == ASSUME NEW c PROVE TRUE\n  <1> DEFINE J == INSTANCE Constant\n  \
             <1>1. J!Val = J!Val OBVIOUS\n  <1> QED BY <1>1\nVal == 2",
            "Val",
            2,
        ),
        (
            "proof_step",
            "THEOREM L == ASSUME NEW c PROVE TRUE\n<1> INSTANCE Constant\n\
             <1>1. INSTANCE Constant\n<1> QED\nJ == INSTANCE Constant WITH c <- 2",
            "J!Val",
            2,
        ),
        (
            "proof_step_on_a_line",
            "THEOREM ASSUME NEW c PROVE TRUE\nPROOF <1>1. TRUE OBVIOUS <1> INSTANCE Constant\n\
             <1> QED OBVIOUS\nJ == INSTANCE Constant WITH c <- 2",
            "J!Val",
            2,
        ),
        (
            "nested",
            "c == 8\n---- MODULE In ----\nINSTANCE Constant\nZ == Val\n====\nM == INSTANCE In",
            "M!Z",
            8,
        ),
    ] {
        let (code, output) = run(&format!("visible_{name}"), declarations, value);
        assert_eq!(code, Some(0), "{name}: {output}");
        let expected = format!("<<\"shown\", {shown}>>");
        assert!(output.contains(&expected), "{name}: {output}");
    }
}

/// An infix constant that a `WITH` leaves out is the operator its symbol is where the
/// `INSTANCE` is written, and never an identifier operator of that name (#573).
#[test]
fn an_infix_constant_without_a_substitution_is_the_operator_around_it() {
    let own = "a \\preceq b == <<b, a>>\n";
    for (name, declarations, value, shown) in [
        ("own", "M == INSTANCE Compares", "M!Val", "<<2, 1>>"),
        (
            "parameter",
            "M(n) == INSTANCE Compares",
            "M(1)!Val",
            "<<2, 1>>",
        ),
        ("unnamed", "INSTANCE Compares", "Val", "<<2, 1>>"),
        (
            "let",
            "Op == LET M == INSTANCE Compares IN M!Val",
            "Op",
            "<<2, 1>>",
        ),
        (
            "nested",
            "---- MODULE In ----\nM == INSTANCE Compares\nZ == M!Val\n====\nN == INSTANCE In",
            "N!Z",
            "<<2, 1>>",
        ),
        (
            "constant_below",
            "M == INSTANCE PassesOn",
            "<<M!Named, M!M!Val>>",
            "<<<<2, 1>>, <<2, 1>>>>",
        ),
        (
            "constant_below_unnamed",
            "INSTANCE PassesOn",
            "Named",
            "<<2, 1>>",
        ),
        (
            "beside_identifier",
            "M == INSTANCE ComparesBeside",
            "<<M!Val, M!preceq(1, 2)>>",
            "<<<<2, 1>>, 7>>",
        ),
        (
            "beside_identifier_unnamed",
            "INSTANCE ComparesBeside",
            "Val",
            "<<2, 1>>",
        ),
        (
            "as_argument",
            "M == INSTANCE PassesOperator",
            "M!Val",
            "<<2, 1>>",
        ),
    ] {
        let declarations = format!("{own}{declarations}");
        assert_shown(&format!("implicit_{name}"), &declarations, value, shown);
    }
    for (name, declarations, value, shown) in [
        (
            "imported",
            "LOCAL INSTANCE DefinesInfix\nM == INSTANCE Compares",
            "M!Val",
            "<<2, 1, 3>>",
        ),
        (
            "imported_around",
            "LOCAL INSTANCE DefinesInfix\n---- MODULE In ----\nM == INSTANCE Compares\n\
             Z == M!Val\n====\nN == INSTANCE In",
            "N!Z",
            "<<2, 1, 3>>",
        ),
        (
            "defined_below",
            "M == INSTANCE ExtendsInfix",
            "M!Named",
            "<<2, 1, 3>>",
        ),
        (
            "let_definition",
            "Op == LET a \\preceq b == <<b, a>> IN LET M == INSTANCE Compares IN M!Val",
            "Op",
            "<<2, 1>>",
        ),
        (
            "operator_parameter",
            "Op(_ \\preceq _) == LET M == INSTANCE Compares IN M!Val",
            "<<Op(LAMBDA a, b : b), Op(LAMBDA a, b : a)>>",
            "<<2, 1>>",
        ),
    ] {
        assert_shown(&format!("implicit_{name}"), declarations, value, shown);
    }
}

/// The operator around an `INSTANCE` that takes the place of an infix constant can be one of
/// a standard module, or a definition that takes the place of that one.
#[test]
fn an_infix_constant_without_a_substitution_is_a_standard_operator() {
    let bags = "LOCAL INSTANCE Bags\n";
    for (name, declarations, value) in [
        ("plain", "M == INSTANCE UsesConstants", "M!Bag, M!Function"),
        (
            "parameter",
            "M(n) == INSTANCE UsesConstants",
            "M(1)!Bag, M(1)!Function",
        ),
        ("unnamed", "INSTANCE UsesConstants", "Bag, Function"),
        (
            "let",
            "Op == LET M == INSTANCE UsesConstants IN <<M!Bag, M!Function>>",
            "Op[1], Op[2]",
        ),
    ] {
        let declarations = format!("{bags}{declarations}");
        let name = format!("standard_{name}");
        assert_shown(&name, &declarations, value, "<<10>>, <<1, 2>>");
    }
    assert_shown(
        "standard_replaced",
        "a \\oplus b == b\nM == INSTANCE UsesConstants",
        "M!Bag, M!Function",
        "<<4>>, <<1, 2>>",
    );
}

/// `\oplus` and `@@` are constants of the modules `UsesConstants` extends, and not the
/// operators of `Bags` and `TLC`.
#[test]
fn an_infix_constant_of_an_extended_module_is_replaced() {
    for (name, instance, alias) in [
        ("infix_plain", "J", "J"),
        ("infix_parameter", "J(n)", "J(1)"),
    ] {
        let declarations = format!(
            "p ++ q == <<q, p>>\n\
             {instance} == INSTANCE UsesConstants WITH \\oplus <- ++, @@ <- ++"
        );
        let value = format!("{alias}!Bag, {alias}!Function");
        let (code, text) = run(name, &declarations, &value);
        assert_eq!(code, Some(0), "{text}");
        assert!(
            text.contains("<<<<4>>, <<6>>>>, <<<<5, 2>>, <<1>>>>"),
            "{text}"
        );
    }
}

/// A subexpression name reaches the definitions of a module that extends an infix constant or
/// operator of a standard symbol (TLC: `<<9, 4, <<6>>, <<4>>>>`).
#[test]
fn a_part_is_selected_through_an_instance_of_a_module_that_extends_an_infix_symbol() {
    for (name, declarations, alias) in [
        (
            "part_with",
            "p ++ q == <<q, p>>\nJ == INSTANCE SelectsConstants WITH \\oplus <- ++, @@ <- ++",
            "J",
        ),
        (
            "part_parameter",
            "p ++ q == <<q, p>>\n\
             J(n) == INSTANCE SelectsConstants WITH \\oplus <- ++, @@ <- ++",
            "J(1)",
        ),
        ("part_operator", "J == INSTANCE SelectsOperator", "J"),
    ] {
        let value = format!("{alias}!Plain, {alias}!Plain!1, {alias}!Bag!1, {alias}!Bag!2");
        assert_shown(name, declarations, &value, "9, 4, <<6>>, <<4>>");
    }
}

/// `|` and `$` are operators only where a module defines them, so a definition that uses one
/// parses once the module is known to extend it, and an instance shows its parts, its theorems
/// and what its `LET`s instance.
#[test]
fn an_instance_shows_what_a_module_writes_with_symbols_it_extends() {
    for (name, declarations, value, shown) in [
        (
            "bar_parts",
            "J == INSTANCE SelectsBars",
            "J!Bar!1, J!Dollar!2, IF J!Holds THEN 1 ELSE 0",
            "7, 3, 1",
        ),
        (
            "bar_let",
            "J == INSTANCE UsesBarInLet",
            "J!Infix, J!Plain",
            "<<1, <<1, 2>>>>, <<1, 3>>",
        ),
        (
            "bar_let_parameter",
            "J(n) == INSTANCE UsesBarInLet",
            "J(1)!Infix, J(1)!Plain",
            "<<1, <<1, 2>>>>, <<1, 3>>",
        ),
        (
            "unparsed_and_unused",
            "Op(_ \\preceq _) == LET M == INSTANCE Compares\n\
             \x20                   IN <<M!Val, LET Z(_ ++ _) == 1 ++ 2 IN Z(LAMBDA a, b : 3)>>",
            "5",
            "5",
        ),
        (
            "unparsed_theorem",
            "THEOREM Named == \\A c \\in {1} : LET M == INSTANCE Constant\n\
             \x20                   IN <<M!Val, LET Z(_ ++ _) == 1 ++ 2 IN Z(LAMBDA a, b : 3)>> = 1",
            "5",
            "5",
        ),
        (
            "part_beside_bar",
            "J == INSTANCE AsksBesideBar",
            "J!Part",
            "<<4, 1>>",
        ),
    ] {
        assert_shown(name, declarations, value, shown);
    }
}

/// The `WITH` of a named instance uses the infix operator its module imports when the symbol
/// is also one of the `Bags` module, however that module is used (TLC: `<<<<5>>, <<2>>>>`).
#[test]
fn a_with_uses_the_operator_its_module_imports_for_a_built_in_symbol() {
    for (name, declarations, value) in [
        ("operator_unnamed", "INSTANCE UsesOperator", "Sum"),
        ("operator_local", "LOCAL INSTANCE UsesOperator", "Sum"),
        ("operator_named", "M == INSTANCE UsesOperator", "M!Sum"),
        ("operator_extended", "INSTANCE ExtendsUse", "Sum"),
    ] {
        let (code, output) = run(name, declarations, value);
        assert_eq!(code, Some(0), "{name}: {output}");
        assert!(
            output.contains("<<\"shown\", <<<<5>>, <<2>>>>>>"),
            "{name}: {output}"
        );
    }
}

/// A `LET` instance that nothing uses takes the names bound around it as one that is used
/// does, and is an error without them (TLC: the same).
#[test]
fn an_unused_let_instance_takes_the_names_around_it() {
    for (name, definition, value) in [
        (
            "parameter",
            "Op(c) == LET I == INSTANCE Constant IN 5",
            "Op(1)",
        ),
        (
            "quantifier",
            "Op == \\E c \\in {1} : LET I == INSTANCE Constant IN 5 = 5",
            "IF Op THEN 5 ELSE 6",
        ),
        (
            "earlier",
            "Op == LET c == 3 I == INSTANCE Constant IN 5",
            "Op",
        ),
        (
            "outer_let",
            "Op == LET c == 3 IN LET I == INSTANCE Constant IN 5",
            "Op",
        ),
        (
            "function",
            "f[c \\in {1}] == LET I == INSTANCE Constant IN 5",
            "f[1]",
        ),
        (
            "own_function",
            "c[n \\in {1}] == LET I == INSTANCE Constant IN 5",
            "c[1]",
        ),
        (
            "own_recursive",
            "RECURSIVE Eval(_)\nEval(n) == LET I == INSTANCE Recursion IN 5",
            "Eval(1)",
        ),
        (
            "unused_with",
            "Op(c) == LET I == INSTANCE Constant J == INSTANCE Constant WITH c <- I!Val IN 5",
            "Op(1)",
        ),
        (
            "one_of_two",
            "Op(c) == LET I == INSTANCE Constant J == INSTANCE Constant IN J!Val",
            "Op(5)",
        ),
        (
            "before_an_import",
            "Op(c) == LET I == INSTANCE Constant IN 5\nINSTANCE Defines",
            "Op(1)",
        ),
        (
            "given_before_an_import",
            "Op(c) == LET I == INSTANCE Constant WITH c <- c IN 5\nINSTANCE Defines",
            "Op(1)",
        ),
        (
            "in_a_with",
            "M == INSTANCE Constant WITH c <- \\E c \\in {1} : LET I == INSTANCE Constant IN TRUE",
            "IF M!Val THEN 5 ELSE 6",
        ),
        (
            "in_a_with_of_parameters",
            "M(c) == INSTANCE Constant WITH c <- LET I == INSTANCE Constant IN 5",
            "M(1)!Val",
        ),
        (
            "set",
            "Op == {LET I == INSTANCE Constant IN c : c \\in {5}}",
            "CHOOSE n \\in Op : TRUE",
        ),
    ] {
        let (status, output) = run(&format!("unused_{name}"), definition, value);
        assert_eq!(status, Some(0), "{name}: {output}");
        assert!(output.contains("<<\"shown\", 5>>"), "{name}: {output}");
    }
    assert_rejected(
        "unused_without",
        "Op(d) == LET I == INSTANCE Constant IN 5",
        "Op(1)",
        "Substitution missing for symbol c",
    );
    assert_rejected(
        "unused_before_the_name",
        "Op == LET I == INSTANCE Constant c == 3 IN 5",
        "Op",
        "Substitution missing for symbol c",
    );
    assert_rejected(
        "unused_elsewhere",
        "Op == (LET I == INSTANCE Constant IN 1 = 1) \\/ (\\E c \\in {1} : TRUE)",
        "Op",
        "Substitution missing for symbol c",
    );
}

/// A definition right after a step label is part of the proof, whatever the label, and one
/// after a proof that ends by citing a step in a formula is not (TLC: the values given).
#[test]
fn a_definition_is_local_to_a_proof_only_after_a_step_label() {
    for (label, level) in [
        ("<2>", "<2>"),
        ("<2>1.", "<2>"),
        ("<2>*", "<2>"),
        ("<2>*.", "<2>"),
        ("<2>a_b", "<2>"),
        ("<+>", "<*>"),
        ("<+>1.", "<*>"),
    ] {
        let theorem = format!(
            "THEOREM TRUE\n <1>1. ASSUME NEW c PROVE TRUE\n  {label} P == LET J == INSTANCE \
             Constant IN 1\n  {level} QED OBVIOUS\n <1> QED OBVIOUS\nResult == 1"
        );
        let (code, output) = run("step_label", &theorem, "Result");
        assert_eq!(code, Some(0), "{label}: {output}");
        assert!(output.contains("<<\"shown\", 1>>"), "{label}: {output}");
    }
    for proof in [
        "BY <1>1",
        "BY TRUE => <1>1",
        "PROOF BY ~ <1>1",
        "BY (<1>1)",
        "BY <1>1, TRUE /\\\n <1>1",
    ] {
        let theorem = format!("THEOREM TRUE\n <1>1. TRUE OBVIOUS\n <1>2. QED {proof}\nResult == 1");
        let (code, output) = run("cited_step", &theorem, "Result");
        assert_eq!(code, Some(0), "{proof}: {output}");
        assert!(output.contains("<<\"shown\", 1>>"), "{proof}: {output}");
    }
}

/// An operator that a proof only names, at the end of a `DEF` list, takes no operand, so the
/// step after it starts with its label (TLC: the value given).
#[test]
fn a_step_after_a_named_operator_has_a_label() {
    for proof in [
        "BY DEF \\prec",
        "BY DEFS \\prec",
        "BY DEF One, \\prec",
        "BY DEF +",
        "BY DEF One, -",
        "BY DEF N!\\prec",
    ] {
        let theorem = format!(
            "a \\prec b == a < b\nOne == 1\nN == INSTANCE Orders\nTHEOREM \\A c \\in Nat : TRUE\n \
             <1>1. TAKE c \\in Nat\n <1>2. TRUE\n  {proof}\n <1>3. J == INSTANCE Constant\n \
             <1>4. QED BY <1>2\nResult == 1"
        );
        let (code, output) = run("named_operator", &theorem, "Result");
        assert_eq!(code, Some(0), "{proof}: {output}");
        assert!(output.contains("<<\"shown\", 1>>"), "{proof}: {output}");
    }
}

/// An operator is not defined in its own body for an `INSTANCE` there, also when a selector
/// names a part of the body (SANY: the same error).
#[test]
fn a_selected_body_does_not_see_its_own_definition() {
    let body = "c == LET J == INSTANCE Constant IN part:: J!Val";
    for selected in ["", "\nD == c!part", "\nD == c!1"] {
        let declarations = format!("{body}{selected}");
        let error = "Substitution missing for symbol c of module Constant";
        assert_rejected("selected_body", &declarations, "1", error);
    }
}
