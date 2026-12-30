//! The names of the standard modules' operators (`Len`, `Cardinality`, `TLCGet`, ...): a module
//! can give one a meaning of its own, and `I!Len` is the operator of the module that `I` is an
//! instance of.

use std::process::Command;

/// Every name that the lexer reads as a keyword, but `Nat` and `Int`, which these specifications
/// import with the arithmetic.
const NAMES: [&str; 32] = [
    "Cardinality",
    "IsFiniteSet",
    "Len",
    "Head",
    "Tail",
    "Append",
    "SubSeq",
    "SelectSeq",
    "Seq",
    "Print",
    "Assert",
    "JavaTime",
    "SystemTime",
    "Permutations",
    "SortSeq",
    "PrintT",
    "ToString",
    "RandomElement",
    "TLCGet",
    "TLCSet",
    "Any",
    "TLCEval",
    "IsABag",
    "BagToSet",
    "SetToBag",
    "BagIn",
    "EmptyBag",
    "BagUnion",
    "SubBag",
    "BagOfAll",
    "BagCardinality",
    "CopiesIn",
];

/// A behavior that needs no import.
const STILL: &str = "Init == x = 0\nNext == x' = x\nSpec == Init /\\ [][Next]_x";

const BEHAVIOR: &str = "Init == x = 0\nNext == x' = 1 - x\nSpec == Init /\\ [][Next]_x";

/// Runs the module `Spec` with the lines `definitions` beside `modules` on both engines, and
/// checks the exit status.
fn assert_exit(name: &str, modules: &[(&str, &str)], definitions: &str, cfg: &str, expected: i32) {
    let root = format!("{definitions}\n{BEHAVIOR}");
    assert_module(name, modules, &root, cfg, expected);
}

fn assert_module(name: &str, modules: &[(&str, &str)], root: &str, cfg: &str, expected: i32) {
    for engine in ["walker", "inference"] {
        let dir = std::env::temp_dir().join(format!("tla_standard_names_{name}_{engine}"));
        std::fs::create_dir_all(&dir).unwrap();
        for (module, text) in modules.iter().chain(&[("Spec", root)]) {
            let text = format!("---- MODULE {module} ----\n{text}\n====\n");
            std::fs::write(dir.join(format!("{module}.tla")), text).unwrap();
        }
        let cfg = format!("SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n{cfg}\n");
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
            Some(expected),
            "{name} {engine}: {text}"
        );
    }
}

/// Checks that the conjuncts of `Inv` hold after `definitions`, and that `Inv` is evaluated:
/// its negation is violated.
fn assert_holds(name: &str, modules: &[(&str, &str)], definitions: &str, conjuncts: &[String]) {
    let conjuncts: String = conjuncts.iter().map(|e| format!("\n  /\\ {e}")).collect();
    let definitions = format!("{definitions}\nInv =={conjuncts}\nNever == ~Inv");
    assert_exit(name, modules, &definitions, "INVARIANT Inv", 0);
    let negated = format!("{name}_negated");
    assert_exit(&negated, modules, &definitions, "INVARIANT Never", 12);
}

fn for_each_name(line: impl Fn(&str) -> String) -> Vec<String> {
    NAMES.iter().map(|name| line(name)).collect()
}

/// A specification can define, declare and bind each of the names (#543, #401).
#[test]
fn a_module_gives_the_names_its_own_meaning() {
    let start = "EXTENDS Integers\nVARIABLE x\n";
    for (role, definition, conjunct) in [
        (
            "operator",
            "@(q, r) == <<q, r, x>>",
            "@(5, 6) = <<5, 6, x>>",
        ),
        ("value", "@ == <<x>>", "@[1] = x"),
        ("function", "@[q \\in 0..2] == q + x", "@[1] = 1 + x"),
        ("parameter", "Of@(@, b) == <<b, @>>", "Of@(5, 6) = <<6, 5>>"),
        (
            "operator_parameter",
            "Of@(@(_)) == @(1)",
            "Of@(LAMBDA @ : @ + x) = 1 + x",
        ),
        ("bound", "", "\\A a \\in 1..2, @ \\in 1..2 : @ + x >= x"),
        ("chosen", "", "(CHOOSE @ \\in 1..3 : @ > 2) = 3"),
        ("mapped", "", "[@, b \\in 1..2 |-> @ + b][1, 2] = 3"),
        ("filtered", "", "{@ \\in 1..3 : @ > 1} = 2..3"),
        ("local", "", "LET @(a) == a + x IN @(1) = 1 + x"),
    ] {
        let of_name = |text: &str| for_each_name(|name| text.replace('@', name));
        let definitions = format!("{start}{}", of_name(definition).join("\n"));
        assert_holds(role, &[], &definitions, &of_name(conjunct));
    }
    let left = "EXTENDS Integers\nVARIABLE x\nLen ++ Seq == Len - Seq";
    assert_holds("infix", &[], left, &["3 ++ 1 = 2".into()]);
}

/// Of several modules that give a name, the first one that a module imports counts, a standard
/// one as any other, and the modules it is imported by get that one.
#[test]
fn the_first_module_that_gives_a_name_counts() {
    let modules = [
        ("Own", "Len(s) == <<\"own\", s>>\nEmptyBag == \"own\""),
        ("StandardFirst", "INSTANCE Sequences\nINSTANCE Own"),
        (
            "OwnFirst",
            "INSTANCE Own\nINSTANCE Sequences\nINSTANCE Bags",
        ),
        (
            "Hidden",
            "LOCAL INSTANCE Sequences\nINSTANCE Own\nL == Len(<<7, 8>>)",
        ),
    ];
    let own = "Len(<<7, 8>>) = <<\"own\", <<7, 8>>>>";
    for (name, imports, conjuncts) in [
        (
            "extended",
            "EXTENDS Naturals, StandardFirst\nVARIABLE x",
            ["Len(<<7, 8>>) = 2", "EmptyBag = \"own\""],
        ),
        (
            "instanced",
            "EXTENDS Naturals\nVARIABLE x\nINSTANCE OwnFirst\nINSTANCE Bags",
            [own, "EmptyBag = \"own\""],
        ),
        (
            "hidden",
            "EXTENDS Naturals\nVARIABLE x\nINSTANCE Hidden\nINSTANCE Own",
            ["L = 2", own],
        ),
        (
            "through",
            "EXTENDS Naturals\nVARIABLE x\nI == INSTANCE StandardFirst\nJ == INSTANCE OwnFirst",
            ["I!Len(<<7, 8>>) = 2", "J!EmptyBag = \"own\""],
        ),
    ] {
        let conjuncts = conjuncts.map(str::to_owned);
        assert_holds(&format!("first_{name}"), &modules, imports, &conjuncts);
    }
}

/// A name is bound where the expression or the set beside it has a `LET`, a `CHOOSE` or a
/// quantifier of its own.
#[test]
fn a_name_is_bound_beside_a_let_or_a_choose() {
    let conjuncts = for_each_name(|name| {
        let expressions = [
            format!("{{LET n == {name} * 2 IN n + 1 : {name} \\in {{1, 2}}}} = {{3, 5}}"),
            format!("{{CHOOSE z \\in 1..5 : z = {name} : {name} \\in 1..2}} = {{1, 2}}"),
            format!("{{\\A q \\in 1..2 : q < {name} : {name} \\in 2..3}} = {{TRUE, FALSE}}"),
            format!("{{LET y == 3 IN y + {name} + z : <<{name}, z>> \\in {{<<1, 2>>}}}} = {{6}}"),
            format!("{{w + {name} : w \\in LET Q == 1..2 IN Q, {name} \\in 5..6}} = {{6, 7, 8}}"),
            format!("[w \\in LET Q == 1..2 IN Q, {name} \\in 1..2 |-> w + {name}][1, 2] = 3"),
            format!("\\E w \\in CHOOSE U \\in {{1..2}} : TRUE, {name} \\in 5..6 : w + {name} = 8"),
        ];
        expressions.join("\n  /\\ ")
    });
    assert_holds(
        "beside_let",
        &[],
        "EXTENDS Integers\nVARIABLE x",
        &conjuncts,
    );
}

/// They can be declared as well, as constants, constant operators and variables.
#[test]
fn the_names_can_be_declared() {
    let names = NAMES.join(", ");
    let operators = for_each_name(|name| format!("{name}(_)")).join(", ");
    let start = "EXTENDS Integers\nVARIABLE x\nMine(a) == a + x";
    for (role, declared, value, conjunct) in [
        ("constants", &names, "= 7", "@ = 7"),
        ("operators", &operators, "<- Mine", "@(1) = 1 + x"),
    ] {
        let conjuncts = for_each_name(|name| conjunct.replace('@', name)).join(" /\\ ");
        let definitions = format!("{start}\nCONSTANTS {declared}\nInv == {conjuncts}");
        let values = for_each_name(|name| format!("CONSTANT {name} {value}")).join("\n");
        let cfg = format!("INVARIANT Inv\n{values}");
        assert_exit(role, &[], &definitions, &cfg, 0);
    }
    let module = "VARIABLES x, Seq, Any\nNotEmpty == Seq # <<>>\nInv == Any = {1}";
    let whole = "EXTENDS Integers, Declares\nInit == x = 0\nNext == x' = 1 - x\n\
        First == Init /\\ Seq = <<>> /\\ Any = {1}\n\
        Step == Next /\\ Seq' = <<x>> /\\ Any' = Any\n\
        Changes == [][Seq' # Seq \\/ Any' = {1}]_<<Seq, Any>>\n\
        Spec == First /\\ [][Step]_<<x, Seq, Any>>";
    let cfg = "INVARIANT Inv\nPROPERTY Changes";
    let modules = [("Declares", module)];
    assert_module("variables", &modules, whole, cfg, 0);
}

/// A module that imports a definition of a name uses that one, however many arguments it takes,
/// also through another module; one that does not sees the standard operator.
#[test]
fn an_imported_definition_is_used() {
    let all = |line: &str| for_each_name(|name| line.replace('@', name)).join("\n");
    let defining = all("@(q, r, s, t) == <<q, r, s, t>>");
    let modules = [
        ("Defines", defining.as_str()),
        ("Between", "EXTENDS Defines"),
    ];
    let conjuncts = for_each_name(|name| format!("{name}(1, 2, 3, x) = <<1, 2, 3, x>>"));
    for (role, import) in [
        ("extended", "EXTENDS Integers, Defines\nVARIABLE x"),
        ("extended_twice", "EXTENDS Integers, Between\nVARIABLE x"),
        (
            "instanced",
            "EXTENDS Integers\nVARIABLE x\nINSTANCE Defines",
        ),
    ] {
        assert_holds(role, &modules, import, &conjuncts);
    }
    let named = "EXTENDS Integers, Sequences\nVARIABLE x\nI == INSTANCE Defines";
    let conjuncts = [
        "I!Len(1, 2, 3, x) = <<1, 2, 3, x>>".to_string(),
        "Len(<<1, x>>) = 2".to_string(),
    ];
    assert_holds("named", &modules, named, &conjuncts);
    let counting = "LOCAL INSTANCE Sequences\nCount(s) == Len(s)";
    let own = "EXTENDS Integers, Counts\nVARIABLE x\nLen(a) == a + x";
    let conjuncts = ["Count(<<1, 1>>) = 2".into(), "Len(1) = 1 + x".into()];
    assert_holds("apart", &[("Counts", counting)], own, &conjuncts);
}

/// A nested module sees what the modules around it define, and those do not see its own.
#[test]
fn a_nested_module_has_names_of_its_own() {
    let modules = "EXTENDS Integers\nVARIABLE x\nHead(a) == a + 7\nWith(Len) == Len + 1\n\
        ---- MODULE Counts ----\nEXTENDS Sequences\nCount(s) == Len(s)\n====\n\
        ---- MODULE Bags ----\nEmptyBag == 99\nOuter == Head(1)\n====\n\
        C == INSTANCE Counts\nB == INSTANCE Bags";
    let conjuncts = [
        "C!Count(<<1, x>>) = 2".into(),
        "With(1) = 2".into(),
        "B!EmptyBag = 99".into(),
        "B!Outer = 8".into(),
    ];
    let modules = modules.replace("EXTENDS Sequences", "LOCAL INSTANCE FiniteSets");
    let modules = modules.replace(
        "Count(s) == Len(s)",
        "Count(s) == Cardinality({s, <<2, 2>>})",
    );
    assert_holds("nested", &[], &modules, &conjuncts);
}

/// The definitions that a nested module extends come before those of the modules around it,
/// which come before what it instances (#867, #863).
#[test]
fn a_nested_module_takes_what_it_extends_first() {
    let modules = [
        ("Own", "EXTENDS Integers\nFoo == 1\nG(a) == a + 1"),
        ("Through", "EXTENDS Sequences"),
    ];
    let nested = |around: &str, module: &str| {
        format!(
            "EXTENDS Integers\nVARIABLE x\n{around}\n\
             ---- MODULE Inside ----\n{module}\n====\nI == INSTANCE Inside"
        )
    };
    let around = "Foo == 2\nG == 5\nLen(s) == 300\ns \\o t == 8\nEmptyBag == 4\nUses == Foo + 10";
    let shown = "Shown == <<Foo, G(1), Uses>>";
    for (name, module, seen, beside) in [
        (
            "own",
            format!("EXTENDS Own\n{shown}"),
            "<<1, 2, 12>>",
            "Foo = 2 /\\ G = 5",
        ),
        (
            "instanced",
            "INSTANCE Own\nShown == Foo".into(),
            "2",
            "Foo = 2",
        ),
        (
            "len",
            "EXTENDS Sequences\nShown == Len(<<1, 2>>)".into(),
            "2",
            "Len(<<1>>) = 300",
        ),
        (
            "through",
            "EXTENDS Through\nShown == Len(<<1, 2>>)".into(),
            "2",
            "Len(<<1>>) = 300",
        ),
        (
            "infix",
            "EXTENDS Sequences\nShown == <<3>> \\o <<4>>".into(),
            "<<3, 4>>",
            "(1 \\o 2) = 8",
        ),
        (
            "bag",
            "EXTENDS Bags\nShown == EmptyBag".into(),
            "<<>>",
            "EmptyBag = 4",
        ),
        (
            "deeper",
            "EXTENDS Own\n---- MODULE Deeper ----\nSeen == Foo\n====\n\
             D == INSTANCE Deeper\nShown == <<Foo, D!Seen>>"
                .into(),
            "<<1, 1>>",
            "Foo = 2",
        ),
    ] {
        let conjuncts = [format!("I!Shown = {seen}"), beside.into()];
        let name = format!("extends_first_{name}");
        assert_holds(&name, &modules, &nested(around, &module), &conjuncts);
    }
    let around = "Foo == 2\nLen(s) == 300\nMine == 50\nCount(s) == 50";
    let shown = "EXTENDS Own, Sequences\nShown == <<Foo, Len(<<1, 2>>)>>";
    let root = nested(around, shown);
    for (name, scope, value) in [
        ("plain", "", "<<50, 50, 1, 2>>"),
        ("root", "[Spec] ", "<<50, 50, 1, 2>>"),
    ] {
        let cfg =
            format!("INVARIANT Inv\nCONSTANT Foo <- {scope}Mine\nCONSTANT Len <- {scope}Count");
        let seen = "<<Foo, Len(<<1>>), I!Shown[1], I!Shown[2]>>";
        let definitions = format!("{root}\nInv == {seen} = {value}");
        let name = format!("extends_first_replaced_{name}");
        assert_exit(&name, &modules, &definitions, &cfg, 0);
    }
}

/// A definition around a nested module reads the names of its own module, also when the nested
/// module that uses it extends one with the same name.
#[test]
fn a_definition_around_keeps_its_names_in_a_nested_module() {
    let extended = [(
        "Own",
        "EXTENDS Integers\nc == 1\nf == [n \\in 0..5 |-> 100]\nRECURSIVE Down(_)\n\
         Down(n) == IF n = 0 THEN 1 ELSE Down(n - 1)\na ++ b == a + b",
    )];
    let nested = |around: &str, shown: &str, instance: &str| {
        format!(
            "EXTENDS Integers\nVARIABLE x\n{around}\n---- MODULE Inside ----\nEXTENDS Own\n\
             Shown == {shown}\n====\nI == INSTANCE Inside{instance}"
        )
    };
    for (name, around, shown, conjunct) in [
        (
            "constant",
            "CONSTANT c\nUses(n) == n * c",
            "<<Uses(3), c>>",
            "<<21, 1>>",
        ),
        (
            "function",
            "f[n \\in 0..5] == n * 2\nUses == f[3]",
            "<<Uses, f[3]>>",
            "<<6, 100>>",
        ),
        (
            "recursive",
            "RECURSIVE Down(_)\nDown(n) == IF n = 0 THEN 100 ELSE Down(n - 1)\n\
             Uses(n) == Down(n)",
            "<<Uses(3), Down(1)>>",
            "<<100, 1>>",
        ),
        (
            "infix",
            "a ++ b == a * b\nUses(n) == n ++ 6",
            "<<Uses(3), 3 ++ 6>>",
            "<<18, 9>>",
        ),
        (
            "twice",
            "f[n \\in 0..5] == n * 2\nUses == f[3]\nMore == Uses + 1",
            "<<More, f[3]>>",
            "<<7, 100>>",
        ),
    ] {
        let definitions = format!("{}\nInv == I!Shown = {conjunct}", nested(around, shown, ""));
        let constant = if name == "constant" {
            "CONSTANT c = 7"
        } else {
            ""
        };
        let cfg = format!("INVARIANT Inv\n{constant}");
        assert_exit(&format!("around_{name}"), &extended, &definitions, &cfg, 0);
    }
    let variable = "EXTENDS Integers\nVARIABLES x, c\nSmall == c < 3\nMore == c < 3 /\\ c' = c + 1\n\
                    ---- MODULE Inside ----\nEXTENDS Own\nSafe == Small\nStep == More\n====\n\
                    I == INSTANCE Inside\nInit == x = 0 /\\ c = 0\nNext == I!Step /\\ UNCHANGED x\n\
                    Inv == I!Safe";
    let cfg = "INVARIANT Inv";
    let variable = format!("{variable}\nSpec == Init /\\ [][Next]_<<x, c>>");
    assert_module("around_variable", &extended, &variable, cfg, 12);
}

/// The same when the definition around calls through an instance of that name, or has the name
/// from a module that is imported around.
#[test]
fn a_definition_around_keeps_its_instances_and_imports_in_a_nested_module() {
    let modules = [
        (
            "Own",
            "EXTENDS Integers\nQ(z) == z\nJ == 11\nFoo == 1\nK == INSTANCE Other",
        ),
        ("Other", "Val == 5"),
        ("Value", "EXTENDS Integers\nCONSTANT k\nVal == k + 100"),
        ("Around", "Foo == 7"),
        ("Counts", "Len(a) == 9"),
    ];
    for (name, extends, around, inside, shown, conjunct) in [
        (
            "arguments",
            "Integers",
            "Q(z) == INSTANCE Value WITH k <- z\nUses(z) == Q(z)!Val",
            "Own",
            "<<Uses(3), Q(3)>>",
            "<<103, 3>>",
        ),
        (
            "static",
            "Integers",
            "J == INSTANCE Value WITH k <- 2\nUses(z) == J!Val + z",
            "Own",
            "<<Uses(3), J>>",
            "<<105, 11>>",
        ),
        (
            "both",
            "Integers",
            "K == INSTANCE Value WITH k <- 2\nUses(z) == K!Val + z",
            "Own",
            "<<Uses(3), K!Val>>",
            "<<105, 5>>",
        ),
        (
            "extended",
            "Integers, Around",
            "Uses == Foo * 10",
            "Own",
            "<<Uses, Foo>>",
            "<<70, 1>>",
        ),
        (
            "instanced",
            "Integers",
            "INSTANCE Around\nUses == Foo * 10",
            "Own",
            "<<Uses, Foo>>",
            "<<70, 1>>",
        ),
        (
            "standard",
            "Integers, Counts",
            "Uses == Len(0) * 10",
            "Sequences",
            "<<Uses, Len(<<1>>)>>",
            "<<90, 1>>",
        ),
    ] {
        let definitions = format!(
            "EXTENDS {extends}\nVARIABLE x\n{around}\n---- MODULE Inside ----\nEXTENDS {inside}\n\
             Shown == {shown}\n====\nI == INSTANCE Inside\nInv == I!Shown = {conjunct}"
        );
        assert_exit(
            &format!("import_{name}"),
            &modules,
            &definitions,
            "INVARIANT Inv",
            0,
        );
    }
}

/// A selected part of a definition around, and one that uses a standard operator that the nested
/// module has another definition of, keep their meaning too, at any depth.
#[test]
fn a_selection_of_a_definition_around_keeps_its_meaning_in_a_nested_module() {
    let modules = [
        (
            "Own",
            "EXTENDS Integers\nFoo == 1\nJ == 11\nLen(s) == 300\nf == [n \\in 0..5 |-> 100]\n\
             a ++ b == a + b\na \\o b == 8",
        ),
        ("Around", "Foo == 7"),
    ];
    for (name, extends, around, shown, conjunct) in [
        (
            "argument",
            "Integers",
            "Foo == 2\nUses(n) == <<Foo + n, 0>>",
            "<<Uses(5)!1, Foo>>",
            "<<7, 1>>",
        ),
        (
            "function",
            "Integers",
            "f[n \\in 0..5] == n * 2\nUses == <<f[3], 1>>",
            "<<Uses!1, f[3]>>",
            "<<6, 100>>",
        ),
        (
            "infix",
            "Integers",
            "a ++ b == a * b\nUses == <<3 ++ 6, 1>>",
            "<<Uses!1, 3 ++ 6>>",
            "<<18, 9>>",
        ),
        (
            "label",
            "Integers",
            "Foo == 2\nUses == lab:: Foo + 10",
            "<<Uses!lab, Foo>>",
            "<<12, 1>>",
        ),
        (
            "twice",
            "Integers",
            "Foo == 2\nMore == Foo * 100\nUses == <<More, <<Foo, 4>>>>",
            "<<Uses!1, Uses!2!1, Foo>>",
            "<<200, 2, 1>>",
        ),
        (
            "imported",
            "Integers, Around",
            "Uses == <<Foo, 1>>",
            "<<Uses!1, Foo>>",
            "<<7, 1>>",
        ),
        (
            "instance",
            "Integers",
            "J == INSTANCE Around\nUses == <<J!Foo, 1>>",
            "<<Uses!1, J>>",
            "<<7, 11>>",
        ),
        (
            "standard",
            "Integers, Sequences",
            "Uses == <<Len(<<7>>), 3>>",
            "<<Uses, Uses!1, Len(<<7>>)>>",
            "<<<<1, 3>>, 1, 300>>",
        ),
        (
            "concatenation",
            "Integers, Sequences",
            "Uses == <<1>> \\o <<2>>",
            "<<Uses, 1 \\o 2>>",
            "<<<<1, 2>>, 8>>",
        ),
        (
            "local",
            "Integers",
            "LOCAL INSTANCE Sequences\nUses == Len(<<7>>)",
            "<<Uses, Len(<<7>>)>>",
            "<<1, 300>>",
        ),
    ] {
        let direct = format!(
            "---- MODULE Inside ----\nEXTENDS Own\nShown == {shown}\n====\nI == INSTANCE Inside"
        );
        let deeper = format!(
            "---- MODULE Middle ----\nEXTENDS Own\n---- MODULE Inside ----\nShown == {shown}\n\
             ====\nN == INSTANCE Inside\nShown == N!Shown\n====\nI == INSTANCE Middle"
        );
        for (depth, nested) in [("direct", direct), ("deeper", deeper)] {
            let definitions = format!(
                "EXTENDS {extends}\nVARIABLE x\n{around}\n{nested}\nInv == I!Shown = {conjunct}"
            );
            assert_exit(
                &format!("select_{name}_{depth}"),
                &modules,
                &definitions,
                "INVARIANT Inv",
                0,
            );
        }
    }
}

/// A constant or a variable of the module that a nested one extends comes before a definition
/// around it, so a `WITH` gives its value, and a definition before an instance of that name.
#[test]
fn an_extended_constant_comes_before_a_definition_around() {
    let modules = [
        ("Constant", "CONSTANT c"),
        ("Variable", "VARIABLE c"),
        ("Value", "V == 1\nc == 9"),
        ("Instance", "c == INSTANCE Value"),
    ];
    for (name, around, extended, shown, instance) in [
        (
            "constant",
            "c == 3",
            "Constant",
            "c",
            "I == INSTANCE Inside WITH c <- 9",
        ),
        (
            "variable",
            "c == 3",
            "Variable",
            "c",
            "I == INSTANCE Inside WITH c <- 9",
        ),
        (
            "parameter",
            "c == 3",
            "Constant",
            "c",
            "P(q) == INSTANCE Inside WITH c <- q\nInv == P(9)!Shown = 9",
        ),
        (
            "instance",
            "c == 3",
            "Instance",
            "c!V + 8",
            "I == INSTANCE Inside",
        ),
        (
            "definition",
            "c == INSTANCE Value",
            "Value",
            "c",
            "I == INSTANCE Inside",
        ),
    ] {
        let invariant = match name {
            "parameter" => "",
            _ => "\nInv == I!Shown = 9",
        };
        let definitions = format!(
            "EXTENDS Integers\nVARIABLE x\n{around}\n---- MODULE Inside ----\n\
             EXTENDS Integers, {extended}\nShown == {shown}\n====\n{instance}{invariant}"
        );
        let name = format!("extended_before_{name}");
        assert_exit(&name, &modules, &definitions, "INVARIANT Inv", 0);
    }
}

/// Of the modules around a nested one, the innermost comes first with all that it has: its own
/// definitions, then what it extends, then what it instances. A module that extends a standard
/// module keeps its operator where the cfg replaces another definition of the name.
#[test]
fn the_innermost_module_around_comes_first() {
    let modules = [
        ("Own", "Foo == 1\ns \\o t == 101\na ++ b == 102"),
        ("Counting", "Cardinality(S) == 5"),
        ("Extending", "EXTENDS Bags\nSeen == EmptyBag"),
        ("Holding", "Pair == <<1, 2>>"),
    ];
    let start = "EXTENDS Integers\nVARIABLE x";
    for (name, body, conjunct) in [
        (
            "extended_between",
            "Foo == 2\n---- MODULE Middle ----\nEXTENDS Own\n\
             ---- MODULE Inner ----\nShown == Foo\n====\nJ == INSTANCE Inner\nMid == J!Shown\n====\n\
             I == INSTANCE Middle",
            "I!Mid = 1",
        ),
        (
            "selection_extended_between",
            "Pair == <<4, 7>>\n---- MODULE Middle ----\nEXTENDS Holding\n\
             ---- MODULE Inner ----\nShown == Pair!1\n====\nJ == INSTANCE Inner\nMid == J!Shown\n====\n\
             I == INSTANCE Middle",
            "I!Mid = 1",
        ),
        (
            "infix_extended_twice",
            "s \\o t == 5\n---- MODULE Middle ----\nEXTENDS Sequences\n\
             ---- MODULE Inner ----\nEXTENDS Own\nShown == <<1>> \\o <<2>>\n====\n\
             J == INSTANCE Inner\nMid == <<J!Shown, <<1>> \\o <<2>>>>\n====\n\
             I == INSTANCE Middle",
            "I!Mid = <<101, <<1, 2>>>>",
        ),
        (
            "standard_between",
            "LOCAL INSTANCE Counting\n---- MODULE Middle ----\nEXTENDS FiniteSets\n\
             ---- MODULE Inner ----\nEXTENDS Counting\nShown == Cardinality({1})\n====\n\
             J == INSTANCE Inner\nMid == J!Shown\n====\nI == INSTANCE Middle",
            "I!Mid = 5",
        ),
        (
            "infix_beside_local_instance",
            "a ++ b == 5\nLOCAL INSTANCE Own\n---- MODULE Inner ----\nShown == 1 ++ 2\n====\n\
             LOCAL INSTANCE Inner",
            "Shown = 5",
        ),
        (
            "name_beside_local_instance",
            "Foo == 5\nLOCAL INSTANCE Own\n---- MODULE Inner ----\nShown == Foo\n====\n\
             LOCAL INSTANCE Inner",
            "Shown = 5",
        ),
    ] {
        let name = format!("innermost_{name}");
        let definitions = format!("{start}\n{body}\nInv == {conjunct}");
        assert_exit(&name, &modules, &definitions, "INVARIANT Inv", 0);
    }
    let replaced = format!(
        "{start}\nRep == 77\n---- MODULE Middle ----\nEmptyBag == 105\n\
         ---- MODULE Inner ----\nEXTENDS Bags\nShown == EmptyBag\n====\n\
         J == INSTANCE Inner\nMid == <<J!Shown, EmptyBag>>\n====\nLOCAL INSTANCE Middle\n\
         Inv == <<Mid, EmptyBag>> = <<<<<<>>, 77>>, 77>>"
    );
    let cfg = "INVARIANT Inv\nCONSTANT EmptyBag <- [Spec] Rep";
    assert_exit("innermost_replaced", &[], &replaced, cfg, 0);
}

/// A standard module that another one uses is a module of the specification, which the cfg can
/// name in a scoped replacement (#869).
#[test]
fn a_scoped_replacement_names_a_module_that_a_standard_one_uses() {
    let start = "VARIABLE x\nFew == {888}\nMine(s) == 77";
    for (extended, module, replaced, expected) in [
        ("Integers", "Naturals", "Nat <- [Naturals] Few", 0),
        ("Reals", "Naturals", "Nat <- [Naturals] Few", 0),
        (
            "Bags, Integers",
            "Sequences",
            "Len <- [Sequences] Mine",
            151,
        ),
        ("TLC, Integers", "Sequences", "Len <- [Sequences] Mine", 0),
        (
            "FiniteSets, Integers",
            "Sequences",
            "Len <- [Sequences] Mine",
            0,
        ),
    ] {
        let seen = match module {
            "Naturals" => "5 \\notin Nat",
            _ => "5 \\in Nat",
        };
        let definitions = format!("EXTENDS {extended}\n{start}\nInv == {seen}");
        let cfg = format!("INVARIANT Inv\nCONSTANT {replaced}");
        let name = format!("used_by_{}", extended.replace(", ", "_"));
        assert_exit(&name, &[], &definitions, &cfg, expected);
    }
}

/// `I!Op` is an operator of the standard module that `I` is an instance of, or that its module
/// imports (#822, #318, #683).
#[test]
fn an_instance_shows_the_standard_operators() {
    let start = "EXTENDS Integers\nVARIABLE x\nBig(a) == a > 1\nLess(a, b) == a < b\n\
        Q == INSTANCE Sequences\nF == INSTANCE FiniteSets\nG == INSTANCE Bags\nT == INSTANCE TLC\n\
        Z == INSTANCE Integers\nN == INSTANCE Naturals\nU == INSTANCE Uses";
    let conjuncts = [
        "Q!Len(<<1, x>>) = 2",
        "Q!Head(<<1, x>>) = 1",
        "Q!Tail(<<1, x>>) = <<x>>",
        "Q!Append(<<1>>, x) = <<1, x>>",
        "Q!SubSeq(<<1, 2, 3>>, 2, 3) = <<2, 3>>",
        "Q!SelectSeq(<<1, 2>>, Big) = <<2>>",
        "<<x>> \\in Q!Seq({0, 1})",
        "F!Cardinality({1, 2, x}) = 3 - x",
        "F!IsFiniteSet({x})",
        "G!BagToSet(G!SetToBag({1, 2})) = {1, 2}",
        "G!BagCardinality(G!EmptyBag) = 0",
        "G!CopiesIn(1, G!SetToBag({1})) = 1",
        "T!SortSeq(<<2, 1>>, Less) = <<1, 2>>",
        "T!ToString(1) = \"1\"",
        "T!TLCSet(1, x)",
        "T!TLCGet(1) = x",
        "x \\in N!Nat",
        "-1 \\notin N!Nat",
        "-1 \\in Z!Int",
        "U!Len(<<x>>) = 1",
        "LET L == INSTANCE Sequences IN L!Len(<<x>>) = 1",
    ]
    .map(String::from);
    let modules = [("Uses", "EXTENDS Sequences")];
    assert_holds("standard", &modules, start, &conjuncts);
}

/// `Q!Len` in a module applies the `Q` that this module declares or imports, whatever `Q` the
/// modules around it declare, and `M!Q!Len` that of the module of `M`.
#[test]
fn a_standard_instance_belongs_to_its_module() {
    let modules = [
        ("Other", "Len(s) == 42\na \\o b == 99\nCardinality(s) == 42"),
        ("Base", "Q == INSTANCE Sequences\nF == INSTANCE FiniteSets"),
        (
            "Direct",
            "EXTENDS Integers\nQ == INSTANCE Sequences\nF == INSTANCE FiniteSets\n\
             Short(s) == Q!Len(s) < 3\nCat == Q!\\o(<<1>>, <<2>>)\nSize == F!Cardinality({7})\n\
             InLet == LET L == INSTANCE Sequences IN L!Len(<<7>>)",
        ),
        (
            "Imports",
            "EXTENDS Base\nOne == Q!Len(<<7>>)\nSize == F!Cardinality({7})",
        ),
        ("Unnamed", "R == INSTANCE Sequences\nTwo == R!Len(<<7, 8>>)"),
        (
            "Takes",
            "EXTENDS Integers\nCONSTANT k\nQ == INSTANCE Sequences\nMore == Q!Len(<<7>>) + k",
        ),
    ];
    let start = "EXTENDS Integers\nVARIABLE x\nQ == INSTANCE Other\nF == INSTANCE Other\n\
        D == INSTANCE Direct\nI == INSTANCE Imports\nINSTANCE Unnamed\nP(k) == INSTANCE Takes";
    let conjuncts = [
        "D!Short(<<1, x>>)",
        "~D!Short(<<1, 1, x>>)",
        "D!Cat = <<1, 2>>",
        "D!Size = 1",
        "D!InLet = 1",
        "D!Q!Len(<<x>>) = 1",
        "D!Q!\\o(<<1>>, <<x>>) = <<1, x>>",
        "D!F!Cardinality({x}) = 1",
        "I!One = 1",
        "I!Size = 1",
        "Two = 2",
        "R!Len(<<x>>) = 1",
        "P(x)!More = 1 + x",
        "Q!Len(<<x>>) = 42",
        "LET K == INSTANCE FiniteSets IN K!Cardinality({x}) = 1",
    ]
    .map(String::from);
    assert_holds("own_instance", &modules, start, &conjuncts);
}

/// `C == T!RandomElement(S)` is one value, as `C == RandomElement(S)` is.
#[test]
fn a_random_constant_through_an_instance_is_one_value() {
    let start = "EXTENDS Integers\nVARIABLE x\nT == INSTANCE TLC\n\
        C == T!RandomElement(1..1000000)";
    assert_holds("random", &[], start, &["C = C".into()]);
}

/// An operator of TLC that a module applies through its instance is there when the
/// specification extends that module.
#[test]
fn an_extended_module_applies_an_operator_of_tlc() {
    let modules = [
        ("Base", "T == INSTANCE TLC"),
        ("Direct", "S == INSTANCE TLC\nText == S!ToString(1)"),
        ("Imports", "EXTENDS Base\nSame == T!ToString(2)"),
    ];
    let start = "EXTENDS Integers, Direct, Imports\nVARIABLE x";
    let conjuncts = ["Text = \"1\"".into(), "Same = \"2\"".into()];
    assert_holds("extended_tlc", &modules, start, &conjuncts);
}

/// A nested module sees only what is defined above it, so its own `EXTENDS` gives it the
/// standard operator that a later definition of the module around it has the name of.
#[test]
fn a_later_definition_does_not_reach_a_nested_module() {
    let start = "EXTENDS Integers\nVARIABLE x\n\
        ---- MODULE Outer ----\n---- MODULE Inner ----\nEXTENDS Sequences\n\
        Short(s) == Len(s) < 3\n====\n\
        I == INSTANCE Inner\nLen(s) == 0\nBoth(s) == <<Len(s), I!Short(s)>>\n====\n\
        O == INSTANCE Outer";
    let conjuncts = [
        "O!Both(<<x>>) = <<0, TRUE>>".into(),
        "O!Both(<<x, x, x>>) = <<0, FALSE>>".into(),
    ];
    assert_holds("later", &[], start, &conjuncts);
}

/// A name can be a parameter or a bound name above the `INSTANCE` that brings in the standard
/// operator, and is that operator below.
#[test]
fn a_name_is_the_operator_after_its_instance() {
    let start = "EXTENDS Integers\nVARIABLE x\nMore(Len) == Len + 1\n\
        Sum(Head) == LET Tail == x IN Head + Tail\nLOCAL INSTANCE Sequences";
    let conjuncts = [
        "More(1) = 2",
        "Sum(4) = 4 + x",
        "Len(<<1, x>>) = 2",
        "Head(<<x, 2>>) = x",
        "Tail(<<1, x>>) = <<x>>",
    ]
    .map(String::from);
    assert_holds("below", &[], start, &conjuncts);
}

/// The `INSTANCE` can be of a module that brings the standard one in, and the name can be a
/// parameter of an infix operator.
#[test]
fn a_name_is_the_operator_after_an_instance_of_an_importing_module() {
    let modules = [
        ("Extending", "EXTENDS Sequences"),
        ("Instancing", "INSTANCE Sequences"),
    ];
    let conjuncts = ["More(1) = 2", "(1 ++ 2) = 3", "Len(<<1, x>>) = 2"].map(String::from);
    for (role, module) in [
        ("extending", "Extending"),
        ("instancing", "Instancing"),
        ("standard", "Sequences"),
    ] {
        let start = format!(
            "EXTENDS Integers\nVARIABLE x\nMore(Len) == Len + 1\na ++ Len == a + Len\n\
             INSTANCE {module}"
        );
        assert_holds(&format!("below_{role}"), &modules, &start, &conjuncts);
    }
}

/// A module can have the name of a standard operator.
#[test]
fn a_module_can_have_such_a_name() {
    let modules = [
        ("Len", "EXTENDS Integers\nMore(a) == a + 10"),
        ("Head", "EXTENDS Integers\nLess(a) == a - 10"),
    ];
    let start = "EXTENDS Integers, Len\nVARIABLE x\nINSTANCE Head\nT == INSTANCE Len";
    let conjuncts = ["More(x) = x + 10", "Less(x) = x - 10", "T!More(1) = 11"].map(String::from);
    assert_holds("module", &modules, start, &conjuncts);
}

/// An instance takes a constant with the name of a standard operator from the `WITH`, or the
/// operator itself where the `WITH` leaves it out.
#[test]
fn a_constant_of_such_a_name_is_substituted() {
    let modules = [("Takes", "CONSTANT Len(_)\nTaken == Len(<<1, 2>>)")];
    let start = "EXTENDS Integers, Sequences\nVARIABLE x\nOf(s) == s[1] + x\n\
        I == INSTANCE Takes\nJ == INSTANCE Takes WITH Len <- Of";
    let conjuncts = ["I!Taken = 2".into(), "J!Taken = 1 + x".into()];
    assert_holds("substituted", &modules, start, &conjuncts);
}

/// The cfg replaces the specification's own definition.
#[test]
fn the_cfg_replaces_an_own_definition() {
    let definitions =
        "EXTENDS Integers\nVARIABLE x\nLen(a) == a + x\nMine(a) == a + 50\nInv == Len(1) = 51";
    assert_exit("kept", &[], definitions, "INVARIANT Inv", 12);
    let cfg = "INVARIANT Inv\nCONSTANT Len <- Mine";
    assert_exit("replaced", &[], definitions, cfg, 0);
}

/// The subscript of an action or a fairness formula can be an operator of an instance with
/// arguments (#856).
#[test]
fn a_subscript_can_name_an_instance_with_arguments() {
    let modules = [("Pairs", "CONSTANT c\nVARIABLE v\nPair == <<v, c>>")];
    let start =
        "EXTENDS Integers\nVARIABLE x\nI(c) == INSTANCE Pairs WITH v <- x\nWith(a) == <<x, a>>";
    for (role, property, expected) in [
        ("action", "[][x' = 1 - x]_I(1)!Pair", 0),
        ("wrong_action", "[][x' = x]_I(1)!Pair", 13),
        ("no_change", "[][FALSE]_I(1)!Pair", 13),
        ("joined", "[][x' = 1 - x]_I(1)!Pair /\\ TRUE", 0),
        ("fairness", "WF_I(1)!Pair(x' = 1 - x /\\ x = 5)", 0),
        ("unfair", "WF_I(1)!Pair(x' = 1 - x)", 13),
        ("operator", "WF_With(1)(x' = 1 - x)", 13),
    ] {
        let definitions = format!("{start}\nProp == {property}");
        let name = format!("subscript_{role}");
        assert_exit(&name, &modules, &definitions, "PROPERTY Prop", expected);
    }
}

/// A replacement in the cfg that is scoped to a module changes the operator that an instance of
/// a standard module shows too, and one that is not leaves it, as in TLC.
#[test]
fn a_scoped_replacement_reaches_an_instance() {
    let start = "EXTENDS Integers, Sequences\nVARIABLE x\nQ == INSTANCE Sequences\n\
        N == INSTANCE Naturals\nMine(s) == 50\nFew == 0..3";
    let conjuncts = "Q!Len(<<x>>) = @len /\\ (5 \\in N!Nat) = @nat";
    let filled = |len: &str, nat: &str| {
        let conjuncts = conjuncts.replace("@len", len);
        format!("{start}\nInv == {}", conjuncts.replace("@nat", nat))
    };
    let scoped = "INVARIANT Inv\nCONSTANT Len <- [Sequences] Mine\n\
        CONSTANT Nat <- [Naturals] Few";
    let replaced = filled("50", "FALSE");
    assert_exit("scoped", &[], &replaced, scoped, 0);
    let plain = "INVARIANT Inv\nCONSTANT Len <- Mine\nCONSTANT Nat <- Few";
    assert_exit("plain", &[], &filled("1", "TRUE"), plain, 0);
}

/// A scoped replacement changes the definition of the module it names, so a module sees it
/// when that definition is the first that it imports.
#[test]
fn a_scoped_replacement_changes_the_definition_it_names() {
    let own = [("Own", "Len(s) == 101\nNat == {101}")];
    let between = [
        own[0],
        ("Between", "EXTENDS Sequences, Naturals\nINSTANCE Own"),
    ];
    let len =
        |head: &str, value: &str| format!("{head}\nMine(s) == 888\nInv == Len(<<1, 2>>) = {value}");
    let scope = |module: &str| format!("INVARIANT Inv\nCONSTANT Len <- [{module}] Mine");
    let extended = "EXTENDS Integers, Sequences, Own\nVARIABLE x";
    let instanced = "EXTENDS Integers, Sequences\nVARIABLE x\nINSTANCE Own";
    let through = "EXTENDS Integers, Between\nVARIABLE x";
    let own_first = "EXTENDS Integers, Own, Sequences\nVARIABLE x";
    for (name, modules, head, module, value) in [
        ("first_extended", &own[..], extended, "Sequences", "888"),
        ("later_extended", &own, extended, "Own", "2"),
        ("first_beside_instance", &own, instanced, "Sequences", "888"),
        ("later_instance", &own, instanced, "Own", "2"),
        ("first_through", &between, through, "Sequences", "888"),
        ("later_through", &between, through, "Own", "2"),
        ("own_first", &own, own_first, "Own", "888"),
        ("own_first_kept", &own, own_first, "Sequences", "101"),
    ] {
        assert_exit(name, modules, &len(head, value), &scope(module), 0);
    }
    for (name, module, value) in [("nat", "Naturals", "FALSE"), ("own_nat", "Own", "TRUE")] {
        let cfg = format!("INVARIANT Inv\nCONSTANT Nat <- [{module}] Few");
        let head = "EXTENDS Naturals\nVARIABLE x\nINSTANCE Own\nFew == 0..3";
        let definitions = format!("{head}\nInv == (7 \\in Nat) = {value}");
        assert_exit(name, &own, &definitions, &cfg, 0);
    }
}

/// A constant or a variable that an instance leaves out is the operator of its name where the
/// `INSTANCE` is written, also when the cfg replaces that operator.
#[test]
fn an_instance_takes_the_operator_for_a_name_it_leaves_out() {
    let constant = ("Given", "CONSTANT EmptyBag\nShown == EmptyBag");
    let variable = ("Given", "VARIABLE EmptyBag\nShown == EmptyBag");
    let middle = (
        "Middle",
        "EXTENDS Bags\nI == INSTANCE Given\nMid == I!Shown",
    );
    let start = "EXTENDS Integers, Bags\nVARIABLE x\nMine == 888";
    let replaced = "INVARIANT Inv\nCONSTANT EmptyBag <- Mine";
    for (kind, given) in [("constant", constant), ("variable", variable)] {
        for (form, instance) in [
            ("named", "I == INSTANCE Given\nInv == I!Shown = @"),
            ("unnamed", "INSTANCE Given\nInv == Shown = @"),
        ] {
            let filled = |value: &str| format!("{start}\n{}", instance.replace('@', value));
            let name = format!("left_out_{kind}_{form}");
            assert_exit(&name, &[given], &filled("SetToBag({})"), "INVARIANT Inv", 0);
            let name = format!("{name}_replaced");
            assert_exit(&name, &[given], &filled("888"), replaced, 0);
        }
        let through = format!("{start}\nM == INSTANCE Middle\nInv == M!Mid = SetToBag({{}})");
        let name = format!("left_out_{kind}_between");
        assert_exit(&name, &[given, middle], &through, "INVARIANT Inv", 0);
    }
}

/// A scenario step means the specification's definition of the name, and applies its instances.
#[test]
fn a_scenario_uses_the_own_definition() {
    let dir = std::env::temp_dir().join("tla_standard_names_scenario");
    std::fs::create_dir_all(&dir).unwrap();
    let text = format!(
        "---- MODULE Spec ----\nEXTENDS Integers\nVARIABLE x\nLen(a) == a + x\n\
         T == INSTANCE TLC\n{BEHAVIOR}\n====\n"
    );
    std::fs::write(dir.join("Spec.tla"), text).unwrap();
    let run = |step: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_tla"))
            .args(["Spec.tla", "--scenario", step])
            .current_dir(&dir)
            .output()
            .unwrap();
        let text = [output.stdout, output.stderr].concat();
        (
            output.status.success(),
            String::from_utf8_lossy(&text).into_owned(),
        )
    };
    let steps = [
        ("Len(5) = 5", true),
        ("Len(5) = 6", false),
        ("T!ToString(x) = \"0\"", true),
        ("T!ToString(x) = \"1\"", false),
    ];
    let results = steps.map(|(step, _)| run(&format!("step: {step}")));
    let _ = std::fs::remove_dir_all(&dir);
    for ((step, expected), (holds, output)) in steps.into_iter().zip(results) {
        assert_eq!(holds, expected, "{step}: {output}");
    }
}

/// A variable or constant that a nested module and the one around it have from the same module
/// is replaced by the `WITH` of an instance also in the definitions around that the nested
/// module uses, when these keep a name of their own.
#[test]
fn a_with_replaces_a_shared_name_in_a_definition_around() {
    let modules = [("Own", "Len(s) == 1"), ("Shared", "CONSTANT c")];
    let instance = "I == INSTANCE Inside WITH c <- 50";
    for (name, around, shown, instance, expected) in [
        ("value", "Bar == <<c, LEN>>", "Bar", instance, "<<50, 3>>"),
        (
            "selected",
            "Bar == <<<<c, LEN>>, 1>>",
            "<<Bar!1, Bar!1!1>>",
            instance,
            "<<<<50, 3>>, 50>>",
        ),
        (
            "operator",
            "Bar(p) == <<c, p, LEN>>",
            "Bar(c)",
            instance,
            "<<50, 50, 3>>",
        ),
        (
            "through_others",
            "G(p) == c + p\nH(p) == G(p) + G(c) + LEN\nBar == H(1)",
            "Bar",
            instance,
            "154",
        ),
        (
            "bound_name",
            "Bar(p) == {<<c, p, q, LEN>> : q \\in {c}}",
            "Bar(c)",
            "P(q) == INSTANCE Inside WITH c <- q + 1\nI == INSTANCE Inside",
            "{<<7, 7, 7, 3>>} /\\ P(49)!Shown = {<<50, 50, 50, 3>>}",
        ),
        (
            "unused_recursive",
            "RECURSIVE Rec(_)\nRec(n) == IF n = 0 THEN c + LEN ELSE Rec(n - 1)\nBar == <<c, LEN>>",
            "Bar",
            instance,
            "<<50, 3>>",
        ),
    ] {
        let around = around.replace("LEN", "Len(<<1, 1, 1>>)");
        let definitions = format!(
            "EXTENDS Integers, Sequences, Shared\nVARIABLE x\n{around}\n\
             ---- MODULE Inside ----\nEXTENDS Shared, Own\nShown == {shown}\n====\n{instance}\n\
             Inv == I!Shown = {expected}"
        );
        let name = format!("shared_{name}");
        let cfg = "INVARIANT Inv\nCONSTANT c = 7";
        assert_exit(&name, &modules, &definitions, cfg, 0);
    }
}

/// A `WITH` for a constant of the nested module leaves a definition around alone that uses
/// another definition of that name.
#[test]
fn a_with_leaves_another_definition_of_the_name_around() {
    let modules = [("Value", "c == 1"), ("Constant", "CONSTANT c")];
    let definitions = "EXTENDS Integers, Value\nVARIABLE x\nBar == c\nMore(p) == Bar + c + p\n\
         ---- MODULE Inside ----\nEXTENDS Constant\nShown == <<c, Bar, More(c)>>\n====\n\
         I == INSTANCE Inside WITH c <- 9\nInv == I!Shown = <<9, 1, 11>>";
    assert_exit("other_constant", &modules, definitions, "INVARIANT Inv", 0);
}

/// The `WITH` of an instance reaches such a definition whatever it is made of and however the
/// nested module is reached, as in TLC.
#[test]
fn a_with_reaches_a_definition_around_every_way() {
    let inside = "---- MODULE Inside ----\nEXTENDS Shared, Own\nShown == Bar\n====";
    let pair = "Bar == <<y, Len(<<1, 1, 1>>)>>";
    let within = format!("EXTENDS Integers, Sequences, Shared\n{pair}\n{inside}");
    let modules = [
        ("Own", "Len(s) == 1"),
        ("Shared", "VARIABLE y\nQ == y"),
        ("M", within.as_str()),
    ];
    let direct = "I == INSTANCE Inside WITH y <- x + 50";
    let around = |bar: &str| format!("{bar}\n{inside}\n{direct}");
    let between = |middle: &str| format!("{pair}\n{middle}\nI == INSTANCE Mid WITH y <- x + 50");
    let sibling = format!(
        "{inside}\n---- MODULE Mid ----\nEXTENDS Shared\nJ == INSTANCE Inside\nShown == J!Shown\n===="
    );
    let deeper = "---- MODULE Mid ----\nEXTENDS Shared\n---- MODULE Deep ----\nEXTENDS Own\n\
                  Part == Bar\n====\nJ == INSTANCE Deep\nShown == J!Part\n====";
    let both = "---- MODULE Mid ----\nEXTENDS Shared, Own\n---- MODULE Deep ----\nEXTENDS Shared\n\
                Part == Bar\n====\nJ == INSTANCE Deep WITH y <- y\nShown == J!Part\n====";
    let renamed = "I == INSTANCE Inside WITH y <- x";
    for (name, extends, body, expected) in [
        (
            "enabled",
            "Shared",
            around("Bar == ENABLED (y' = y + Len(<<1, 1, 1>>) /\\ x' = x)")
                .replace(direct, renamed),
            "TRUE",
        ),
        (
            "enabled_value",
            "Shared",
            around("Bar == ENABLED (y' = y + Len(<<1, 1, 1>>) /\\ x' = x)"),
            "TRUE",
        ),
        (
            "shared_definition",
            "Shared",
            around("Bar == <<Q, y, Len(<<1, 1, 1>>)>>"),
            "<<x + 50, x + 50, 3>>",
        ),
        ("sibling", "Shared", between(&sibling), "<<x + 50, 3>>"),
        ("deeper", "Shared", between(deeper), "<<x + 50, 3>>"),
        ("both", "Shared", between(both), "<<x + 50, 3>>"),
        ("extended", "M", direct.to_owned(), "<<x + 50, 3>>"),
    ] {
        let root = format!(
            "EXTENDS Integers, Sequences, {extends}\nVARIABLE x\n{body}\nInit == x = 0 /\\ y = 3\n\
             Next == x < 2 /\\ x' = x + 1 /\\ y' = y + x\nSpec == Init /\\ [][Next]_<<x, y>>\n\
             Inv == I!Shown = {expected}"
        );
        let name = format!("every_way_{name}");
        assert_module(&name, &modules, &root, "INVARIANT Inv", 0);
    }
}

/// `Nat` and `Int` in an instanced module are the sets that this module imports, whatever the
/// root has under the name (#778).
#[test]
fn an_instance_has_the_number_sets_it_imports() {
    let user = "EXTENDS Integers\nCONSTANT c\nIn(n) == n \\in Nat /\\ -n \\in Int /\\ c \\in Nat";
    for (name, root, cfg) in [
        ("without", "", ""),
        ("defined", "Nat == {3}\nInt == {3}\n", ""),
        (
            "declared",
            "CONSTANTS Nat, Int\n",
            "CONSTANTS Nat = {3} Int = {3}",
        ),
    ] {
        for (kind, instance, call) in [
            ("named", "I == INSTANCE User WITH c <- 5", "I!In(7)"),
            ("given", "I(k) == INSTANCE User WITH c <- k", "I(5)!In(7)"),
        ] {
            let bound = "\\A Nat, Int \\in {{7}} : Nat = Int";
            let bound = if root.is_empty() { bound } else { "TRUE" };
            let root = format!("VARIABLE x\n{root}{instance}\n{STILL}\nInv == {call} /\\ {bound}");
            let name = format!("sets_{name}_{kind}");
            assert_module(
                &name,
                &[("User", user)],
                &root,
                &format!("{cfg}\nINVARIANT Inv"),
                0,
            );
        }
    }
}

/// A standard operator without parameters can be the subscript of an action or a fairness formula,
/// and has the meaning there that it has elsewhere in the module.
#[test]
fn a_standard_operator_can_be_a_subscript() {
    let through = [(
        "User",
        "EXTENDS Naturals\nD == [][FALSE]_Nat /\\ WF_Nat(TRUE)",
    )];
    for (name, modules, unit, cfg, code) in [
        (
            "action",
            &[] as &[_],
            "EXTENDS Naturals\nD == [][FALSE]_Nat",
            "PROPERTY D",
            0,
        ),
        (
            "fairness",
            &[],
            "EXTENDS Integers\nD == WF_Int(TRUE) /\\ SF_Nat(TRUE)",
            "PROPERTY D",
            0,
        ),
        (
            "bag",
            &[],
            "EXTENDS Bags\nD == [][FALSE]_EmptyBag /\\ WF_EmptyBag(TRUE)",
            "PROPERTY D",
            0,
        ),
        (
            "through_instance",
            &through,
            "I == INSTANCE User\nD == I!D",
            "PROPERTY D",
            0,
        ),
        (
            "own",
            &[],
            "VARIABLE y\nNat == y\nD == WF_Nat(y' = ~y)",
            "PROPERTY D",
            13,
        ),
        (
            "replaced",
            &[],
            "EXTENDS Naturals\nFew == {1}\nD == [][FALSE]_Nat",
            "PROPERTY D\nCONSTANT Nat <- Few",
            0,
        ),
        (
            "selected",
            &[],
            "EXTENDS Naturals, Bags\nE == WF_Nat(x' = 1)\nF == TRUE /\\ SF_EmptyBag((x' = 1))\n\
             ASSUME 3 \\in E!1 /\\ F!2!1 = EmptyBag\nD == [][~E!2 /\\ ~F!2!2]_x",
            "PROPERTY D",
            0,
        ),
        (
            "selected_after_space",
            &[],
            "EXTENDS Naturals\nPair(a) == <<a, x>>\nE == WF_ Pair(1)(x' = 1)\n\
             G == WF_ x(x' = 1)\nD == [][~E!2 /\\ ~G!2]_x",
            "PROPERTY D",
            0,
        ),
        ("unimported", &[], "Unused == WF_Nat(TRUE)", "", 150),
        (
            "primed",
            &[],
            "EXTENDS Naturals\nD == WF_Nat'(TRUE)",
            "PROPERTY D",
            150,
        ),
        (
            "applied",
            &[],
            "EXTENDS Bags\nD == [][FALSE]_EmptyBag[1]",
            "PROPERTY D",
            150,
        ),
        (
            "field",
            &[],
            "EXTENDS Bags\nD == WF_EmptyBag.f(TRUE)",
            "PROPERTY D",
            150,
        ),
    ] {
        let step = match unit.contains("VARIABLE y") {
            true => {
                "Init == x = 0 /\\ y = TRUE\nNext == UNCHANGED <<x, y>>\n\
                 Spec == Init /\\ [][Next]_<<x, y>>"
            }
            false => STILL,
        };
        let root = match unit
            .strip_prefix("EXTENDS")
            .and_then(|rest| rest.split_once('\n'))
        {
            Some((imports, rest)) => format!("EXTENDS{imports}\nVARIABLE x\n{rest}\n{step}"),
            None => format!("VARIABLE x\n{unit}\n{step}"),
        };
        let name = format!("standard_subscript_{name}");
        assert_module(&name, modules, &root, cfg, code);
    }
}

/// The first module imported that has `Nat` gives it, and a constant `Nat` is not the set that a
/// named instance of `Naturals` has (#868).
#[test]
fn the_natural_numbers_do_not_replace_an_own_meaning() {
    let modules = [
        ("Own", "Nat == {203}"),
        ("Standard", "EXTENDS Naturals"),
        ("Later", "EXTENDS Integers, Own\nIsSet == 5 \\in Nat"),
    ];
    for (name, root, cfg) in [
        (
            "first",
            "INSTANCE Own\nINSTANCE Standard\nInv == 5 \\notin Nat",
            "",
        ),
        (
            "second",
            "INSTANCE Standard\nINSTANCE Own\nInv == 5 \\in Nat",
            "",
        ),
        (
            "through_integers",
            "EXTENDS Integers, Own\nInv == 5 \\in Nat",
            "",
        ),
        (
            "in_module",
            "EXTENDS Later\nInv == IsSet /\\ 5 \\in Nat",
            "",
        ),
        (
            "constant",
            "CONSTANT Nat\nN == INSTANCE Naturals\nInv == 5 \\notin Nat /\\ 5 \\in N!Nat",
            "CONSTANT Nat = {703}",
        ),
    ] {
        let (imports, root) = match root.split_once('\n') {
            Some((imports, rest)) if imports.starts_with("EXTENDS") => (imports, rest),
            _ => ("", root),
        };
        let root = format!("{imports}\nVARIABLE x\n{root}\n{STILL}");
        let cfg = format!("{cfg}\nINVARIANT Inv");
        assert_module(&format!("own_set_{name}"), &modules, &root, &cfg, 0);
    }
}

/// `Nat` and `Int` are unknown without an import, also in a definition that nothing uses.
#[test]
fn the_number_sets_have_to_be_imported() {
    for (name, imports, used, expected) in [
        ("none", "", "Nat", 150),
        ("naturals", "EXTENDS Naturals", "Int", 150),
        ("sequences", "EXTENDS Sequences", "Nat", 150),
        ("named", "N == INSTANCE Naturals", "Nat", 150),
        ("integers", "EXTENDS Integers", "Nat", 0),
        ("through", "INSTANCE Standard", "Nat", 0),
        ("selected", "N == INSTANCE Naturals", "N!Nat", 0),
        ("local", "EXTENDS Hiding", "Nat", 150),
        (
            "nested",
            "EXTENDS Sequences\n---- MODULE Inner ----\nSet == Nat\n====",
            "1",
            150,
        ),
        (
            "around_nested",
            "EXTENDS Naturals\n---- MODULE Inner ----\nSet == Nat\n====",
            "Nat",
            0,
        ),
        (
            "in_instance",
            "EXTENDS Naturals\nI == INSTANCE Without",
            "Nat",
            150,
        ),
    ] {
        let root = format!("{imports}\nVARIABLE x\nUnused == {used}\n{STILL}");
        let modules = [
            ("Standard", "EXTENDS Naturals"),
            ("Without", "Set == Nat"),
            ("Hiding", "LOCAL INSTANCE Naturals"),
        ];
        assert_module(&format!("imported_{name}"), &modules, &root, "", expected);
    }
}

/// A module nested in one that the root extends has the names of the module around it as that one
/// means them, whatever the root or a module between the two calls by the same name.
#[test]
fn a_nested_module_keeps_the_meaning_around_when_the_root_differs() {
    let around = |import: &str, bar: &str, own: &str| {
        format!(
            "EXTENDS Integers\nLOCAL INSTANCE {import}\nBar == {bar}\n\
             ---- MODULE Inside ----\nEXTENDS {own}\nShown == Bar\n===="
        )
    };
    let one = around("One", "Foo", "One");
    let two = around("Two", "Foo", "One");
    let counting = around("FiniteSets", "Cardinality({1, 2})", "Counting");
    let direct = "I == INSTANCE Inside";
    let between = "---- MODULE Oth ----\nLOCAL INSTANCE Inside\nBoth == <<Shown, Bar>>\n====\n\
                   I == INSTANCE Oth";
    let deeper = "Bar == Foo\n---- MODULE Inside ----\nEXTENDS One\nShown == Bar\n====\n\
                  ---- MODULE Oth ----\n---- MODULE Deep ----\nEXTENDS One\n\
                  J == INSTANCE Inside\nPart == J!Shown\n====\nK == INSTANCE Deep\n\
                  Shown == K!Part\n====\nI == INSTANCE Oth";
    let own_name = format!("Foo == 5\n{direct}");
    let own_standard = format!("Cardinality(s) == 55\n{direct}");
    for (name, module, extends, body, expected) in [
        ("own", &one, "M", own_name.as_str(), "I!Shown = 1"),
        ("standard", &counting, "M", &own_standard, "I!Shown = 2"),
        ("extended", &two, "One, M", direct, "I!Shown = 2"),
        ("between", &two, "M", between, "I!Both = <<2, 2>>"),
        ("deeper", &two, "Two", deeper, "I!Shown = 2"),
    ] {
        let modules = [
            ("One", "Foo == 1"),
            ("Two", "Foo == 2"),
            ("Counting", "Cardinality(s) == 9"),
            ("M", module.as_str()),
        ];
        let definitions =
            format!("EXTENDS Integers, {extends}\nVARIABLE x\n{body}\nInv == {expected}");
        let name = format!("meaning_around_{name}");
        assert_exit(&name, &modules, &definitions, "INVARIANT Inv", 0);
    }
}

/// A module can have `Nat` or `Int` from another module of the specification, whatever that one
/// means by it, without importing the standard one.
#[test]
fn another_module_gives_the_name_of_a_number_set() {
    let holder = "V == Nat = {2}";
    for (name, given, holder, cfg) in [
        (
            "defined",
            "Nat == {2}",
            format!("EXTENDS Given\n{holder}"),
            "",
        ),
        (
            "instanced",
            "Nat == {2}",
            format!("LOCAL INSTANCE Given\n{holder}"),
            "",
        ),
        (
            "declared",
            "CONSTANT Nat",
            format!("EXTENDS Given\n{holder}"),
            "CONSTANT Nat = {2}",
        ),
        (
            "operator",
            "Int(a) == a",
            "EXTENDS Given\nV == Int(TRUE)".into(),
            "",
        ),
        (
            "theorem",
            "THEOREM Nat == 1 = 1",
            "EXTENDS Given\nV == Nat".into(),
            "",
        ),
        (
            "assumption",
            "ASSUME Int == 1 = 1",
            "EXTENDS Given\nV == Int".into(),
            "",
        ),
    ] {
        let root = format!("EXTENDS Holder\nVARIABLE x\n{STILL}\nInv == V");
        let modules = [("Given", given), ("Holder", holder.as_str())];
        let cfg = format!("{cfg}\nINVARIANT Inv");
        assert_module(&format!("given_{name}"), &modules, &root, &cfg, 0);
    }
}

/// A label, an assumption of a theorem and a step of a proof can use the name of a standard
/// operator that the module does not import.
#[test]
fn a_label_or_an_assumed_name_needs_no_import() {
    for (name, unit) in [
        ("label", "D == Nat :: (1 = 1)\nInv == D!Nat /\\ D"),
        (
            "label_of_operator",
            "D == Len :: (1 = 1)\nInv == D!Len /\\ D",
        ),
        (
            "label_with_parameter",
            "D == \\A i \\in {1} : Nat(i) :: i = 1\nInv == D!Nat(1)",
        ),
        (
            "assumed",
            "THEOREM ASSUME NEW Nat, NEW STATE Int PROVE Nat = Nat\nInv == TRUE",
        ),
        (
            "taken",
            "THEOREM TRUE\n<1>1. TAKE Nat, Int \\in {1}\n<1>q. QED OBVIOUS\nInv == TRUE",
        ),
        (
            "taken_without_set",
            "THEOREM TRUE\n<1>1. TAKE Nat, Int\n<1>q. QED OBVIOUS\nInv == TRUE",
        ),
        (
            "assumed_kind",
            "THEOREM ASSUME STATE Nat, ACTION Int PROVE TRUE\nInv == TRUE",
        ),
        (
            "temporal_quantifiers",
            "P == \\EE Nat : TRUE\nQ == \\AA Int : TRUE\nInv == TRUE",
        ),
    ] {
        let root = format!("VARIABLE x\n{STILL}\n{unit}");
        assert_module(&format!("unit_{name}"), &[], &root, "INVARIANT Inv", 0);
    }
}
