//! The names of the standard modules' operators (`Len`, `Cardinality`, `TLCGet`, ...): a module
//! can give one a meaning of its own, and `I!Len` is the operator of the module that `I` is an
//! instance of.

use std::process::Command;

/// Every name that the lexer reads as a keyword.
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
    let extending = "EXTENDS Integers, Declares\n\
        First == Init /\\ Seq = <<>> /\\ Any = {1}\n\
        Step == Next /\\ Seq' = <<x>> /\\ Any' = Any\n\
        Changes == [][Seq' # Seq \\/ Any' = {1}]_<<Seq, Any>>\n\
        Whole == First /\\ [][Step]_<<x, Seq, Any>>";
    let cfg = "INVARIANT Inv\nPROPERTY Changes";
    let modules = [("Declares", module)];
    let whole = format!("{extending}\nInit == x = 0\nNext == x' = 1 - x\nSpec == Whole");
    assert_module("variables", &modules, &whole, cfg, 0);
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
    let modules = modules.replace("Count(s) == Len(s)", "Count(s) == Cardinality({s, 0})");
    assert_holds("nested", &[], &modules, &conjuncts);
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

/// A scenario step means the specification's definition of the name.
#[test]
fn a_scenario_uses_the_own_definition() {
    let dir = std::env::temp_dir().join("tla_standard_names_scenario");
    std::fs::create_dir_all(&dir).unwrap();
    let text = format!(
        "---- MODULE Spec ----\nEXTENDS Integers\nVARIABLE x\nLen(a) == a + x\n{BEHAVIOR}\n====\n"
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
    let (holds, fails) = (run("step: Len(5) = 5"), run("step: Len(5) = 6"));
    let _ = std::fs::remove_dir_all(&dir);
    assert!(holds.0, "{}", holds.1);
    assert!(!fails.0, "{}", fails.1);
}
