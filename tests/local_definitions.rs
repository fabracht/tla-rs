use std::process::Command;

const BEHAVIOR: &str = "INIT Init\nNEXT Next\nINVARIANT Unstepped\nCHECK_DEADLOCK FALSE\n";
const VIOLATED: i32 = 12;

/// The exit code and the output of `tla` with `engine` for the module `name`, whose text
/// is `root` between its header and its end, among the modules `others` of `(name, text)`.
fn run(
    name: &str,
    engine: &str,
    root: &str,
    others: &[(&str, &str)],
    cfg: &str,
    arguments: &[&str],
) -> (Option<i32>, String) {
    let dir = std::env::temp_dir().join(format!("tla_local_definitions_{name}_{engine}"));
    std::fs::create_dir_all(&dir).unwrap();
    for (module, text) in others.iter().chain(&[(name, root)]) {
        std::fs::write(
            dir.join(format!("{module}.tla")),
            format!("---- MODULE {module} ----\n{text}\n====\n"),
        )
        .unwrap();
    }
    std::fs::write(dir.join(format!("{name}.cfg")), cfg).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg(format!("{name}.tla"))
        .args(arguments)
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

/// `declarations` with a behavior whose one step sets `x` to `value`, after which the
/// invariant of [`BEHAVIOR`] is violated, so that the output shows it.
fn stepping_to(declarations: &str, value: &str) -> String {
    format!(
        "{declarations}\nVARIABLES x, t\nInit == x = 0 /\\ t = 0\n\
         Next == t = 0 /\\ t' = 1 /\\ x' = {value}\nUnstepped == t = 0"
    )
}

/// `value` is `expected`, with the `directive` in the cfg.
fn assert_value(
    name: &str,
    declarations: &str,
    value: &str,
    others: &[(&str, &str)],
    directive: &str,
    expected: &str,
) {
    let root = stepping_to(declarations, value);
    let cfg = format!("{BEHAVIOR}{directive}\n");
    for engine in ["walker", "inference"] {
        let (code, output) = run(name, engine, &root, others, &cfg, &[]);
        assert_eq!(code, Some(VIOLATED), "{name} {engine}\n{output}");
        let shown = format!("  x = {expected}  (was: 0)");
        assert!(output.contains(&shown), "{name} {engine}\n{output}");
        assert!(!output.contains('$'), "{name} {engine}\n{output}");
    }
}

/// The use of a hidden name in `value` is the error `message`.
fn assert_unknown(
    name: &str,
    declarations: &str,
    value: &str,
    others: &[(&str, &str)],
    message: &str,
) {
    let root = stepping_to(declarations, value);
    for engine in ["walker", "inference"] {
        let (code, output) = run(name, engine, &root, others, BEHAVIOR, &[]);
        let is_refused = ["Unknown operator", "operator "]
            .iter()
            .any(|start| message.starts_with(start));
        let expected = if is_refused { 150 } else { 75 };
        assert_eq!(code, Some(expected), "{name} {engine}\n{output}");
        assert!(output.contains(message), "{name} {engine}\n{output}");
        assert!(!output.contains('$'), "{name} {engine}\n{output}");
    }
}

/// A `LOCAL` definition of an extended module, of a standard one (`TLCExt`) too, is
/// unknown to the module extending it, as SANY reports it, whichever way it is written
/// (#579).
#[test]
fn a_local_definition_is_unknown_to_the_module_extending_it() {
    let hiding = [(
        "Hiding",
        "EXTENDS Naturals\nLOCAL Value == 7\nLOCAL Op(a) == a\nLOCAL f[a \\in 0..3] == a\n\
         LOCAL a ## b == a + b\nLOCAL I == INSTANCE HidingInner\nShown == Value + I!D",
    )];
    let inner = [("HidingInner", "D == 1"), hiding[0]];
    let extends = "EXTENDS Naturals, Hiding";
    assert_value("HiddenShown", extends, "Shown", &inner, "", "8");
    for (name, value, message) in [
        ("HiddenValue", "Value", "Unknown operator `Value`"),
        ("HiddenOp", "Op(1)", "Unknown operator `Op`"),
        ("HiddenFunction", "f[1]", "Unknown operator `f`"),
        ("HiddenInfix", "1 ## 2", "Unknown operator `##`"),
        ("HiddenInstance", "I!D", "Unknown operator `I`"),
    ] {
        assert_unknown(name, extends, value, &inner, message);
    }
    let message = "Unknown operator `Unsupported`";
    assert_unknown(
        "HiddenStandard",
        "EXTENDS TLCExt",
        "Unsupported(\"a\")",
        &[],
        message,
    );
}

/// `I!D` does not name a `LOCAL` definition or instance of the module of `I`, nor what
/// that module sees through a `LOCAL INSTANCE`; its own definitions and the `WITH` of its
/// instances use them (TLC: 234, 6245 and 1) (#579).
#[test]
fn a_named_instance_does_not_show_local_definitions() {
    let others = [
        ("ShownLeaf", "D == 1"),
        ("ShownConstant", "CONSTANT c\nR == c"),
        (
            "ShownMiddle",
            "EXTENDS Naturals\nLOCAL Own == 2\nLOCAL INSTANCE ShownLeaf\n\
             LOCAL J == INSTANCE ShownLeaf\nE == J!D + Own + D",
        ),
        (
            "ShownWith",
            "EXTENDS Naturals\nLOCAL D(a) == 4\nLOCAL a ## b == a + b\n\
             LOCAL f[a \\in 0..3] == a\n\
             J == INSTANCE ShownConstant WITH c <- D(1) + 10 * (1 ## 2) + 100 * f[2]",
        ),
        (
            "ShownParameter",
            "EXTENDS Naturals\nCONSTANT z\nLOCAL D(a) == 4 + z\nLOCAL a ## b == a + b + z\n\
             LOCAL f[a \\in 0..3] == a\n\
             J == INSTANCE ShownConstant WITH c <- D(1) + 10 * (1 ## 2) + 100 * f[2]\n\
             LOCAL K == INSTANCE ShownConstant WITH c <- D(2)\nQ == K!R",
        ),
    ];
    let instance = "I == INSTANCE ShownMiddle";
    assert_value("ShownInside", instance, "I!E", &others, "", "4");
    let not_shown = |operator: &str| format!("operator {operator} not found in instance I");
    for (name, value, message) in [
        ("NotShownOwn", "I!Own", not_shown("Own")),
        ("NotShownImported", "I!D", not_shown("D")),
        (
            "NotShownPath",
            "I!J!D",
            "instance I!J not found".to_string(),
        ),
    ] {
        assert_unknown(name, instance, value, &others, &message);
        let in_let = format!("LET {instance} IN {value}");
        assert_unknown(&format!("{name}Let"), "", &in_let, &others, &message);
    }
    let instance = "I == INSTANCE ShownWith";
    assert_value("ShownInWith", instance, "I!J!R", &others, "", "234");
    let instance = "EXTENDS Naturals\nI(z) == INSTANCE ShownParameter";
    let value = "I(1)!J!R + 1000 * I(2)!Q";
    assert_value("ShownInParameter", instance, value, &others, "", "6245");
}

/// No cfg directive names a `LOCAL` definition of an extended module, as in TLC (#626).
#[test]
fn a_cfg_directive_does_not_name_a_local_definition_of_an_extended_module() {
    let root = "EXTENDS Naturals, DirectiveModule\nCONSTANT N\nInit == x = 0\n\
                Next == x < 3 /\\ x' = x + 1";
    let others = [(
        "DirectiveModule",
        "EXTENDS Naturals\nVARIABLE x\nLOCAL H == x < 9\nK == H",
    )];
    for directive in [
        "INIT H\nNEXT Next",
        "INIT Init\nNEXT H",
        "SPECIFICATION H",
        "INIT Init\nNEXT Next\nINVARIANT H",
        "INIT Init\nNEXT Next\nPROPERTY H",
        "INIT Init\nNEXT Next\nCONSTRAINT H",
        "INIT Init\nNEXT Next\nACTION_CONSTRAINT H",
        "INIT Init\nNEXT Next\nVIEW H",
        "INIT Init\nNEXT Next\nPOSTCONDITION H",
        "INIT Init\nNEXT Next\nSYMMETRY H",
    ] {
        let cfg = format!("CONSTANT N = 1\n{directive}\n");
        let (_, output) = run("Directive", "walker", root, &others, &cfg, &[]);
        let message = "definition 'H' not found in spec";
        assert!(output.contains(message), "{directive}\n{output}");
    }
    for (substitution, message) in [
        ("N <- H", "substitution 'N <- H': no definition 'H'"),
        (
            "N = 1\nH <- Init",
            "'H' is neither a CONSTANT nor an operator",
        ),
    ] {
        let cfg = format!("CONSTANT {substitution}\nINIT Init\nNEXT Next\n");
        let (code, output) = run("Directive", "walker", root, &others, &cfg, &[]);
        assert_eq!(code, Some(151), "{substitution}\n{output}");
        assert!(output.contains(message), "{substitution}\n{output}");
    }
}

/// A `LOCAL` infix operator of a module that is extended or instanced is the one that
/// module uses, also where the root defines the symbol (TLC: 3 and 122) (#735).
#[test]
fn a_local_infix_operator_is_not_replaced_by_the_one_of_the_root() {
    let others = [(
        "InfixModule",
        "EXTENDS Integers\nLOCAL a ## b == a + b\nLOCAL a $$ b == a * b\n\
         LOCAL Apply(Op(_, _)) == Op(2, 1)\nF(b) == b ## 1\nG == Apply(##) + 10 * Apply($$)",
    )];
    let own = "a ## b == a * 10 + b\na $$ b == 100";
    for (name, import) in [
        ("InfixExtended", "EXTENDS InfixModule"),
        ("InfixInstanced", "EXTENDS Integers\nINSTANCE InfixModule"),
    ] {
        let declarations = format!("{import}\n{own}");
        assert_value(name, &declarations, "F(2)", &others, "", "3");
        let value = "G + 4 + (0 ## 5) + (1 $$ 1) - 10";
        assert_value(
            &format!("{name}Passed"),
            &declarations,
            value,
            &others,
            "",
            "122",
        );
    }
}

/// A `LOCAL` function, or `LOCAL` instance, of an extended module is the one that module
/// uses, also where the root defines the name (TLC: 2 and 51) (#745).
#[test]
fn a_local_function_or_instance_is_not_replaced_by_the_definition_of_the_root() {
    let others = [
        (
            "FunctionModule",
            "EXTENDS Integers\nLOCAL f[b \\in 0..3] == b\ng(a) == f[a]",
        ),
        ("InstancedOne", "D == 1"),
        ("InstancedFive", "D == 5"),
        (
            "InstanceModule",
            "LOCAL I == INSTANCE InstancedOne\nE == I!D",
        ),
    ];
    let declarations = "EXTENDS Integers, FunctionModule\nf == g(2)";
    assert_value("FunctionRoot", declarations, "f", &others, "", "2");
    let declarations = "EXTENDS Integers, InstanceModule\nI == INSTANCE InstancedFive";
    let value = "E + 10 * I!D";
    assert_value("InstanceRoot", declarations, value, &others, "", "51");
}

/// The cfg gives a constant of the root its value also when a module it extends has a
/// `LOCAL` definition of that name, which keeps its own (TLC: 73) (#747, #626).
#[test]
fn a_constant_named_like_a_local_definition_can_be_substituted() {
    let others = [
        ("ConstantModule", "EXTENDS Naturals\nLOCAL c == 7\ng == c"),
        (
            "OperatorModule",
            "EXTENDS Naturals\nLOCAL c(a) == a + 6\ng == c(1)",
        ),
    ];
    let declarations = "EXTENDS ConstantModule\nCONSTANT c\nSub == 3";
    let value = "c + 10 * g";
    for (name, directive) in [
        ("ConstantReplaced", "CONSTANT c <- Sub"),
        ("ConstantAssigned", "CONSTANT c = 3"),
    ] {
        assert_value(name, declarations, value, &others, directive, "73");
    }
    let declarations = "EXTENDS OperatorModule\nCONSTANT c(_)\nSub(a) == a + 2";
    let value = "c(1) + 10 * g";
    let directive = "CONSTANT c <- Sub";
    assert_value(
        "OperatorReplaced",
        declarations,
        value,
        &others,
        directive,
        "73",
    );
}

/// `H <- Sub` replaces the definition of `H` that the root sees and leaves a `LOCAL` one
/// alone (TLC: 525), and `Sub` is the definition the root sees also in a module that has
/// another of that name, `LOCAL` (TLC: 595) or, instanced, its own (TLC: 595).
#[test]
fn a_substitution_replaces_the_definition_the_root_sees_by_the_one_it_sees() {
    let others = [
        ("SeenPublic", "H(a) == 1\nPA == H(0)"),
        ("SeenLocal", "LOCAL H(a) == 2\nPM == H(0)"),
        (
            "TargetLocal",
            "EXTENDS Naturals\nH(a) == 1\nLOCAL Sub(a) == 9\nPM == H(1) + 10 * Sub(1)",
        ),
        (
            "TargetPublic",
            "EXTENDS Naturals\nH(a) == 1\nSub(a) == 9\nPM == H(1) + 10 * Sub(1)",
        ),
    ];
    let own = "Sub(a) == 5";
    let extends = format!("EXTENDS SeenPublic, SeenLocal, Naturals\n{own}");
    let value = "PA + 10 * PM + 100 * H(1)";
    assert_value(
        "SeenOther",
        &extends,
        value,
        &others,
        "CONSTANT H <- Sub",
        "525",
    );
    for (name, import) in [
        ("TargetExtended", "EXTENDS TargetLocal"),
        ("TargetInstanced", "EXTENDS Naturals\nINSTANCE TargetLocal"),
    ] {
        let declarations = format!("{import}\n{own}");
        let value = "PM + 100 * H(1)";
        assert_value(
            name,
            &declarations,
            value,
            &others,
            "CONSTANT H <- Sub",
            "595",
        );
    }
    let named = format!("EXTENDS Naturals\nI == INSTANCE TargetPublic\n{own}");
    let value = "I!PM + 100 * I!H(1)";
    let directive = "CONSTANT H <- [TargetPublic] Sub";
    assert_value("TargetNamed", &named, value, &others, directive, "595");
}

/// A module nested in another uses the `LOCAL` definitions around it, whatever the root
/// defines (TLC: 1234).
#[test]
fn a_nested_module_uses_the_local_definitions_around_it() {
    let others = [(
        "NestedAround",
        "EXTENDS Naturals\nLOCAL a ## b == a + b\nLOCAL Op(a) == a * 10\n\
         LOCAL f[a \\in 0..9] == a * 100\nLOCAL v == [a \\in {1} |-> 1000]\n\
         ---- MODULE NestedInside ----\nAll(a) == (a ## 3) + Op(3) + f[2] + v[1]\n====\n\
         LOCAL INSTANCE NestedInside\nI == INSTANCE NestedInside\nOut == All(1)",
    )];
    let declarations = "EXTENDS NestedAround\na ## b == 0\nOp(a) == 0\nf == [a \\in 0..9 |-> 0]\n\
                        v == [a \\in {1} |-> 0]";
    assert_value("NestedRoot", declarations, "Out", &others, "", "1234");
    assert_value("NestedNamed", declarations, "I!All(1)", &others, "", "1234");
}

/// Modules that share one they extend each keep their own `LOCAL` definition of a name
/// that the shared one and the root have too (TLC: 4132112).
#[test]
fn modules_that_share_another_keep_their_own_local_definitions() {
    let others = [
        (
            "SharedBase",
            "EXTENDS Naturals\nLOCAL H[a \\in 0..3] == a\nBase == H[1]",
        ),
        (
            "SharedLeft",
            "EXTENDS SharedBase\nLOCAL H[a \\in 0..3] == 2 * a\nLeft == H[1] + 10 * Base",
        ),
        (
            "SharedRight",
            "EXTENDS SharedBase\nLOCAL H[a \\in 0..3] == 3 * a\nRight == H[1] + 10 * Base",
        ),
    ];
    let declarations = "EXTENDS SharedLeft, SharedRight\nLOCAL H[a \\in 0..3] == 4 * a";
    let value = "Left + 1000 * (Right - 1) + 100 * Base + 1000000 * H[1] + 100000 + 20000";
    assert_value("SharedRoot", declarations, value, &others, "", "4132112");
}

/// An `INSTANCE` without a `WITH` for a constant takes the definition of that name its
/// module sees, `LOCAL` or through a `LOCAL INSTANCE`, whatever the root or a module
/// extended with it names so (TLC: the values given).
#[test]
fn an_implicit_substitution_takes_the_local_definition_of_its_module() {
    let instanced = [
        ("ImplicitValue", "EXTENDS Naturals\nCONSTANT p\nz == p + 1"),
        (
            "ImplicitOperator",
            "EXTENDS Naturals\nCONSTANT p(_)\nz == p(1) + 1",
        ),
        (
            "ImplicitParameter",
            "EXTENDS Naturals\nCONSTANTS p, k\nz == p + 1 + k",
        ),
        (
            "ImplicitInfix",
            "EXTENDS Naturals\nCONSTANT _##_\nz == 5 ## 2",
        ),
        ("ImplicitSource", "p == 3"),
        (
            "ImplicitInfixSource",
            "LOCAL INSTANCE Naturals\na ## b == a * 10 + b",
        ),
        ("ImplicitConstant", "CONSTANT p\nSeen == p"),
    ];
    let value = "LOCAL p == 3";
    let source = "LOCAL INSTANCE ImplicitSource";
    let operator = "LOCAL p(a) == a + 2";
    let infix = "LOCAL a ## b == a * 10 + b";
    for (name, local, uses, expected) in [
        ("Named", value, "I == INSTANCE ImplicitValue\nr == I!z", "4"),
        (
            "NamedLocal",
            value,
            "LOCAL I == INSTANCE ImplicitValue\nr == I!z",
            "4",
        ),
        ("Unnamed", value, "INSTANCE ImplicitValue\nr == z", "4"),
        (
            "InLet",
            value,
            "r == LET I == INSTANCE ImplicitValue IN I!z",
            "4",
        ),
        (
            "Parameter",
            value,
            "I(k) == INSTANCE ImplicitParameter\nr == I(5)!z",
            "9",
        ),
        (
            "Operator",
            operator,
            "I == INSTANCE ImplicitOperator\nr == I!z",
            "4",
        ),
        (
            "Infix",
            infix,
            "I == INSTANCE ImplicitInfix\nr == I!z",
            "52",
        ),
        (
            "InfixUnnamed",
            infix,
            "INSTANCE ImplicitInfix\nr == z",
            "52",
        ),
        (
            "Source",
            source,
            "I == INSTANCE ImplicitValue\nr == I!z",
            "4",
        ),
        (
            "SourceUnnamed",
            source,
            "INSTANCE ImplicitValue\nr == z",
            "4",
        ),
        (
            "SourceInfix",
            "LOCAL INSTANCE ImplicitInfixSource",
            "INSTANCE ImplicitInfix\nr == z",
            "52",
        ),
    ] {
        let module = format!("EXTENDS Naturals\n{local}\n{uses}");
        let others = [&instanced[..], &[("ImplicitModule", module.as_str())]].concat();
        for (suffix, declarations, directive) in [
            ("", "EXTENDS ImplicitModule", ""),
            ("Defined", "EXTENDS ImplicitModule\np == 100", ""),
            (
                "Declared",
                "EXTENDS ImplicitConstant, ImplicitModule",
                "CONSTANT p = 50",
            ),
        ] {
            let name = format!("Taking{name}{suffix}");
            assert_value(&name, declarations, "r", &others, directive, expected);
        }
    }
}

/// The `WITH` of an `INSTANCE`, with a name or without, uses the `LOCAL` definitions of the module that
/// writes it, and those it sees through an earlier `LOCAL INSTANCE`, whatever the root names
/// so (TLC: the values given).
#[test]
fn a_with_uses_the_local_definitions_of_its_module() {
    let value = "EXTENDS Naturals\nCONSTANT p\nz == p + 1";
    let operator = "EXTENDS Naturals\nCONSTANT p(_)\nz == p(3)";
    let infix = "EXTENDS Naturals\nCONSTANT _%%_\nz == 5 %% 2";
    let source = "EXTENDS Naturals\nCONSTANT k\nwv == 9\na ## b == a * b";
    let cases = [
        (
            "Function",
            value,
            "LOCAL q[a \\in 0..5] == a * 2",
            "p <- q[5]",
            11,
        ),
        ("Infix", value, "LOCAL a ## b == a * b", "p <- (5 ## 2)", 11),
        ("Passed", operator, "LOCAL q(a) == a * 2", "p <- q", 6),
        (
            "PassedInfix",
            infix,
            "LOCAL a ## b == a * b",
            "%% <- ##",
            10,
        ),
        (
            "Instance",
            value,
            "LOCAL J == INSTANCE W WITH k <- 0",
            "p <- J!wv",
            10,
        ),
        (
            "Through",
            value,
            "LOCAL INSTANCE W WITH k <- 0",
            "p <- (5 ## 2)",
            11,
        ),
    ];
    let shadow = "J == INSTANCE Other\nq[a \\in 0..5] == 70\na ## b == 80";
    for (case, instanced, local, with, expected) in cases {
        for (kind, definitions) in [
            ("Unnamed", format!("INSTANCE Y WITH {with}\ng == z")),
            ("Named", format!("I == INSTANCE Y WITH {with}\ng == I!z")),
            (
                "Let",
                format!("g == LET I == INSTANCE Y WITH {with} IN I!z"),
            ),
        ] {
            let module = format!("EXTENDS Naturals\n{local}\n{definitions}");
            let modules = [
                ("Y", instanced),
                ("W", source),
                ("Other", "wv == 60"),
                ("A", &module),
            ];
            for (root, definitions) in [("Alone", ""), ("Shadowed", shadow)] {
                assert_value(
                    &format!("With{case}{kind}{root}"),
                    &format!("EXTENDS Naturals, A\n{definitions}"),
                    "g",
                    &modules,
                    "",
                    &expected.to_string(),
                );
            }
        }
    }
}

/// A variable an instance leaves out is the `LOCAL` state function of its module, also
/// under a prime, `ENABLED` and fairness (TLC: 4 states, no error).
#[test]
fn a_refinement_takes_a_local_definition_for_a_variable() {
    let others = [
        (
            "RefinedAbstract",
            "EXTENDS Naturals\nVARIABLE v\nInit == v = 0\nNext == v' = 1 - v\n\
             Spec == Init /\\ [][Next]_v /\\ WF_v(Next)",
        ),
        (
            "RefinedModule",
            "EXTENDS Naturals\nVARIABLE x\nLOCAL v == x % 2\nAbs == INSTANCE RefinedAbstract\n\
             Start == x = 0\nStep == x' = (x + 1) % 4\n\
             Behavior == Start /\\ [][Step]_x /\\ WF_x(Step)\nRefined == Abs!Spec",
        ),
    ];
    let cfg = "SPECIFICATION Behavior\nPROPERTY Refined\n";
    for root in ["EXTENDS RefinedModule", "EXTENDS RefinedModule\nv == 0"] {
        for engine in ["walker", "inference"] {
            let (code, output) = run("Refining", engine, root, &others, cfg, &[]);
            assert_eq!(code, Some(0), "{root} {engine}\n{output}");
            assert!(output.contains("4"), "{root} {engine}\n{output}");
        }
    }
}

/// A `LOCAL` definition stays private when a `RECURSIVE` declares it, where SANY exports
/// it (TLC: 24 for the use of `Fact` here).
#[test]
fn a_local_recursive_definition_is_private() {
    let others = [(
        "RecursiveModule",
        "EXTENDS Naturals\nRECURSIVE Fact(_)\n\
         LOCAL Fact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)\nSix == Fact(3)",
    )];
    let extends = "EXTENDS RecursiveModule";
    assert_unknown(
        "RecursiveHidden",
        extends,
        "Fact(4)",
        &others,
        "Unknown operator `Fact`",
    );
    let own = "EXTENDS RecursiveModule\nFact(n) == 7";
    let value = "<<Six, Fact(4)>>";
    assert_value("RecursiveOwn", own, value, &others, "", "<<6, 7>>");
}

/// A step through a `LOCAL` instance is named by the instance and its action, as through
/// one that is not `LOCAL`, in the trace, in the exports and in a scenario.
#[test]
fn a_step_through_a_local_instance_is_named_as_written() {
    let others = [
        (
            "ChannelModule",
            "EXTENDS Naturals\nVARIABLE q\nSend == q < 5 /\\ q' = q + 1\n\
             LOCAL Reset == q = 5 /\\ q' = 0\nStep == Send \\/ Reset",
        ),
        (
            "ChannelUser",
            "EXTENDS Naturals\nVARIABLE v\nLOCAL Ch == INSTANCE ChannelModule WITH q <- v\n\
             LOCAL Of(q) == INSTANCE ChannelModule\nInit == v = 0\n\
             Direct == Ch!Step \\/ (v = 9 /\\ v' = 1)\n\
             Applied == Of(v)!Step \\/ (v = 9 /\\ v' = 1)\nLow == v < 5",
        ),
    ];
    for (next, instance) in [("Direct", "Ch"), ("Applied", "Of")] {
        let cfg = format!("INIT Init\nNEXT {next}\nINVARIANT Low\n");
        let named = |arguments: &[&str]| {
            let root = "EXTENDS ChannelUser";
            let name = format!("Channel{next}");
            run(&name, "walker", root, &others, &cfg, arguments)
        };
        for arguments in [
            &[] as &[&str],
            &["--json"],
            &["--export-dot", "/dev/stdout", "--dot-mode", "full"],
            &["--trace-json", "/dev/stdout"],
        ] {
            let (code, output) = named(arguments);
            assert_eq!(code, Some(VIOLATED), "{next} {arguments:?}\n{output}");
            let label = format!("{instance}.Send");
            let shown = output.matches(&label).count();
            assert!(shown >= 5, "{next} {arguments:?}\n{output}");
            assert!(!output.contains('$'), "{next} {arguments:?}\n{output}");
        }
        let steps = format!("action: {instance}.Send\n").repeat(5);
        let scenario = format!("{steps}action: {instance}.Reset");
        let (code, output) = named(&["--scenario", &scenario]);
        assert_eq!(code, Some(0), "{next}\n{output}");
        let completed = "Scenario completed successfully";
        assert!(output.contains(completed), "{next}\n{output}");
    }
}

/// A step of a `LOCAL` action shows the action by the name its module writes, and an
/// error does not suggest a hidden name.
#[test]
fn a_local_definition_is_shown_as_written() {
    let others = [(
        "WrittenModule",
        "EXTENDS Naturals\nVARIABLE x\nLOCAL Jump(n) == x < 5 /\\ x' = x + n\n\
         LOCAL Climb == x > 5 /\\ x' = 0\nStep == Jump(2) \\/ Climb\nInit == x = 0\nLow == x < 4",
    )];
    let root = "EXTENDS WrittenModule\nJump == 1";
    let cfg = "INIT Init\nNEXT Step\nINVARIANT Low\nCHECK_DEADLOCK FALSE\n";
    for engine in ["walker", "inference"] {
        for arguments in [&[] as &[&str], &["--json"]] {
            let (code, output) = run("Written", engine, root, &others, cfg, arguments);
            assert_eq!(code, Some(VIOLATED), "{engine}\n{output}");
            assert!(output.contains("Jump"), "{engine}\n{output}");
            assert!(!output.contains('$'), "{engine}\n{output}");
        }
    }
    let root = "EXTENDS WrittenModule\nNext == Climp";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let (_, output) = run("Suggested", "walker", root, &others, cfg, &[]);
    assert!(output.contains("Unknown operator `Climp`"), "{output}");
    assert!(!output.contains("Climb"), "{output}");
}
