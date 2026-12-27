use std::process::Command;

const ROOT: &str = "---- MODULE Root ----\nEXTENDS Naturals, TLC\nCONSTANTS N, K\nVARIABLE x\n\
    Base == 1\nX == 5\nD == 2\nInit == x = 0\nNext == UNCHANGED x\n\
    Shown == PrintT(<<\"shown\", Base, X, 3 \\in N, K>>)\n====\n";

/// The exit code and the output of `tla` for [`ROOT`] with `constants` in its cfg.
fn run(name: &str, constants: &[&str], arguments: &[&str]) -> (Option<i32>, String) {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("cfg_{name}"));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Root.tla"), ROOT).unwrap();
    let directives: String = constants
        .iter()
        .map(|constant| format!("CONSTANT {constant}\n"))
        .collect();
    let behavior = "INIT Init\nNEXT Next\nINVARIANT Shown\n";
    std::fs::write(dir.join("Root.cfg"), format!("{directives}{behavior}")).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg("Root.tla")
        .args(arguments)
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

/// Whether `output` has the tuple that [`ROOT`] prints, with `values`, in any letter case.
fn shows(output: &str, values: &str) -> bool {
    let printed = format!("<<\"shown\", {values}>>").to_lowercase();
    output.to_lowercase().contains(&printed)
}

/// A name on the right of one `<-` and on the left of another is TLC's error, in either
/// order of the lines, also when the two form a cycle (#332).
#[test]
fn a_chain_of_substitutions_is_an_error() {
    for (name, first, second, target) in [
        ("chain", "Base <- X", "X <- D", "X"),
        ("chain_reversed", "X <- D", "Base <- X", "X"),
        ("constant_chain", "Base <- K", "K <- D", "K"),
        ("built_in_chain", "Nat <- X", "X <- D", "X"),
        ("cycle", "Base <- X", "X <- Base", "X"),
        ("own_name", "K = 1", "Base <- Base", "Base"),
    ] {
        let (code, output) = run(name, &["N = {3}", first, second], &[]);
        assert_eq!(code, Some(151), "{name}: {output}");
        let error = format!("'{target}' is itself replaced by a substitution of the cfg");
        assert!(output.contains(&error), "{name}: {output}");
    }
}

/// A constant given on the command line is not replaced, so it can be a target.
#[test]
fn a_constant_of_the_command_line_ends_a_chain() {
    let constants = ["N = {3}", "Base <- K", "K <- D"];
    let (code, output) = run("command_line", &constants, &["-c", "K=8"]);
    assert_eq!(code, Some(0), "{output}");
    assert!(shows(&output, "8, 5, TRUE, 8"), "{output}");
}

/// A constant can be replaced by a built-in set, also one the spec does not import, and by
/// another constant, and the last of two substitutions of an operator holds, as in TLC.
#[test]
fn a_constant_takes_a_built_in_set_or_another_constant() {
    for (name, constants, shown) in [
        (
            "naturals",
            ["N <- Nat", "K = 8", "Base <- D"],
            "2, 5, TRUE, 8",
        ),
        (
            "integers",
            ["N <- Int", "K = 8", "Base <- D"],
            "2, 5, TRUE, 8",
        ),
        (
            "booleans",
            ["N = {}", "K <- BOOLEAN", "Base <- D"],
            "2, 5, FALSE, {FALSE, TRUE}",
        ),
        (
            "constant",
            ["N = {3}", "K <- N", "Base <- D"],
            "2, 5, TRUE, {3}",
        ),
        (
            "twice",
            ["Base <- X", "Base <- D", "N = {3}\nCONSTANT K = 8"],
            "2, 5, TRUE, 8",
        ),
    ] {
        let (code, output) = run(name, &constants, &[]);
        assert_eq!(code, Some(0), "{name}: {output}");
        assert!(shows(&output, shown), "{name}: {output}");
    }
}

const LEAF: &str = "EXTENDS Naturals\nBase == 1\nVal == Base + 10";
const LEAF_WITH_CONSTANT: &str = "EXTENDS Naturals\nCONSTANT N\nBase == 1\nVal == Base + 10";

/// What `tla` prints for `<<"shown", shown>>` in a root with `declarations` and the
/// constant `N`, 2 in the cfg next to `directive`, among `modules` of `(name, text)`.
fn assert_shown(
    name: &str,
    modules: &[(&str, &str)],
    declarations: &str,
    shown: &str,
    directive: &str,
    expected: &str,
) {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("cfg_{name}"));
    std::fs::create_dir_all(&dir).unwrap();
    let root = format!(
        "EXTENDS Naturals, TLC\nCONSTANT N\nVARIABLE x\n{declarations}\nD == 9\nInit == x = 0\n\
         Next == UNCHANGED x\nShown == PrintT(<<\"shown\", {shown}>>)"
    );
    for (module, text) in modules.iter().chain(&[("Root", root.as_str())]) {
        let text = format!("---- MODULE {module} ----\n{text}\n====\n");
        std::fs::write(dir.join(format!("{module}.tla")), text).unwrap();
    }
    let cfg =
        format!("CONSTANT N = 2\nCONSTANT {directive}\nINIT Init\nNEXT Next\nINVARIANT Shown\n");
    std::fs::write(dir.join("Root.cfg"), cfg).unwrap();
    for engine in ["walker", "inference"] {
        let output = Command::new(env!("CARGO_BIN_EXE_tla"))
            .arg("Root.tla")
            .env("TLA_ENGINE", engine)
            .current_dir(&dir)
            .output()
            .unwrap();
        let text = String::from_utf8_lossy(&output.stderr);
        assert!(shows(&text, expected), "{name} {engine}: {text}");
    }
}

/// A module that is instanced and has constants of its own keeps its definition for its own
/// uses, and the root sees the replacement (TLC: the values given) (#340).
#[test]
fn an_instanced_module_with_constants_keeps_its_definition() {
    let leaf = [("Lib", LEAF_WITH_CONSTANT)];
    for (name, instance) in [
        ("implicit", "INSTANCE Lib"),
        ("written", "INSTANCE Lib WITH N <- 5"),
    ] {
        for (kind, directive, base) in [
            ("definition", "Base <- D", 9),
            ("constant", "Base <- N", 2),
            ("value", "Base = 8", 8),
        ] {
            let name = format!("keeps_{name}_{kind}");
            let expected = format!("{base}, 11");
            assert_shown(&name, &leaf, instance, "Base, Val", directive, &expected);
        }
    }
}

/// A module without constants shares its definition with the module that instances it, so
/// both see the replacement, also a constant of the root and through a module between them
/// (TLC: the values given) (#340).
#[test]
fn an_instanced_module_without_constants_shares_its_definition() {
    let middle = "EXTENDS Naturals\nCONSTANT K\nINSTANCE Lib\nVal2 == Base + 20";
    for (kind, directive, base) in [
        ("definition", "Base <- D", 9),
        ("constant", "Base <- N", 2),
        ("value", "Base = 8", 8),
    ] {
        assert_shown(
            &format!("shares_{kind}"),
            &[("Lib", LEAF)],
            "INSTANCE Lib",
            "Base, Val",
            directive,
            &format!("{base}, {}", base + 10),
        );
        assert_shown(
            &format!("shares_through_{kind}"),
            &[("Lib", LEAF), ("Mid", middle)],
            "INSTANCE Mid WITH K <- 7",
            "Base, Val, Val2",
            directive,
            &format!("{base}, {}, {}", base + 10, base + 20),
        );
    }
}

/// A `LOCAL INSTANCE` makes definitions of its own: that of the root is replaced and the
/// module keeps its own (TLC: 9, 11), and one in a module beside another that shares the
/// definition with the root stays as written (TLC: 9, 90, 13) (#442).
#[test]
fn a_local_instance_has_definitions_of_its_own() {
    let leaf = ("Lib", LEAF);
    let local = "LOCAL INSTANCE Lib";
    assert_shown("local", &[leaf], local, "Base, Val", "Base <- D", "9, 11");
    assert_shown(
        "local_value",
        &[leaf],
        local,
        "Base, Val",
        "Base = 8",
        "8, 11",
    );
    let user = "EXTENDS Naturals\nLOCAL INSTANCE Lib\nOwn == Base * 10 + 3";
    let holder = "EXTENDS Naturals\nINSTANCE Lib\nINSTANCE User\nShared == Base * 10";
    assert_shown(
        "local_beside",
        &[leaf, ("User", user), ("Holder", holder)],
        "INSTANCE Holder",
        "Base, Shared, Own",
        "Base <- D",
        "9, 90, 13",
    );
}

/// `I!Op` names the definition as written, and the uses inside the instance the replaced one
/// when it is shared with the root (TLC: 9, 19, 1, 19), also with a parameter (#442).
#[test]
fn a_named_instance_shows_the_definition_as_written() {
    for (name, declaration, instance) in [("named", "I", "I"), ("parameterized", "I(a)", "I(1)")] {
        assert_shown(
            name,
            &[("Lib", LEAF)],
            &format!("INSTANCE Lib\n{declaration} == INSTANCE Lib"),
            &format!("Base, Val, {instance}!Base, {instance}!Val"),
            "Base <- D",
            "9, 19, 1, 19",
        );
    }
}

/// An `INSTANCE` that leaves out a constant uses the definition of that name where it is
/// written, so a replacement that reaches the uses there reaches it, scoped to the module or
/// not (TLC: 7 for each) (#729).
#[test]
fn an_implicit_substitution_takes_the_replacement() {
    let net = ("Net", "CONSTANT c\nU == c");
    let leaf = ("Leaf", "c == 3");
    let holder = "EXTENDS Naturals\nCONSTANT k\nINSTANCE Leaf\nM == INSTANCE Net\nInner == M!U";
    for (name, instance, shown) in [
        ("unnamed", "INSTANCE Net", "c, U"),
        ("alias", "K == INSTANCE Net", "c, K!U"),
        ("let", "Z == LET K == INSTANCE Net IN K!U", "c, Z"),
    ] {
        for (kind, directive) in [("root", "c <- Seven"), ("scoped", "c <- [Root] Seven")] {
            assert_shown(
                &format!("implicit_{name}_{kind}"),
                &[net],
                &format!("c == 3\nSeven == 7\n{instance}"),
                shown,
                directive,
                "7, 7",
            );
        }
    }
    for (kind, directive) in [
        ("root", "c <- Seven"),
        ("scoped", "c <- [Root] Seven"),
        ("holder", "c <- [Holder] Seven"),
    ] {
        assert_shown(
            &format!("implicit_inside_{kind}"),
            &[net, leaf, ("Holder", holder)],
            "INSTANCE Holder WITH k <- 5\nSeven == 7",
            "c, Inner",
            directive,
            "7, 7",
        );
    }
}

/// A definition that arrives both through `EXTENDS` and through an `INSTANCE` is the first
/// one, the shared one, so its replacement reaches the module that writes it.
#[test]
fn a_definition_that_arrives_twice_is_the_shared_one() {
    let user = "EXTENDS Lib\nUse == Base + 1";
    for (kind, declarations, directive) in [
        ("instance", "EXTENDS Lib\nINSTANCE Users", "Base <- D"),
        ("local", "EXTENDS Lib\nLOCAL INSTANCE Users", "Base <- D"),
        ("scoped", "EXTENDS Lib\nINSTANCE Users", "Base <- [Root] D"),
    ] {
        for (constants, leaf) in [("without", LEAF), ("with", LEAF_WITH_CONSTANT)] {
            assert_shown(
                &format!("twice_{kind}_{constants}"),
                &[("Lib", leaf), ("Users", user)],
                declarations,
                "Base, Val, Use",
                directive,
                "9, 19, 10",
            );
        }
    }
}

/// Of two `<-` for one name the first counts for nothing, also when its target is replaced.
#[test]
fn a_superseded_substitution_makes_no_chain() {
    for (name, constants, shown) in [
        (
            "superseded",
            ["Base <- X", "X <- D", "Base <- D"],
            "2, 2, FALSE, 8",
        ),
        (
            "superseded_own_name",
            ["Base <- Base", "Base <- D", "X = 5"],
            "2, 5, FALSE, 8",
        ),
    ] {
        let constants = [&["N = {4}", "K = 8"], &constants[..]].concat();
        let (code, output) = run(name, &constants, &[]);
        assert_eq!(code, Some(0), "{name}: {output}");
        assert!(shows(&output, shown), "{name}: {output}");
    }
}

/// Next to a substitution of the definition the root sees, one scoped to a module shows
/// through every instance of that module, with parameters or not (TLC: the same values).
#[test]
fn a_scoped_value_shows_through_a_parameterized_instance() {
    let middle = "EXTENDS Lib";
    for (name, declaration, instance) in [("named", "I", "I"), ("parameterized", "I(p)", "I(1)")] {
        assert_shown(
            &format!("beside_scoped_{name}"),
            &[("Lib", LEAF), ("Middle", middle)],
            &format!("INSTANCE Middle\n{declaration} == INSTANCE Middle"),
            &format!("Base, Val, {instance}!Base, {instance}!Val"),
            "Base <- D\nCONSTANT Base = [Middle] 5",
            "9, 19, 5, 19",
        );
    }
}

/// What `I!Op` shows of a replaced `Op` can use a definition, a recursive operator or an
/// instance of a module that only the module of `Op` imports (TLC: the same values).
#[test]
fn a_written_definition_uses_what_its_module_imports() {
    let adds = "EXTENDS Integers\nF(a) == a + 1";
    let recursive =
        "EXTENDS Integers\nCONSTANT k\nRECURSIVE F(_)\nF(a) == IF a = 0 THEN k ELSE F(a - 1) + 1";
    for (name, leaf, middle, holder, used) in [
        (
            "extended",
            adds,
            "EXTENDS Leaf\nG == F(1)",
            "INSTANCE Middle",
            "G",
        ),
        (
            "instanced",
            adds,
            "J == INSTANCE Leaf\nG == J!F(1)",
            "INSTANCE Middle",
            "G",
        ),
        (
            "recursive",
            recursive,
            "INSTANCE Leaf WITH k <- 1\nG == F(1)",
            "INSTANCE Middle",
            "G",
        ),
    ] {
        for (kind, declaration, instance) in
            [("named", "I", "I"), ("parameterized", "I(p)", "I(1)")]
        {
            assert_shown(
                &format!("imported_{name}_{kind}"),
                &[("Leaf", leaf), ("Middle", middle), ("Holder", holder)],
                &format!("INSTANCE Holder\n{declaration} == INSTANCE Holder\nE == 77"),
                &format!("{used}, {instance}!{used}"),
                "G <- E",
                "77, 2",
            );
        }
    }
}

/// So do an operator that it passes by name, and an instance that it reaches through another
/// or names in an argument (TLC: the same values).
#[test]
fn a_written_definition_finds_every_name_it_uses() {
    let library = "EXTENDS Naturals\nCONSTANT k\nLt(a, b) == a > b\nBig(a) == a > 1\n\
                   RECURSIVE R(_)\nR(n) == IF n = 0 THEN k ELSE 1 + R(n - 1)";
    let between = "EXTENDS Naturals\nJ == INSTANCE Lib WITH k <- 3\nP(k) == INSTANCE Lib";
    for (name, body, shown) in [
        ("sorted", "SortSeq(<<1, 2, 3>>, Lt)", "<<3, 2, 1>>"),
        ("selected", "SelectSeq(<<1, 2, 3>>, Big)", "<<2, 3>>"),
        ("path", "JJ!J!R(1)", "4"),
        ("path_parameter", "JJ!P(2)!R(1)", "3"),
        ("argument", "P(JJ!J!R(2))!R(1)", "6"),
    ] {
        let middle = format!(
            "EXTENDS Naturals, Sequences, TLC\nk == 0\nINSTANCE Lib\nJJ == INSTANCE Between\n\
             P(k_) == INSTANCE Lib WITH k <- k_\nBase == {body}"
        );
        assert_shown(
            &format!("used_{name}"),
            &[
                ("Lib", library),
                ("Between", between),
                ("Middle", &middle),
                ("Holder", "INSTANCE Middle"),
            ],
            "INSTANCE Holder\nI == INSTANCE Holder\nE == 77",
            "Base, I!Base",
            "Base <- E",
            &format!("77, {shown}"),
        );
    }
}

/// In the definition of a recursive function its own name is bound, so what `I!f` shows calls
/// itself and not the replacement (TLC: the same values).
#[test]
fn a_replaced_recursive_function_shown_as_written_calls_itself() {
    let library =
        "EXTENDS Naturals\nf[n \\in 0..3] == IF n = 0 THEN 1 ELSE 1 + f[n - 1]\nUse == f[2]";
    for (name, declaration, instance) in [("named", "I", "I"), ("parameterized", "I(p)", "I(1)")] {
        assert_shown(
            &format!("function_{name}"),
            &[("Lib", library)],
            &format!("INSTANCE Lib\n{declaration} == INSTANCE Lib\nE == [n \\in 0..3 |-> 900 + n]"),
            &format!("f[2], Use, {instance}!f[2], {instance}!Use"),
            "f <- E",
            "902, 902, 3, 902",
        );
    }
}

/// A constant that a sweep varies is not replaced by the cfg either, so it makes no chain.
#[test]
fn a_swept_constant_ends_a_chain() {
    for (name, constants, sweep, shown) in [
        (
            "swept_target",
            ["N <- K", "K <- D"],
            "K={3};{4}",
            "1, 5, TRUE, {3}",
        ),
        (
            "swept_replaced",
            ["N <- K", "K <- D"],
            "N={3};{4}",
            "1, 5, TRUE, 2",
        ),
    ] {
        let (code, output) = run(name, &constants, &["--sweep", sweep]);
        assert_eq!(code, Some(0), "{name}: {output}");
        assert!(shows(&output, shown), "{name}: {output}");
    }
}

/// A cfg value replaces a built-in operator, whatever its arguments, wherever the spec's
/// definition of it is used (TLC: the values given) (#552).
#[test]
fn a_value_replaces_a_built_in_operator() {
    let user = [("User", "EXTENDS FiniteSets\nSize(S) == Cardinality(S)")];
    let both = "Size({1}), Cardinality({1})";
    for (name, imports) in [
        ("shared", "INSTANCE User"),
        ("twice", "INSTANCE User\nINSTANCE FiniteSets"),
    ] {
        let name = format!("built_in_value_{name}");
        assert_shown(&name, &user, imports, both, "Cardinality = 8", "8, 8");
    }
    let sequences = "INSTANCE Sequences";
    let shown = "Len(<<1>>), LET Size(s) == Len(s) IN Size(<<>>), Append(<<1>>, 2)";
    let expected = "8, 8, <<1, 2>>";
    assert_shown(
        "built_in_length",
        &[],
        sequences,
        shown,
        "Len = 8",
        expected,
    );
    let shown = "3 \\in Nat, 7 \\in Nat";
    assert_shown("built_in_set", &[], "", shown, "Nat = {7}", "FALSE, TRUE");
    let shown = "BOOLEAN, \"a\" \\in STRING";
    let ignored = "{FALSE, TRUE}, TRUE";
    assert_shown("built_in_boolean", &[], "", shown, "BOOLEAN = {7}", ignored);
    assert_shown("built_in_string", &[], "", shown, "STRING = {7}", ignored);
}

/// A module with a `LOCAL INSTANCE` of a standard module has built-in operators of its own,
/// also when the spec extends it through another, and a module nested in one that sees the
/// operator does not (TLC: the values given) (#763).
#[test]
fn a_local_instance_of_a_standard_module_has_operators_of_its_own() {
    let own = "LOCAL INSTANCE FiniteSets\nSize(S) == Cardinality(S)";
    let through = [("Own", own), ("Mid", "EXTENDS Own\nSize2(S) == Size(S)")];
    let nine = "INSTANCE FiniteSets\nNine(S) == 9";
    let shown = "Size({1}), Cardinality({1})";
    for (kind, directive) in [
        ("definition", "Cardinality <- Nine"),
        ("value", "Cardinality = 9"),
    ] {
        for (name, imports, shown) in [
            ("unnamed", "INSTANCE Own", shown),
            (
                "named",
                "I == INSTANCE Own",
                "I!Size({1}), Cardinality({1})",
            ),
            ("through", "INSTANCE Mid", "Size2({1}), Cardinality({1})"),
        ] {
            let name = format!("own_built_in_{name}_{kind}");
            let declarations = format!("{nine}\n{imports}");
            assert_shown(&name, &through, &declarations, shown, directive, "1, 9");
        }
        let nested = format!("{nine}\n---- MODULE Nested ----\n{own}\n====\nI == INSTANCE Nested");
        let name = format!("own_built_in_nested_{kind}");
        let shown = "I!Size({1}), Cardinality({1})";
        assert_shown(&name, &[], &nested, shown, directive, "9, 9");
    }
    let naturals = [("Own", "LOCAL INSTANCE Naturals\nIsNatural == 3 \\in Nat")];
    let shown = "IsNatural, 3 \\in Nat";
    let imports = "INSTANCE Own\nSeven == {7}";
    for (name, directive) in [("definition", "Nat <- Seven"), ("value", "Nat = {7}")] {
        let name = format!("own_naturals_{name}");
        assert_shown(&name, &naturals, imports, shown, directive, "TRUE, FALSE");
    }
}

/// A nested module keeps the built-in operators that it, or the module around it, has of its
/// own: the module around the nested one does not see them, sees its own copy, or sees them
/// only after the nested module (TLC: 1, 9).
#[test]
fn a_nested_module_keeps_the_built_in_operators_it_does_not_share() {
    let own = "LOCAL INSTANCE FiniteSets\nSize(S) == Cardinality(S)";
    let shown = "Size({1}), Cardinality({1})";
    let inner = format!("---- MODULE Inner ----\n{own}\n====\nINSTANCE Inner");
    let around = "LOCAL INSTANCE FiniteSets\n---- MODULE Inner ----\n\
                  Size(S) == Cardinality(S)\n====\nINSTANCE Inner";
    let nine = "Nine(S) == 9";
    let imported = format!("INSTANCE Outer\nINSTANCE FiniteSets\n{nine}");
    let after = format!("{inner}\nINSTANCE FiniteSets\n{nine}");
    for (kind, directive) in [
        ("definition", "Cardinality <- Nine"),
        ("value", "Cardinality = 9"),
    ] {
        for (name, outer, declarations) in [
            ("inner", inner.as_str(), &imported),
            ("around", around, &imported),
            ("after", "Unused == 1", &after),
        ] {
            let name = format!("nested_{name}_{kind}");
            let modules = [("Outer", outer)];
            assert_shown(&name, &modules, declarations, shown, directive, "1, 9");
        }
    }
}

/// A nested module that extends the standard module has its operators from there, whatever the
/// module around it holds, and a module whose first import of an operator is `LOCAL` gives it
/// to no other (TLC: 1, 9).
#[test]
fn a_nested_module_shares_the_built_in_operators_it_extends() {
    let nested = "LOCAL INSTANCE FiniteSets\n---- MODULE Inner ----\nEXTENDS FiniteSets\n\
                  Size(S) == Cardinality(S)\n====\nI == INSTANCE Inner\nNine(S) == 9";
    let modules = [
        ("Public", "EXTENDS FiniteSets\nUnused == 1"),
        ("Both", "LOCAL INSTANCE FiniteSets\nINSTANCE Public"),
        ("User", "EXTENDS FiniteSets\nSize(S) == Cardinality(S)"),
    ];
    let first = "INSTANCE Both\nLOCAL INSTANCE FiniteSets\nI == INSTANCE User\nNine(S) == 9";
    let shown = "I!Size({1}), Cardinality({1})";
    for (kind, directive) in [
        ("definition", "Cardinality <- Nine"),
        ("value", "Cardinality = 9"),
    ] {
        for (name, declarations) in [("extends", nested), ("local_first", first)] {
            let name = format!("nested_{name}_{kind}");
            assert_shown(&name, &modules, declarations, shown, directive, "1, 9");
        }
    }
}

/// A value for `Nat` changes nothing in a spec that does not see `Nat`, whose instanced module
/// has the natural numbers (TLC: the same).
#[test]
fn a_value_for_the_natural_numbers_leaves_those_of_an_instanced_module() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("cfg_nat_of_an_instance");
    std::fs::create_dir_all(&dir).unwrap();
    for (module, text) in [
        (
            "User",
            "LOCAL INSTANCE Naturals\nIsNatural(n) == n \\in Nat",
        ),
        (
            "Root",
            "EXTENDS TLC\nVARIABLE x\nFour == {4}\nI == INSTANCE User\nInit == x = 0\nNext == UNCHANGED x\n\
             InvShown == PrintT(<<\"shown\", I!IsNatural(3)>>)",
        ),
    ] {
        let text = format!("---- MODULE {module} ----\n{text}\n====\n");
        std::fs::write(dir.join(format!("{module}.tla")), text).unwrap();
    }
    let directives = "CONSTANT Nat = {7}\nINIT Init\nNEXT Next\nINVARIANT InvShown\n";
    std::fs::write(dir.join("Valued.cfg"), directives).unwrap();
    let scoped = "Nat = {7} Nat <- [User] Four";
    let directives = format!("CONSTANT {scoped}\nINIT Init\nNEXT Next\nINVARIANT InvShown\n");
    std::fs::write(dir.join("Scoped.cfg"), directives).unwrap();
    for (arguments, shown) in [
        (["-c", "Nat={7}"], "TRUE"),
        (["--config", "Valued.cfg"], "TRUE"),
        (["--config", "Scoped.cfg"], "FALSE"),
    ] {
        let output = tla_in(&dir, &arguments);
        assert!(shows(&output, shown), "{arguments:?}: {output}");
    }
}

/// A value for `Nat` does not define it in a spec that uses it without importing it, which
/// is no valid spec (SANY: unknown operator).
#[test]
fn a_value_for_the_natural_numbers_does_not_import_them() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("cfg_nat_not_imported");
    std::fs::create_dir_all(&dir).unwrap();
    let text = "---- MODULE Root ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n\
                InvNat == x \\in Nat\n====\n";
    std::fs::write(dir.join("Root.tla"), text).unwrap();
    let directives = "CONSTANT Nat = {0}\nINIT Init\nNEXT Next\nINVARIANT InvNat\n";
    std::fs::write(dir.join("Valued.cfg"), directives).unwrap();
    for arguments in [["-c", "Nat={0}"], ["--config", "Valued.cfg"]] {
        let output = tla_in(&dir, &arguments);
        assert!(
            output.contains("undefined variable `Nat`"),
            "{arguments:?}: {output}"
        );
    }
}

/// A module nested in another that takes `Nat` from it sees what that module sees, also when
/// that one has a copy of its own (`LOCAL INSTANCE`): the natural numbers beside a value for
/// `Nat` in a spec that does not import them, and the replacement scoped to that module.
#[test]
fn a_nested_module_sees_the_natural_numbers_of_the_module_around_it() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("cfg_nat_of_outer");
    std::fs::create_dir_all(&dir).unwrap();
    for (name, import) in [
        ("Copying", "LOCAL INSTANCE Naturals"),
        ("Sharing", "EXTENDS Naturals"),
    ] {
        let text = format!(
            "---- MODULE {name} ----\n{import}\n---- MODULE Deep ----\n\
             Seen == <<3 \\in Nat, 7 \\in Nat>>\n====\nD == INSTANCE Deep\nSeen == D!Seen\n====\n"
        );
        std::fs::write(dir.join(format!("{name}.tla")), text).unwrap();
        let root = format!(
            "---- MODULE Root{name} ----\nEXTENDS TLC\nVARIABLE x\nI == INSTANCE {name}\n\
             Four == {{4, 3}}\nInit == x = 0\nNext == UNCHANGED x\n\
             InvShown == PrintT(<<\"seen\", I!Seen>>)\n====\n"
        );
        std::fs::write(dir.join(format!("Root{name}.tla")), root).unwrap();
        for (scoped, seen) in [
            (String::new(), "<<true, true>>"),
            (
                format!("CONSTANT Nat <- [{name}] Four\n"),
                "<<true, false>>",
            ),
        ] {
            let directives =
                format!("CONSTANT Nat = {{7}}\n{scoped}INIT Init\nNEXT Next\nINVARIANT InvShown\n");
            std::fs::write(dir.join("Given.cfg"), directives).unwrap();
            let output = std::process::Command::new(env!("CARGO_BIN_EXE_tla"))
                .current_dir(&dir)
                .args([&format!("Root{name}.tla"), "--config", "Given.cfg"])
                .output()
                .unwrap();
            let printed = String::from_utf8_lossy(&output.stdout);
            let errors = String::from_utf8_lossy(&output.stderr);
            assert!(
                format!("{printed}{errors}").contains(&format!("<<\"seen\", {seen}>>")),
                "{name} {scoped}: {printed}{errors}"
            );
        }
    }
}

/// A value on the command line replaces a built-in operator as one in the cfg does, with a cfg
/// and without one, and `--sweep` varies `Nat` and `Int` whatever the cfg gives them.
#[test]
fn the_command_line_replaces_a_built_in_operator() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("cfg_command_line_built_in");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Own.tla"),
        "---- MODULE Own ----\nLOCAL INSTANCE Naturals\nIsNatural == 3 \\in Nat\n====\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("Root.tla"),
        "---- MODULE Root ----\nEXTENDS Naturals, FiniteSets, TLC, Own\nVARIABLE x\n\
         Init == x = 0\nNext == UNCHANGED x\nFive(S) == 5\nOther(S) == 6\n\
         InvShown == PrintT(<<\"shown\", IsNatural, 3 \\in Nat, Cardinality({1}), BOOLEAN>>)\n====\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("Given.cfg"),
        "CONSTANT Nat = {1}\nINIT Init\nNEXT Next\nINVARIANT InvShown\n",
    )
    .unwrap();
    let boolean = "{FALSE, TRUE}";
    for (arguments, shown) in [
        (vec!["-c", "Nat={7}"], format!("TRUE, FALSE, 1, {boolean}")),
        (vec!["-c", "Nat={3}"], format!("TRUE, TRUE, 1, {boolean}")),
        (
            vec!["-c", "Cardinality=9"],
            format!("TRUE, TRUE, 9, {boolean}"),
        ),
        (
            vec!["-c", "BOOLEAN={7}"],
            format!("TRUE, TRUE, 1, {boolean}"),
        ),
        (
            vec!["--config", "Given.cfg", "-c", "Nat={3}"],
            format!("TRUE, TRUE, 1, {boolean}"),
        ),
        (
            vec!["--config", "Given.cfg", "-c", "Cardinality=9"],
            format!("TRUE, FALSE, 9, {boolean}"),
        ),
    ] {
        let output = tla_in(&dir, &arguments);
        assert!(shows(&output, &shown), "{arguments:?}: {output}");
    }
    let swept = tla_in(&dir, &["--config", "Given.cfg", "--sweep", "Nat={2};{3}"]);
    assert!(swept.to_lowercase().contains("false, 1, "), "{swept}");
    assert!(swept.to_lowercase().contains("true, 1, "), "{swept}");
    let given = tla_in(&dir, &["-c", "Nat={2}", "--sweep", "Nat={2};{3}"]);
    assert!(given.to_lowercase().contains("true, true, 1, "), "{given}");
    let replaced = "CONSTANT Cardinality <- Five\nINIT Init\nNEXT Next\nINVARIANT InvShown\n";
    std::fs::write(dir.join("Replaced.cfg"), replaced).unwrap();
    let given = tla_in(&dir, &["--config", "Replaced.cfg", "-c", "Cardinality=9"]);
    assert!(
        shows(&given, &format!("TRUE, TRUE, 9, {boolean}")),
        "{given}"
    );
    let chain = "CONSTANTS Cardinality <- Five Five <- Other\nINIT Init\nNEXT Next\n";
    std::fs::write(
        dir.join("Chain.cfg"),
        format!("{chain}INVARIANT InvShown\n"),
    )
    .unwrap();
    let given = tla_in(&dir, &["--config", "Chain.cfg", "-c", "Cardinality=9"]);
    assert!(
        shows(&given, &format!("TRUE, TRUE, 9, {boolean}")),
        "{given}"
    );
    for (arguments, step, holds) in [
        (vec!["-c", "Nat={7}"], "step: 3 \\in Nat", false),
        (vec!["-c", "Nat={7}"], "step: 7 \\in Nat", true),
        (
            vec!["--config", "Replaced.cfg"],
            "step: Cardinality({1}) = 5",
            true,
        ),
    ] {
        let explored = tla_in(&dir, &[&arguments[..], &["--scenario", step]].concat());
        assert_eq!(
            explored.contains("completed successfully"),
            holds,
            "{step}: {explored}"
        );
    }
    let refused = tla_in(&dir, &["--sweep", "Cardinality=1;2"]);
    assert!(
        refused.contains("'Cardinality' is an operator"),
        "{refused}"
    );
}

/// The output of `tla` for the spec `Root` in `dir`.
fn tla_in(dir: &std::path::Path, arguments: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg("Root.tla")
        .args(arguments)
        .current_dir(dir)
        .output()
        .unwrap();
    String::from_utf8_lossy(&[output.stdout, output.stderr].concat()).into_owned()
}

/// The spec cannot replace a built-in operator it does not import: `<-` is an error and `=`
/// changes nothing, also not in a module that imports it (TLC: the same).
#[test]
fn a_built_in_operator_the_spec_does_not_import_is_not_replaced() {
    let user = [("User", "EXTENDS FiniteSets\nSize(S) == Cardinality(S)")];
    let imports = "I == INSTANCE User";
    let shown = "I!Size({1})";
    let value = "Cardinality = 8";
    assert_shown("unseen_value", &user, imports, shown, value, "1");
    let (code, output) = run("unseen", &["N = {1}", "K = 1", "Cardinality <- Id"], &[]);
    assert_eq!(code, Some(151), "{output}");
    assert!(output.contains("'Cardinality' is neither"), "{output}");
}
