use std::process::Command;

const INSTANCED: [(&str, &str); 9] = [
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
];

/// The exit code and the output of `tla` for a module with `declarations` that prints
/// `value`, next to the modules of [`INSTANCED`].
fn run(name: &str, declarations: &str, value: &str) -> (Option<i32>, String) {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("instance_{name}"));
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
