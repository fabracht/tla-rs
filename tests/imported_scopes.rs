use std::path::{Path, PathBuf};
use std::process::Command;

const GIVEN: (&str, &str) = ("Given", "CONSTANT c\nValue == c");
const ONE: (&str, &str) = ("A", "I == INSTANCE Given WITH c <- 1");

/// A folder with the module `Spec` of the text `root`, which checks `Inv`, and the modules
/// `others` of `(name, text)`.
fn write_modules(name: &str, root: &str, others: &[(&str, &str)]) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("tla_imported_scopes_{name}"));
    std::fs::create_dir_all(&dir).unwrap();
    for (module, text) in others.iter().chain(&[("Spec", root)]) {
        let text = format!("---- MODULE {module} ----\n{text}\n====\n");
        std::fs::write(dir.join(format!("{module}.tla")), text).unwrap();
    }
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    std::fs::write(dir.join("Spec.cfg"), cfg).unwrap();
    dir
}

/// The exit code and the output of `tla` with `engine` for the `Spec` in `dir`.
fn check(dir: &Path, engine: &str) -> (Option<i32>, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg("Spec.tla")
        .env("TLA_ENGINE", engine)
        .current_dir(dir)
        .output()
        .unwrap();
    let text =
        [output.stdout, output.stderr].map(|text| String::from_utf8_lossy(&text).into_owned());
    (output.status.code(), text.concat())
}

/// Checks that `V` of the module `text` is `value` in TLC and here, with the variable `x`
/// declared in it, and returns the output.
fn assert_value(name: &str, text: &str, others: &[(&str, &str)], value: &str) -> String {
    let root = format!("{text}\nInit == x = V\nNext == UNCHANGED x\nInv == x = {value}");
    let dir = write_modules(name, &root, others);
    let outputs = ["walker", "inference"].map(|engine| {
        let (code, output) = check(&dir, engine);
        assert_eq!(code, Some(0), "{name} {engine}\n{output}");
        output
    });
    let _ = std::fs::remove_dir_all(&dir);
    outputs.concat()
}

/// The modules `Inside` and `Oth` nested in the root, where `Oth` extends `A` and instances
/// `Inside`, and `V` with what `used` is in both.
fn siblings(around: &str, used: &str) -> String {
    format!(
        "VARIABLE x\n{around}\n\
         ---- MODULE Inside ----\nShown == {used}\n====\n\
         ---- MODULE Oth ----\nEXTENDS A\nJ == INSTANCE Inside\nS == <<{used}, J!Shown>>\n====\n\
         O == INSTANCE Oth\nV == O!S"
    )
}

/// An instance of a `LET` under the name of one that the module imports is that one, as in
/// SANY (#890).
#[test]
fn an_imported_instance_counts_before_one_of_a_let() {
    let in_let = "LET I == INSTANCE Given WITH c <- 2 IN I!Value";
    let extended = format!("EXTENDS A\nVARIABLE x\nV == {in_let}");
    let output = assert_value("LetExtended", &extended, &[GIVEN, ONE], "1");
    assert!(
        output.contains("`I` (line 4, column 24) is an instance of `Given` already, in module A"),
        "{output}"
    );
    let instanced = format!("VARIABLE x\nINSTANCE A\nV == {in_let}");
    assert_value("LetInstanced", &instanced, &[GIVEN, ONE], "1");
    assert_value(
        "LetParameter",
        "EXTENDS A\nVARIABLE x\n\
         V == LET I(z) == INSTANCE Given WITH c <- <<z, 2>> IN I(4)!Value",
        &[GIVEN, ("A", "I(z) == INSTANCE Given WITH c <- z")],
        "4",
    );
    let imported = format!("EXTENDS A\nW == {in_let}");
    assert_value(
        "LetImported",
        "VARIABLE x\nP == INSTANCE B\nINSTANCE B\nV == <<P!W, W>>",
        &[GIVEN, ONE, ("B", &imported)],
        "<<1, 1>>",
    );
}

/// The same for an instance of a module around a nested one, also where the nested one uses the
/// definition with the `LET` (#890).
#[test]
fn an_instance_around_a_nested_module_counts_before_one_of_a_let() {
    assert_value(
        "LetNested",
        "VARIABLE x\nI == INSTANCE Given WITH c <- 1\n\
         ---- MODULE N ----\nF == LET I == INSTANCE Given WITH c <- 3 IN I!Value\n====\n\
         Q == INSTANCE N\nV == Q!F",
        &[GIVEN],
        "1",
    );
    assert_value(
        "LetAround",
        "EXTENDS A\nVARIABLE x\nF == LET I == INSTANCE Given WITH c <- 2 IN I!Value\n\
         ---- MODULE N ----\nG == F\n====\nQ == INSTANCE N\nV == Q!G",
        &[GIVEN, ONE],
        "1",
    );
}

/// The instance of a `LET` stays itself where the other one is imported later, is `LOCAL` in the
/// imported module, or is imported by a module nested inside. The last has both values (#890).
#[test]
fn an_instance_of_a_let_stays_where_no_other_is_seen() {
    let in_let = "LET I == INSTANCE Given WITH c <- 2 IN I!Value";
    let later = format!("VARIABLE x\nV == {in_let}\nINSTANCE A");
    assert_value("LetBefore", &later, &[GIVEN, ONE], "2");
    let local = ("A", "LOCAL I == INSTANCE Given WITH c <- 1");
    let hidden = format!("EXTENDS A\nVARIABLE x\nV == {in_let}");
    assert_value("LetLocal", &hidden, &[GIVEN, local], "2");
    let inside = format!(
        "VARIABLE x\nF == {in_let}\n\
         ---- MODULE M ----\nEXTENDS A\n\
         ---- MODULE N ----\nG == <<F, {in_let}>>\n====\n\
         R == INSTANCE N\nG == R!G\n====\n\
         Q == INSTANCE M\nV == Q!G"
    );
    assert_value("LetDeeper", &inside, &[GIVEN, ONE], "<<2, 1>>");
}

/// An instance of a `LET` with other parameters than the imported one or of another module is
/// an error, as another named instance of the module is.
#[test]
fn another_instance_of_a_let_is_refused() {
    let other = ("Other", "CONSTANT c\nValue == <<c, 9>>");
    for (name, in_let) in [
        (
            "LetArity",
            "LET I(z) == INSTANCE Given WITH c <- z IN I(4)!Value",
        ),
        ("LetOther", "LET I == INSTANCE Other WITH c <- 2 IN I!Value"),
    ] {
        let root = format!(
            "EXTENDS A\nVARIABLE x\nInit == x = {in_let}\nNext == UNCHANGED x\nInv == TRUE"
        );
        let dir = write_modules(name, &root, &[GIVEN, ONE, other]);
        let (code, output) = check(&dir, "walker");
        let _ = std::fs::remove_dir_all(&dir);
        assert_ne!(code, Some(0), "{name}\n{output}");
        assert!(
            output.contains("multiple definitions of `I`") && output.contains("is in module A"),
            "{name}\n{output}"
        );
    }
}

/// A nested module that a second one instances has what is visible where it is written, and not
/// what the second one extends (#888).
#[test]
fn a_nested_module_keeps_its_names_in_an_instance_of_a_sibling() {
    let instance = ("L", "I == INSTANCE Given WITH c <- 2\nFoo == 2");
    for (name, around, used, extended) in [
        ("SiblingInfix", "a ++ b == 2", "1 ++ 2", "a ++ b == 1"),
        ("SiblingImported", "INSTANCE L", "Foo", "Foo == 1"),
        (
            "SiblingFunction",
            "f[q \\in {1}] == 2",
            "f[1]",
            "f[q \\in {1}] == 1",
        ),
        (
            "SiblingRecursive",
            "RECURSIVE R(_)\nR(s) == IF s = {} THEN 2 ELSE R({})",
            "R({1})",
            "RECURSIVE R(_)\nR(s) == IF s = {} THEN 1 ELSE R({})",
        ),
        (
            "SiblingInstance",
            "I == INSTANCE Given WITH c <- 2",
            "I!Value",
            "I == INSTANCE Given WITH c <- 1",
        ),
        (
            "SiblingImportedInstance",
            "INSTANCE L",
            "I!Value",
            "I == INSTANCE Given WITH c <- 1",
        ),
    ] {
        let others = [GIVEN, instance, ("A", extended)];
        assert_value(name, &siblings(around, used), &others, "<<1, 2>>");
    }
}

/// The same when the second one extends the first or instances it without a name, and with more
/// nested modules between the two (#888).
#[test]
fn a_nested_module_keeps_its_names_through_other_imports() {
    let extended = ("A", "a ++ b == 1\nFoo == 1");
    let given = ("L", "Foo == 2");
    for (name, imports) in [
        ("SiblingExtended", "EXTENDS A, Inside"),
        ("SiblingUnnamed", "EXTENDS A\nINSTANCE Inside"),
    ] {
        let root = format!(
            "VARIABLE x\na ++ b == 2\n---- MODULE Inside ----\nShown == 1 ++ 2\n====\n\
             ---- MODULE Oth ----\n{imports}\nS == <<1 ++ 2, Shown>>\n====\n\
             O == INSTANCE Oth\nV == O!S"
        );
        assert_value(name, &root, &[extended], "<<1, 2>>");
    }
    assert_value(
        "SiblingDeeper",
        "VARIABLE x\na ++ b == 2\nINSTANCE L\n\
         ---- MODULE Inside ----\n\
         ---- MODULE Deep ----\nD == <<1 ++ 2, Foo>>\n====\n\
         K == INSTANCE Deep\nShown == <<K!D, Foo>>\n====\n\
         ---- MODULE Oth ----\nEXTENDS A\n\
         ---- MODULE Mid ----\nJ == INSTANCE Inside\nS == <<Foo, J!Shown, J!K!D>>\n====\n\
         M == INSTANCE Mid\nS == M!S\n====\n\
         O == INSTANCE Oth\nV == O!S",
        &[extended, given],
        "<<1, <<<<2, 2>>, 2>>, <<2, 2>>>>",
    );
    assert_value(
        "SiblingImplicit",
        "VARIABLE x\nINSTANCE L\n\
         ---- MODULE Inside ----\nM == INSTANCE Uses\nShown == M!Used\n====\n\
         ---- MODULE Oth ----\nEXTENDS A\nJ == INSTANCE Inside\nS == <<Foo, J!Shown>>\n====\n\
         O == INSTANCE Oth\nV == O!S",
        &[extended, given, ("Uses", "CONSTANT Foo\nUsed == Foo")],
        "<<1, 2>>",
    );
}

/// A variable and an imported action that a nested module uses are those around it, also primed
/// and in `ENABLED`, where the module that instances it extends definitions of the same names
/// (#888).
#[test]
fn a_nested_module_keeps_the_variables_and_actions_around_it() {
    let root = "EXTENDS Naturals\nVARIABLES x, y\nINSTANCE L\n\
         ---- MODULE Inside ----\nGo == Step /\\ x' = y'\nCan == <<y, ENABLED Step>>\n====\n\
         ---- MODULE Oth ----\nEXTENDS A\nJ == INSTANCE Inside\nMove == J!Go \\/ Step\n\
         Can == <<y, J!Can>>\n====\n\
         O == INSTANCE Oth\nInit == x = 0 /\\ y = 0\nNext == O!Move\n\
         Inv == x = y /\\ O!Can = <<7, <<y, TRUE>>>>";
    let others = [
        ("A", "Step == FALSE\ny == 7"),
        (
            "L",
            "EXTENDS Naturals\nVARIABLE y\nStep == y' = (y + 1) % 3",
        ),
    ];
    let dir = write_modules("SiblingAction", root, &others);
    for engine in ["walker", "inference"] {
        let (code, output) = check(&dir, engine);
        assert_eq!(code, Some(0), "{engine}\n{output}");
        assert!(
            output.contains(" 3 distinct states found"),
            "{engine}\n{output}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A nested module that is extended from outside has the `LOCAL` infix operator and the names of
/// a `LOCAL INSTANCE` of the module around it, and not those that the other module sees (#800).
#[test]
fn a_nested_module_extended_from_outside_keeps_its_names() {
    let around = (
        "A",
        "LOCAL a $ b == <<b, 1, a>>\nLOCAL INSTANCE L\n\
         ---- MODULE N ----\nW == <<2 $ 3, Foo>>\n====",
    );
    let given = ("L", "Foo == 2");
    for (name, own) in [
        ("OutsideDefined", "a $ b == <<a, 5, b>>\nFoo == 9\n"),
        ("OutsideUndefined", ""),
    ] {
        let root = format!(
            "EXTENDS A\n{own}---- MODULE Q ----\nEXTENDS N\n====\n\
             K == INSTANCE Q\nVARIABLE x\nV == K!W"
        );
        assert_value(name, &root, &[around, given], "<<<<3, 1, 2>>, 2>>");
    }
}

/// The same through two modules with an operator of the symbol each, instanced under another one
/// (#800).
#[test]
fn a_chain_of_extended_nested_modules_keeps_their_names() {
    assert_value(
        "OutsideChain",
        "VARIABLE x\na ++ b == 0\nP == INSTANCE B\nINSTANCE B\nV == <<P!T, T>>",
        &[
            (
                "A",
                "LOCAL a ++ b == 4\n---- MODULE N ----\nW == 2 ++ 3\n====",
            ),
            (
                "B",
                "EXTENDS A\na ++ b == 6\n\
                 ---- MODULE M ----\nEXTENDS N\nZ == <<W, 2 ++ 3>>\n====\n\
                 K == INSTANCE M\nT == K!Z",
            ),
        ],
        "<<<<4, 6>>, <<4, 6>>>>",
    );
}

/// What an unnamed `INSTANCE` substitutes reaches a module nested in one that the instanced
/// module extends.
#[test]
fn a_substituted_constant_reaches_a_module_nested_in_an_extended_one() {
    let around = ("A", "CONSTANT Foo\n---- MODULE In ----\nW == Foo\n====");
    let instanced = ("M", "EXTENDS A\nK == INSTANCE In\nT == K!W");
    for (name, own, given) in [
        ("SubstitutedDefined", "Foo == 99\n", "2"),
        ("SubstitutedUndefined", "", "2"),
        ("SubstitutedByItself", "Foo == 99\n", "Foo + 1"),
    ] {
        let root =
            format!("EXTENDS Naturals\nVARIABLE x\n{own}INSTANCE M WITH Foo <- {given}\nV == T");
        let value = if given == "2" { "2" } else { "100" };
        assert_value(name, &root, &[around, instanced], value);
    }
}

/// A step that a nested module takes from an instance around it is shown by its written name.
#[test]
fn an_action_from_around_a_nested_module_keeps_its_name() {
    let actions = ("L", "EXTENDS Integers\nVARIABLE x\nStep == x' = x + 1");
    let root = "EXTENDS Integers\nVARIABLE x\nINSTANCE L\n\
                ---- MODULE Inside ----\nUp == x < 3 /\\ Step\n====\n\
                O == INSTANCE Inside\nInit == x = 0\nNext == O!Up \\/ UNCHANGED x\nInv == x < 2";
    let dir = write_modules("ActionName", root, &[actions]);
    let (code, output) = check(&dir, "walker");
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(code, Some(12), "{output}");
    assert!(output.contains("Step") && !output.contains('#'), "{output}");
}

/// Linking a chain of modules takes time in proportion to its length, not twice as long for
/// each module.
#[test]
fn a_long_chain_around_a_nested_module_is_linked_in_time() {
    let first = "INSTANCE L\n---- MODULE N ----\nW == Foo\n====\nK == INSTANCE N\nU == K!W";
    let mut modules = vec![
        ("L".to_string(), "Foo == 2".to_string()),
        ("M0".to_string(), first.to_string()),
    ];
    modules.extend((1..30).map(|i| (format!("M{i}"), format!("EXTENDS M{}", i - 1))));
    let others: Vec<(&str, &str)> = (modules.iter())
        .map(|(name, text)| (name.as_str(), text.as_str()))
        .collect();
    let started = std::time::Instant::now();
    assert_value("LongChain", "EXTENDS M29\nVARIABLE x\nV == U", &others, "2");
    assert!(started.elapsed().as_secs() < 60);
}
