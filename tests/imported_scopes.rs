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
    let other = ("Other", "CONSTANT c\nValue == <<c, 9>>\nPair == <<9, c>>");
    let second = ("B", "I == INSTANCE Other WITH c <- 9");
    for (name, in_let) in [
        (
            "LetArity",
            "LET I(z) == INSTANCE Given WITH c <- z IN I(4)!Value",
        ),
        ("LetOther", "LET I == INSTANCE Other WITH c <- 2 IN I!Value"),
        ("LetSecond", "LET I == INSTANCE Other WITH c <- 2 IN I!Pair"),
    ] {
        let root = format!(
            "EXTENDS A, B\nVARIABLE x\nInit == x = {in_let}\nNext == UNCHANGED x\nInv == TRUE"
        );
        let dir = write_modules(name, &root, &[GIVEN, ONE, other, second]);
        let (code, output) = check(&dir, "walker");
        let _ = std::fs::remove_dir_all(&dir);
        assert_ne!(code, Some(0), "{name}\n{output}");
        assert!(
            output.contains("multiple definitions of `I`") && output.contains("is in module A"),
            "{name}\n{output}"
        );
    }
}

/// An instance of a `LET` of another module is used where the imported one does not show what the
/// `LET` uses of it, as in SANY, which joins the two, also when both modules import one module.
#[test]
fn an_instance_of_a_let_of_an_unrelated_module_stays() {
    let given = ("Given", "EXTENDS TLCExt\nCONSTANT c\nValue == c");
    for (name, other) in [
        ("LetUnrelated", "CONSTANT c\nPair == <<c, 9>>"),
        (
            "LetImportsAlike",
            "EXTENDS TLCExt\nCONSTANT c\nPair == <<c, 9>>",
        ),
        ("LetNotUsed", "CONSTANT c\nValue == c + 5\nPair == <<c, 9>>"),
    ] {
        assert_value(
            name,
            "EXTENDS A\nVARIABLE x\nV == <<I!Value, LET I == INSTANCE Other WITH c <- 2 IN I!Pair>>",
            &[given, ONE, ("Other", other)],
            "<<1, <<2, 9>>>>",
        );
    }
}

/// A name that the module of the imported instance has, but that is not reached through an
/// instance of it, is no reason to refuse the one of a `LET` that has it too.
#[test]
fn a_name_that_the_first_instance_does_not_show_is_taken_from_that_of_a_let() {
    let local = "LOCAL INSTANCE Sequences\nCONSTANT c\nValue == c";
    for (name, given, other, used, expected) in [
        (
            "LetLocalStandard",
            local,
            "EXTENDS Sequences\nCONSTANT c\nPair == c",
            "I!Len(<<4, 5>>)",
            "2",
        ),
        (
            "LetLocalFile",
            "LOCAL INSTANCE Shared\nCONSTANT c\nValue == c",
            "EXTENDS Shared\nCONSTANT c\nPair == c",
            "I!Both(4)",
            "<<4, 4>>",
        ),
        (
            "LetConstant",
            "CONSTANTS c, Pair\nValue == c",
            "CONSTANT c\nPair == <<c, 9>>",
            "I!Pair",
            "<<2, 9>>",
        ),
    ] {
        let first = match name {
            "LetConstant" => "I == INSTANCE Given WITH c <- 1, Pair <- 3",
            _ => ONE.1,
        };
        assert_value(
            name,
            &format!("EXTENDS A\nVARIABLE x\nV == LET I == INSTANCE Other WITH c <- 2 IN {used}"),
            &[
                ("Given", given),
                ("Shared", "Both(a) == <<a, a>>"),
                ("A", first),
                ("Other", other),
            ],
            expected,
        );
    }
}

/// The instances nested in the one of a `LET` are reached through the first one too.
#[test]
fn an_instance_nested_in_that_of_a_let_is_reached_through_the_first() {
    let inner = (
        "Mid",
        "CONSTANT d\nQ == INSTANCE Given WITH c <- d\nP(e) == INSTANCE Given WITH c <- <<d, e>>",
    );
    let outer = ("A", "K == INSTANCE Mid WITH d <- 1");
    let in_let = "LET K == INSTANCE Mid WITH d <- 2 IN <<K!Q!Value, K!P(5)!Value>>";
    let value = "<<1, <<1, 5>>>>";
    let extended = format!("EXTENDS A\nVARIABLE x\nV == {in_let}");
    assert_value("LetPath", &extended, &[GIVEN, inner, outer], value);
    let nested = format!(
        "EXTENDS A\nVARIABLE x\nF == {in_let}\n\
         ---- MODULE N ----\nG == F\n====\nR == INSTANCE N\nV == R!G"
    );
    assert_value("LetPathAround", &nested, &[GIVEN, inner, outer], value);
    let inside = format!(
        "VARIABLE x\nK == INSTANCE Mid WITH d <- 1\n\
         ---- MODULE N ----\nG == {in_let}\n====\nINSTANCE N\nV == G"
    );
    assert_value("LetPathInside", &inside, &[GIVEN, inner], value);
    let with_parameter = "EXTENDS A\nVARIABLE x\n\
         V == LET K(z) == INSTANCE Mid WITH d <- 2 IN <<K(3)!Q!Value, K(3)!P(5)!Value>>";
    let outer = ("A", "K(z) == INSTANCE Mid WITH d <- z");
    assert_value(
        "LetPathParameter",
        with_parameter,
        &[GIVEN, inner, outer],
        "<<3, <<3, 5>>>>",
    );
}
