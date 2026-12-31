//! A file next to the specification named like a standard module takes its place, as in TLC,
//! however the module is imported. What it defines differently from the standard module counts,
//! by the semantics of TLA+: the evaluation of TLC's Java overrides of the standard operators,
//! which it finds by the names of module and operator, does not.

use std::path::PathBuf;
use std::process::Command;

const STANDARD: [(&str, &str); 6] = [
    (
        "Naturals",
        include_str!("../src/standard_modules/Naturals.tla"),
    ),
    (
        "Integers",
        include_str!("../src/standard_modules/Integers.tla"),
    ),
    (
        "Sequences",
        include_str!("../src/standard_modules/Sequences.tla"),
    ),
    (
        "FiniteSets",
        include_str!("../src/standard_modules/FiniteSets.tla"),
    ),
    ("TLC", include_str!("../src/standard_modules/TLC.tla")),
    ("Bags", include_str!("../src/standard_modules/Bags.tla")),
];

const USES_ALL: &str = "Cardinality({1, 2}) = 2 /\\ Len(<<1>>) = 1 /\\ 2 - 3 = -1 \
     /\\ BagCardinality(SetToBag({1}) (+) SetToBag({1})) = 2 /\\ ToString(1) = \"1\"";

const EXTENDS_ALL: &str = "EXTENDS Integers, Sequences, TLC, FiniteSets, Bags";

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str, files: &[(&str, String)]) -> Self {
        let process = std::process::id();
        let dir = std::env::temp_dir().join(format!("tla_standard_module_files_{process}_{name}"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        for (file, text) in files {
            std::fs::write(dir.join(file), text).unwrap();
        }
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        std::fs::write(dir.join("Spec.cfg"), cfg).unwrap();
        Self(dir)
    }

    fn run(&self, engine: &str, options: &[&str]) -> (Option<i32>, String) {
        let output = Command::new(env!("CARGO_BIN_EXE_tla"))
            .arg("Spec.tla")
            .args(options)
            .env("TLA_ENGINE", engine)
            .current_dir(&self.0)
            .output()
            .unwrap();
        let text = String::from_utf8_lossy(&[output.stdout, output.stderr].concat()).into_owned();
        (output.status.code(), text)
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn module(name: &str, text: &str) -> (String, String) {
    let file = format!("{name}.tla");
    (file, format!("---- MODULE {name} ----\n{text}\n====\n"))
}

fn folder(name: &str, modules: &[(&str, &str)], imports: &str, invariant: &str) -> Folder {
    let root =
        format!("{imports}\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == {invariant}");
    let files: Vec<(String, String)> = modules
        .iter()
        .chain(&[("Spec", root.as_str())])
        .map(|(name, text)| module(name, text))
        .collect();
    let files: Vec<(&str, String)> = files
        .iter()
        .map(|(file, text)| (file.as_str(), text.clone()))
        .collect();
    Folder::new(name, &files)
}

/// Checks on both engines that `invariant` holds in a root module with `imports`, and that the
/// specification is valid.
fn assert_holds(name: &str, modules: &[(&str, &str)], imports: &str, invariant: &str) {
    let folder = folder(name, modules, imports, invariant);
    for engine in ["walker", "inference"] {
        for options in [&[][..], &["--validate"]] {
            let (status, text) = folder.run(engine, options);
            assert_eq!(status, Some(0), "{name} {engine} {options:?}: {text}");
        }
    }
}

fn assert_fails(name: &str, modules: &[(&str, &str)], imports: &str, invariant: &str, why: &str) {
    let folder = folder(name, modules, imports, invariant);
    for engine in ["walker", "inference"] {
        let (status, text) = folder.run(engine, &[]);
        assert_ne!(status, Some(0), "{name} {engine}: {text}");
        assert!(text.contains(why), "{name} {engine}: {text}");
    }
}

/// The text of the standard module `name` between its header and its closing line.
fn standard_body(name: &str) -> String {
    let (_, text) = STANDARD.iter().find(|(module, _)| *module == name).unwrap();
    let start = text.find('\n').unwrap() + 1;
    let end = text.rfind("\n====").unwrap();
    text[start..end].to_string()
}

/// TLC passes every one of these (#717).
#[test]
fn a_file_is_read_however_it_is_imported() {
    let foo = "Foo == 7";
    for (name, modules, imports, invariant) in [
        (
            "bags",
            vec![("Bags", foo)],
            "EXTENDS Integers, Bags",
            "Foo = 7",
        ),
        (
            "finite_sets",
            vec![("FiniteSets", foo)],
            "EXTENDS Integers, FiniteSets",
            "Foo = 7",
        ),
        (
            "named",
            vec![("Bags", foo)],
            "EXTENDS Integers\nB == INSTANCE Bags",
            "B!Foo = 7",
        ),
        (
            "unnamed",
            vec![("Bags", foo)],
            "EXTENDS Integers\nINSTANCE Bags",
            "Foo = 7",
        ),
        (
            "local",
            vec![("Bags", foo)],
            "EXTENDS Integers\nLOCAL INSTANCE Bags",
            "Foo = 7",
        ),
        (
            "through_a_module",
            vec![("Bags", foo), ("Middle", "EXTENDS Bags\nBar == Foo")],
            "EXTENDS Integers, Middle",
            "Bar = 7 /\\ Foo = 7",
        ),
        (
            "constant",
            vec![("Bags", "CONSTANT C\nFoo == C")],
            "EXTENDS Integers\nB == INSTANCE Bags WITH C <- 7",
            "B!Foo = 7",
        ),
    ] {
        assert_holds(name, &modules, imports, invariant);
    }
}

/// TLC passes every one of these (#717).
#[test]
fn a_file_can_add_to_a_standard_module() {
    for (name, _) in STANDARD {
        let extended = format!("{}\nFoo == 7", standard_body(name));
        let modules = [(name, extended.as_str())];
        let invariant = format!("Foo = 7 /\\ {USES_ALL}");
        assert_holds(&format!("add_{name}"), &modules, EXTENDS_ALL, &invariant);
    }
}

#[test]
fn a_copy_of_a_standard_module_changes_nothing() {
    for (name, _) in STANDARD {
        let body = standard_body(name);
        let modules = [(name, body.as_str())];
        assert_holds(&format!("copy_{name}"), &modules, EXTENDS_ALL, USES_ALL);
    }
}

/// TLC evaluates its Java overrides in place of these definitions and gives the standard values.
#[test]
fn a_definition_in_the_file_has_the_meaning_it_writes() {
    let seven = "Cardinality(S) == 7";
    let bits = "BitAnd(a, b) == 7";
    for (name, modules, imports, invariant) in [
        (
            "redefined",
            vec![("FiniteSets", seven)],
            "EXTENDS Integers, FiniteSets",
            "Cardinality({1}) = 7",
        ),
        (
            "redefined_named",
            vec![("FiniteSets", seven)],
            "EXTENDS Integers\nF == INSTANCE FiniteSets",
            "F!Cardinality({1}) = 7",
        ),
        (
            "redefined_unnamed",
            vec![("FiniteSets", seven)],
            "EXTENDS Integers\nINSTANCE FiniteSets",
            "Cardinality({1}) = 7",
        ),
        (
            "redefined_in_a_module",
            vec![
                ("FiniteSets", seven),
                ("Middle", "EXTENDS FiniteSets\nBar == Cardinality({1})"),
            ],
            "EXTENDS Integers, Middle",
            "Bar = 7",
        ),
        (
            "redefined_infix",
            vec![("Sequences", "s \\o t == 7\nHead(s) == s[1]")],
            "EXTENDS Integers, Sequences",
            "<<1>> \\o <<2>> = 7 /\\ Head(<<4>>) = 4",
        ),
        (
            "redefined_bits",
            vec![("Bits", bits)],
            "EXTENDS Integers, Bits",
            "BitAnd(1, 3) = 7",
        ),
        (
            "redefined_bits_named",
            vec![("Bits", bits)],
            "EXTENDS Integers\nB == INSTANCE Bits",
            "B!BitAnd(1, 3) = 7",
        ),
    ] {
        assert_holds(name, &modules, imports, invariant);
    }
}

#[test]
fn a_file_shows_only_what_it_defines() {
    let foo = "Foo == 7";
    assert_fails(
        "missing",
        &[("FiniteSets", foo)],
        "EXTENDS Integers, FiniteSets",
        "Cardinality({1}) = 1",
        "Unknown operator `Cardinality`: the file FiniteSets.tla",
    );
    assert_fails(
        "missing_for_a_standard_module",
        &[("Naturals", foo)],
        "EXTENDS Naturals, Sequences",
        "Foo = 7",
        "module Sequences: Unknown operator `Nat`: the file Naturals.tla",
    );
    assert_fails(
        "unparsed",
        &[("Bags", "Foo == (")],
        "EXTENDS Integers, Bags",
        "Foo = 7",
        "its definition did not parse: Bags.tla",
    );
    assert_fails(
        "unsupported",
        &[("Naturals", "a .. b == 7")],
        "EXTENDS Naturals",
        "2 .. 3 = {2, 3}",
        "parse error in module Naturals: Naturals.tla:2:3",
    );
}
