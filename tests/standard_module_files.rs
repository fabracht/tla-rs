//! A file next to the specification named like a standard module takes its place, as in TLC,
//! however the module is imported. What it defines differently from the standard module counts,
//! by the semantics of TLA+: the evaluation of TLC's Java overrides of the standard operators,
//! which it finds by the names of module and operator, does not.

use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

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

/// The modules of the book "Specifying Systems", without their comments.
const BOOK: [(&str, &str); 5] = [
    (
        "Naturals",
        include_str!("../src/standard_modules/book/Naturals.tla"),
    ),
    (
        "Integers",
        include_str!("../src/standard_modules/book/Integers.tla"),
    ),
    (
        "ProtoReals",
        include_str!("../src/standard_modules/book/ProtoReals.tla"),
    ),
    (
        "Peano",
        include_str!("../src/standard_modules/book/Peano.tla"),
    ),
    (
        "Bags",
        include_str!("../src/standard_modules/book/Bags.tla"),
    ),
];

const USES_ALL: &str = "Cardinality({1, 2}) = 2 /\\ Len(<<1>>) = 1 /\\ 2 - 3 = -1 \
     /\\ BagCardinality(SetToBag({1}) (+) SetToBag({1})) = 2 /\\ ToString(1) = \"1\"";

const EXTENDS_ALL: &str = "EXTENDS Integers, Sequences, TLC, FiniteSets, Bags";

static FOLDERS: AtomicUsize = AtomicUsize::new(0);

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str, files: &[(&str, String)]) -> Self {
        let process = std::process::id();
        let number = FOLDERS.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "tla_standard_module_files_{process}_{number}_{name}"
        ));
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

/// Checks on both engines that `invariant` holds and which warnings about definitions that are not
/// used the run gives: one for each of `modules_warned`, with the symbols in it.
fn assert_warns(
    name: &str,
    modules: &[(&str, &str)],
    imports: &str,
    invariant: &str,
    modules_warned: &[(&str, &str)],
) {
    let folder = folder(name, modules, imports, invariant);
    for engine in ["walker", "inference"] {
        let (status, text) = folder.run(engine, &[]);
        assert_eq!(status, Some(0), "{name} {engine}: {text}");
        let warned: Vec<&str> = text
            .lines()
            .filter(|line| line.contains("cannot redefine"))
            .collect();
        assert_eq!(
            warned.len(),
            modules_warned.len(),
            "{name} {engine}: {text}"
        );
        for (module, symbols) in modules_warned {
            let start = format!("the definitions of {symbols} in {module}.tla are not used");
            assert!(text.contains(&start), "{name} {engine}: {text}");
        }
    }
}

/// `text` without its header and its closing line.
fn body(text: &str) -> String {
    let start = text.find('\n').unwrap() + 1;
    let end = text.rfind("\n====").unwrap();
    text[start..end].to_string()
}

fn standard_body(name: &str) -> String {
    let (_, text) = STANDARD.iter().find(|(module, _)| *module == name).unwrap();
    body(text)
}

/// The standard text of `name` with `written` replaced by `replacement`.
fn changed_body(name: &str, written: &str, replacement: &str) -> String {
    let text = standard_body(name);
    assert!(text.contains(written), "{name} has no {written}");
    text.replace(written, replacement)
}

/// The standard text of Bags without its definition of `Sum`.
fn bags_without_sum() -> String {
    let text = standard_body("Bags");
    let start = text.find("LOCAL Sum(f)").unwrap();
    let end = text.find("BagUnion(S) ==").unwrap();
    format!("{}{}", &text[..start], &text[end..])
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
    let recursive = changed_body(
        "FiniteSets",
        "Cardinality(S) ==",
        "RECURSIVE Cardinality(_)\nCardinality(S) ==",
    );
    let modules = [("FiniteSets", recursive.as_str())];
    assert_holds("copy_recursive", &modules, EXTENDS_ALL, USES_ALL);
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
    let local = changed_body("FiniteSets", "Cardinality(S) ==", "LOCAL Cardinality(S) ==");
    assert_fails(
        "local",
        &[("FiniteSets", local.as_str())],
        "EXTENDS Integers, FiniteSets",
        "Cardinality({1}) = 1",
        "the file FiniteSets.tla, read in place of the standard module FiniteSets, defines it LOCAL",
    );
}

/// TLC passes every one of these: it evaluates its Java overrides of the symbols.
#[test]
fn the_modules_of_the_book_are_the_standard_ones() {
    let bodies = BOOK.map(|(name, text)| (name, body(text)));
    let book = |added: &str, extra: &str| -> Vec<(&'static str, String)> {
        let with = |(name, text): &(&'static str, String)| match *name == added {
            true => (*name, format!("{text}\n{extra}")),
            false => (*name, text.clone()),
        };
        bodies.iter().map(with).collect()
    };
    let numbers = "2 + 3 = 5 /\\ 3 \\in Nat /\\ 2 - 3 = -1 /\\ -4 \\in Int /\\ 7 \\div 2 = 3";
    for (name, added, invariant) in [
        ("book", "", numbers.to_string()),
        (
            "book_naturals",
            "Naturals",
            format!("{numbers} /\\ Foo = 7"),
        ),
        (
            "book_integers",
            "Integers",
            format!("{numbers} /\\ Foo = 7"),
        ),
    ] {
        let modules = book(added, "Foo == 7");
        let modules: Vec<(&str, &str)> = modules.iter().map(|(m, t)| (*m, t.as_str())).collect();
        assert_warns(name, &modules, EXTENDS_ALL, &invariant, &[]);
    }
    let other = body(BOOK[2].1).replace("RM.Plus[a, b]", "a");
    let mut modules = book("", "");
    modules[2].1 = other;
    let modules: Vec<(&str, &str)> = modules.iter().map(|(m, t)| (*m, t.as_str())).collect();
    let naturals = modules[0].1.replace("Nat == R!Nat", "Nat == {3}");
    let modules = [("Naturals", naturals.as_str()), modules[2], modules[3]];
    assert_warns(
        "book_other_reals",
        &modules,
        "EXTENDS Naturals",
        "2 + 3 = 5 /\\ Nat = {3}",
        &[("Naturals", "`*`, `+`, `-`, `..`, `^`, `\\div`, `\\leq`")],
    );
}

/// TLC keeps the standard meaning of these symbols too: that of its Java overrides.
#[test]
fn a_symbol_that_cannot_be_redefined_stays_native_with_a_warning() {
    let range = changed_body("Naturals", "a .. b    ==  {a, b}", "a .. b == 7");
    let plus = changed_body("Naturals", "a+b       == {a, b}", "a+b == 7");
    let local = changed_body("Naturals", "a+b       == {a, b}", "LOCAL a+b == 7");
    let integers = "a + b == 7\nInt == {1}";
    let minus = changed_body("Integers", "0 - a", "7");
    let bags = changed_body(
        "Bags",
        "B1 \\sqsubseteq B2  ==",
        "B1 \\sqsubseteq B2 == FALSE /\\",
    );
    let nested = format!(
        "---- MODULE Inner ----\nZ == 1\n====\n{}\nb == 3",
        standard_body("Naturals")
    );
    let helped = "LOCAL A == INSTANCE Arith\na + b == A!+(a, b)\nFoo == 7";
    let public = "A == INSTANCE Arith\na + b == A!+(a, b)\nFoo == 7";
    let arith = "a + b == 7";
    for (name, modules, imports, invariant, warned) in [
        (
            "own_range",
            vec![("Naturals", range.as_str())],
            "EXTENDS Naturals",
            "2 .. 3 = {2, 3}",
            vec![("Naturals", "`..`")],
        ),
        (
            "own_plus",
            vec![("Naturals", plus.as_str())],
            EXTENDS_ALL,
            USES_ALL,
            vec![("Naturals", "`+`")],
        ),
        (
            "own_local",
            vec![("Naturals", local.as_str())],
            "EXTENDS Naturals",
            "2 * 3 = 6",
            vec![("Naturals", "`+`")],
        ),
        (
            "own_of_an_extended_module",
            vec![("Integers", integers)],
            "I == INSTANCE Integers",
            "I!+(2, 3) = 5 /\\ I!Int = {1}",
            vec![("Integers", "`+`")],
        ),
        (
            "own_minus",
            vec![("Integers", minus.as_str())],
            "EXTENDS Integers",
            "-1 = 0 - 1",
            vec![("Integers", "`-.`")],
        ),
        (
            "own_bags",
            vec![("Bags", bags.as_str())],
            EXTENDS_ALL,
            "EmptyBag \\sqsubseteq EmptyBag",
            vec![("Bags", "`\\sqsubseteq`")],
        ),
        (
            "after_a_nested_module",
            vec![("Naturals", nested.as_str())],
            "EXTENDS Naturals",
            "2 + b = 5",
            vec![],
        ),
        (
            "own_by_a_module",
            vec![("Naturals", helped), ("Arith", arith)],
            "EXTENDS Naturals",
            "2 + 3 = 5 /\\ Foo = 7",
            vec![("Naturals", "`+`")],
        ),
        (
            "own_by_a_module_shown",
            vec![("Naturals", public), ("Arith", arith)],
            "EXTENDS Naturals",
            "2 + 3 = 5 /\\ Foo = 7",
            vec![("Naturals", "`+`")],
        ),
        (
            "own_by_a_module_that_extends_one",
            vec![
                ("Naturals", helped),
                ("Arith", "EXTENDS Low"),
                ("Low", arith),
            ],
            "EXTENDS Naturals",
            "2 + 3 = 5 /\\ Foo = 7",
            vec![("Naturals", "`+`")],
        ),
    ] {
        assert_warns(name, &modules, imports, invariant, &warned);
    }
    let used = format!("{helped}\nBar == A!Max");
    assert_fails(
        "own_by_a_module_used",
        &[("Naturals", used.as_str()), ("Arith", arith)],
        "EXTENDS Naturals",
        "Bar = 3",
        "parse error in module Arith",
    );
}

/// The number of the sub-bags of a bag of 12 elements takes the definition of the standard module
/// seconds, and the one of the book cannot be evaluated.
const MANY_BAGS: &str = "Cardinality(SubBag(SetToBag(1..12))) = 4096";

/// TLC passes every one of these but for the book's `SubBag`, whose text it cannot evaluate either.
#[test]
fn a_standard_definition_can_have_other_names_and_parentheses() {
    let parentheses = changed_body(
        "FiniteSets",
        "CS[T \\ {CHOOSE x : x \\in T}]",
        "(CS[(T \\ ({CHOOSE x : (x \\in T)}))])",
    );
    let parameter = changed_body(
        "Sequences",
        "Len(s) == CHOOSE n \\in Nat : DOMAIN s = 1..n",
        "Len(seq) == CHOOSE length \\in Nat : DOMAIN seq = 1..length",
    );
    let bound = changed_body("FiniteSets", "seq", "listed");
    let function = changed_body("FiniteSets", "CS", "Count");
    let helper = changed_body("Bags", "DSum", "Total");
    let book_bags = body(BOOK[4].1);
    let book_sequences = changed_body("Sequences", "CASE s # << >> -> ", "");
    for (name, module, text) in [
        ("parentheses", "FiniteSets", parentheses),
        ("parameter", "Sequences", parameter),
        ("bound", "FiniteSets", bound),
        ("let_function", "FiniteSets", function),
        ("helper", "Bags", helper),
        ("book_bags", "Bags", book_bags),
        ("book_sequences", "Sequences", book_sequences),
        (
            "book_finite_sets",
            "FiniteSets",
            standard_body("FiniteSets"),
        ),
    ] {
        for (kind, added, seen) in [("whole", "", "TRUE"), ("added", "Foo == 7", "Foo = 7")] {
            let text = format!("{text}\n{added}");
            let invariant = format!("{USES_ALL} /\\ {MANY_BAGS} /\\ IsFiniteSet({{1}}) /\\ {seen}");
            let name = format!("{name}_{kind}");
            assert_warns(&name, &[(module, &text)], EXTENDS_ALL, &invariant, &[]);
        }
    }
}

/// TLC passes this: the length of a sequence that is not in the `Nat` of a file is unspecified and
/// not an error, and it is the native one.
#[test]
fn the_length_of_a_sequence_does_not_depend_on_the_nat_of_a_file() {
    let naturals = changed_body("Naturals", "Nat       == { }\n", "") + "\nNat == 0..3";
    assert_warns(
        "finite_nat",
        &[("Naturals", &naturals)],
        "EXTENDS Integers, Sequences, FiniteSets",
        "Len(<<1, 2, 3, 4, 5>>) = 5 /\\ Append(<<1, 2, 3, 4>>, 5)[5] = 5 /\\ Cardinality(1..6) = 6",
        &[],
    );
}

/// TLC passes this: an operator that the cfg replaces in the specification leaves the other
/// definitions of the module the standard ones.
#[test]
fn a_standard_definition_stays_native_when_the_cfg_replaces_an_operator_it_uses() {
    let sequences = format!("{}\nFoo == 7", standard_body("Sequences"));
    let folder = folder(
        "replaced",
        &[("Sequences", &sequences)],
        "EXTENDS Integers, Sequences\nNine(s) == 9",
        "Len(<<1>>) = 9 /\\ Append(<<1>>, 2) = <<1, 2>> /\\ Foo = 7",
    );
    let cfg = "CONSTANT Len <- Nine\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    std::fs::write(folder.0.join("Spec.cfg"), cfg).unwrap();
    for engine in ["walker", "inference"] {
        let (status, text) = folder.run(engine, &[]);
        assert_eq!(status, Some(0), "{engine}: {text}");
    }
}

/// `FiniteSets` and `Sequences` of the farsite specification in the tlaplus repository, which a
/// tool wrote with more parentheses, and the module that they extend. TLC passes both.
#[test]
fn the_standard_modules_of_farsite_are_read() {
    let finite_sets = r"EXTENDS Stubs,Naturals,Sequences
(*Defn*)IsFiniteSet(S)==
  \E seq \in Seq(S):(\A s \in S:(\E n \in 1..Len(seq):seq[n]=s))

(*Defn*)Cardinality(S)==
  LET
    (*Defn*)CS[T \in SUBSET S]==IF T={}THEN 0 ELSE 1+CS[(T \ {CHOOSE x:x \in T})]
  IN
    CS[S]";
    let sequences = r"EXTENDS Stubs,Naturals
(*Defn*)Seq(S)==UNION{[1..n->S]:n \in Nat}
(*Defn*)BSeq(s,n)==UNION{[1..i->s]:i \in 0..n}
(*Defn*)Len(s)==CHOOSE n \in Nat:DOMAIN s=(1..n)
(*Defn*)s \o t==
  [i \in 1..(Len(s)+Len(t))|->IF i \leq Len(s)THEN s[i]ELSE t[(i-Len(s))]]
(*Defn*)Append(s,e)==[i \in 1..(Len(s)+1)|->IF i \leq Len(s)THEN s[i]ELSE e]
(*Defn*)Head(s)==s[1]
(*Defn*)Tail(s)==[i \in 1..(Len(s)-1)|->s[(i+1)]]
(*Defn*)SubSeq(s,m,n)==[i \in 1..(1+n-m)|->s[(i+m-1)]]";
    let stubs = ("Stubs", "Bool == {TRUE,FALSE}\nBoolean == Bool");
    assert_warns(
        "farsite_finite_sets",
        &[("FiniteSets", finite_sets), stubs],
        "EXTENDS Integers, FiniteSets",
        "Cardinality({1, 2}) = 2 /\\ IsFiniteSet({1}) /\\ Boolean = {TRUE, FALSE}",
        &[],
    );
    assert_warns(
        "farsite_sequences",
        &[("Sequences", sequences), stubs],
        "EXTENDS Integers, Sequences",
        "Len(<<1>>) = 1 /\\ <<1>> \\o <<2>> = Append(<<1>>, 2) /\\ Tail(<<3, 4>>) = <<4>> \
         /\\ SubSeq(<<1, 2, 3>>, 2, 3) = <<2, 3>> /\\ <<1>> \\in Seq({1}) \
         /\\ BSeq({1}, 1) = {<<>>, <<1>>}",
        &[],
    );
}

/// A definition with the standard text is another one when an operator that it uses is. In a module
/// of another name TLC gives 42 for the first three; with the name of the standard module it
/// evaluates its Java override.
#[test]
fn a_helper_of_a_standard_definition_counts_too() {
    let helper = ("Helper", "Sum(f) == 42");
    let is_42 = "BagCardinality(SetToBag({1})) = 42 \
         /\\ BagUnion({SetToBag({1})}) = [i \\in {1} |-> 42]";
    let no_sum = bags_without_sum();
    for (name, import) in [
        ("sum_extends", "EXTENDS Helper"),
        ("sum_instance", "INSTANCE Helper"),
        ("sum_local_instance", "LOCAL INSTANCE Helper"),
    ] {
        let bags = format!("{import}\n{no_sum}");
        assert_holds(name, &[("Bags", &bags), helper], EXTENDS_ALL, is_42);
    }
    let constant = format!("CONSTANT Sum(_)\n{no_sum}");
    assert_holds(
        "sum_constant",
        &[("Bags", constant.as_str())],
        "EXTENDS Integers\nF(f) == 42\nB == INSTANCE Bags WITH Sum <- F",
        "B!BagCardinality(B!SetToBag({1})) = 42",
    );
    let concat = "LOCAL INSTANCE Helper\nAppend(s, e) == s \\o <<e>>";
    assert_holds(
        "concat_instance",
        &[("Sequences", concat), ("Helper", "s \\o t == 42")],
        "EXTENDS Integers, Sequences",
        "Append(<<1>>, 2) = 42",
    );
}

/// SANY refuses every one of these.
#[test]
fn a_standard_definition_whose_helper_is_not_defined_is_refused() {
    let no_sum = bags_without_sum();
    let late = format!("{no_sum}\nLOCAL Sum(f) == 42");
    let no_import = changed_body("Bags", "LOCAL INSTANCE Naturals\n", "");
    for (name, bags, why) in [
        ("no_sum", &no_sum, "Unknown operator `Sum`"),
        ("late_sum", &late, "Unknown operator `Sum`"),
        ("no_naturals", &no_import, "Unknown operator `Nat`"),
    ] {
        assert_fails(name, &[("Bags", bags)], EXTENDS_ALL, "TRUE", why);
    }
}

/// The part of a standard module that a file extends for its native definitions has no name in the
/// language.
#[test]
fn the_native_part_of_a_module_is_not_shown() {
    let (file, text) = module(
        "FiniteSets",
        &format!(
            "EXTENDS Integers\n{}\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == Cardinality({{1}}) = 1",
            standard_body("FiniteSets")
        ),
    );
    let folder = Folder::new("root", &[(&file, text)]);
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .args(["FiniteSets.tla", "--config", "Spec.cfg"])
        .current_dir(&folder.0)
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(0), "{text}");
    assert!(text.contains("Extends: Integers\n"), "{text}");
}
