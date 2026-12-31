//! A module sees what it declares, defines and imports, as SANY has it: a use of any other name
//! is refused before the run, whatever the importing module calls so.

use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

const ACCEPTED: i32 = 0;
const REFUSED: i32 = 150;
const STILL: &str = "Init == x = 0\nNext == x' = x";

static RUNS: AtomicUsize = AtomicUsize::new(0);

fn check(name: &str, modules: &[(&str, &str)], root: &str, cfg: &str) -> (Option<i32>, String) {
    let run = RUNS.fetch_add(1, Ordering::Relaxed);
    let process = std::process::id();
    let dir = std::env::temp_dir().join(format!("tla_unknown_names_{process}_{run}_{name}"));
    std::fs::create_dir_all(&dir).unwrap();
    for (module, text) in modules.iter().chain(&[("Root", root)]) {
        let text = format!("---- MODULE {module} ----\n{text}\n====\n");
        std::fs::write(dir.join(format!("{module}.tla")), text).unwrap();
    }
    let cfg = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{cfg}\n");
    std::fs::write(dir.join("Root.cfg"), cfg).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg("Root.tla")
        .current_dir(&dir)
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let text = String::from_utf8_lossy(&[output.stdout, output.stderr].concat()).into_owned();
    (output.status.code(), text)
}

/// A module cannot use what only the one that imports it declares, defines or imports (#820).
#[test]
fn a_module_does_not_see_the_names_of_its_importer() {
    for (name, used) in [
        ("definition", "V == K"),
        ("unused", "Unused == K\nV == 4"),
        ("operator", "V == F(1)"),
        ("variable", "V == x"),
        ("primed", "V == x' = 0"),
        ("instance", "V == I!Value"),
        ("standard", "V == Len(<<1>>)"),
        ("infix_of_importer", "V == 1 ## 2"),
        ("assumption", "ASSUME K = 4\nV == 4"),
        ("substitution", "J == INSTANCE Given WITH c <- K\nV == 4"),
    ] {
        for (import, uses) in [
            ("EXTENDS Integers, Sequences, User", "V"),
            ("EXTENDS Integers, Sequences\nU == INSTANCE User", "U!V"),
        ] {
            let root = format!(
                "{import}\nVARIABLE x\nK == 4\nF(a) == a\na ## b == a\nI == INSTANCE Given WITH c <- 1\n\
                 {STILL}\nInv == {uses} = {uses}"
            );
            let modules = [("User", used), ("Given", "CONSTANT c\nValue == c")];
            let (code, text) = check(
                &format!("imported_{name}"),
                &modules,
                &root,
                "INVARIANT Inv",
            );
            assert_eq!(code, Some(REFUSED), "{name}: {text}");
            assert!(
                text.contains("module User: Unknown operator"),
                "{name}: {text}"
            );
        }
    }
}

/// What a module imports or defines `LOCAL` stays unknown to the one that extends it (#317).
#[test]
fn an_importer_does_not_see_local_names() {
    let holder = "LOCAL INSTANCE FiniteSets\nLOCAL INSTANCE Given\nLOCAL Own == 1\n\
                  Size(S) == Cardinality(S) + Value - Own";
    let modules = [("Holder", holder), ("Given", "Value == 1")];
    for (used, expected) in [
        ("Size({1, 2})", ACCEPTED),
        ("Cardinality({1, 2})", REFUSED),
        ("Value + 1", REFUSED),
        ("Own + 1", REFUSED),
    ] {
        let root = format!("EXTENDS Naturals, Holder\nVARIABLE x\n{STILL}\nInv == {used} = 2");
        let (code, text) = check("local", &modules, &root, "INVARIANT Inv");
        assert_eq!(code, Some(expected), "{used}: {text}");
    }
}

/// The operators of `Bits`, a module of tla-rs, are known to a module that imports it, directly
/// or through another one, and to no other.
#[test]
fn the_operators_of_bits_have_to_be_imported() {
    let used = "BitAnd(6, 3) = 2 /\\ BitOr(4, 1) = 5 /\\ BitXor(6, 3) = 5\n\
                Shifted == ShiftLeft(1, 3) = 8 /\\ ShiftRight(8, 3) = 1 /\\ BitNot(0) = -1";
    for (name, import, expected) in [
        ("extended", "EXTENDS Integers, Bits", ACCEPTED),
        ("instanced", "EXTENDS Integers\nINSTANCE Bits", ACCEPTED),
        ("through", "EXTENDS Integers, Masks", ACCEPTED),
        ("hidden", "EXTENDS Integers, Hidden", REFUSED),
        ("missing", "EXTENDS Integers", REFUSED),
    ] {
        let modules = [
            ("Masks", "EXTENDS Bits\nMask == BitAnd(6, 3)"),
            ("Hidden", "LOCAL INSTANCE Bits\nMask == BitAnd(6, 3)"),
        ];
        let root = format!("{import}\nVARIABLE x\n{STILL}\nInv == {used}");
        let cfg = "INVARIANTS Inv Shifted";
        let (code, text) = check(&format!("bits_{name}"), &modules, &root, cfg);
        assert_eq!(code, Some(expected), "{name}: {text}");
    }
}

/// A misspelled name is found where nothing evaluates it (#327), and a name is unknown before its
/// definition (#335) and in it (#591). `\supset` and `\supseteq` have no meaning of their own (#643).
#[test]
fn an_unknown_name_is_found_before_the_run() {
    for (name, unit, message) in [
        ("unused", "Bad == Undefined + 1", "`Undefined` (line 6)"),
        ("skipped", "Bad == x = 0 \\/ y = 1", "`y` (line 6)"),
        ("operator", "Bad == x = 1 => Foo(x)", "`Foo` (line 6)"),
        ("primed", "Bad == x' = 1 /\\ y' = 1", "`y` (line 6)"),
        (
            "bound_outside",
            "Bad == (\\E k \\in {1} : k = 1) /\\ k = 1",
            "`k` (line 6)",
        ),
        (
            "let_outside",
            "Bad == (LET k == 1 IN k) + k",
            "`k` (line 6)",
        ),
        ("assumption", "ASSUME TRUE \\/ mising", "`mising` (line 6)"),
        ("alias", "Bad == Nope!Value", "`Nope` (line 6)"),
        (
            "of_instance",
            "J == INSTANCE Given WITH c <- 1\nBad == x = 0 \\/ J!Valu = 1",
            "operator Valu not found in instance J (line 7)",
        ),
        (
            "infix_unknown",
            "Bad == x = 0 \\/ 1 ## 2 = 3",
            "`##` (line 6)",
        ),
        (
            "infix_later",
            "Bad == 1 ## 2\na ## b == a",
            "`##` (line 6): it is defined later, on line 7",
        ),
        (
            "substitution",
            "J == INSTANCE Given WITH c <- mising",
            "`mising` (line 6)",
        ),
        (
            "later",
            "Bad == Lim + 1\nLim == 1",
            "`Lim` (line 6): it is defined later, on line 7",
        ),
        (
            "later_constant",
            "Bad == N + 1\nCONSTANT N",
            "`N` (line 6): it is defined later, on line 7",
        ),
        (
            "later_theorem",
            "THEOREM Early == Ten = 10\nTen == 10",
            "`Ten` (line 6): it is defined later, on line 7",
        ),
        (
            "itself",
            "F(n) == IF n = 0 THEN 0 ELSE F(n - 1)",
            "`F` (line 6): it is used in its own definition",
        ),
        (
            "tuple_itself",
            "a == <<x, a>>\nBad == UNCHANGED a",
            "`a` (line 6): it is used in its own definition",
        ),
        (
            "superset",
            "Bad == {1, 2} \\supset {1}",
            "`\\supset` (line 6)",
        ),
        (
            "superset_or_equal",
            "Bad == {1, 2} \\supseteq {1}",
            "`\\supseteq` (line 6)",
        ),
        (
            "instance_itself",
            "J == INSTANCE Given WITH c <- J!Value",
            "`J` (line 6): it is used in its own definition",
        ),
        (
            "repeated_substitution",
            "J == INSTANCE Given WITH c <- 1\nJ == INSTANCE Given WITH c <- mising",
            "`mising` (line 7)",
        ),
        (
            "later_instance",
            "Bad == J!Value\nJ == INSTANCE Given WITH c <- 1",
            "`J` (line 6): it is defined later, on line 7",
        ),
        (
            "bound_elsewhere",
            "Bad == (\\E Len \\in {1} : Len = 1) /\\ Len = 1",
            "`Len` (line 6)",
        ),
        (
            "nested",
            "---- MODULE Inner ----\nV == Later\n====\nLater == 1",
            "module Inner in Root: Unknown operator `Later` (line 7)",
        ),
    ] {
        let root = format!("EXTENDS Integers\nVARIABLE x\n{STILL}\n{unit}");
        let cfg = if name == "later_constant" {
            "CONSTANT N = 1"
        } else {
            ""
        };
        let modules = [("Given", "CONSTANT c\nValue == c")];
        let (code, text) = check(&format!("unknown_{name}"), &modules, &root, cfg);
        assert_eq!(code, Some(REFUSED), "{name}: {text}");
        assert!(text.contains(message), "{name}: {text}");
    }
}

/// None of these uses a name that is unknown where it stands.
#[test]
fn names_known_where_they_stand_are_accepted() {
    let modules = [
        ("Given", "CONSTANT c\nValue == c"),
        (
            "Holder",
            "EXTENDS Integers\nCONSTANT C\nVARIABLE y\nH == INSTANCE Given WITH c <- C\nTHEOREM Known == TRUE",
        ),
        ("OneOf", "One == 1"),
        ("TwoOf", "Two == 2"),
        ("First", "Same == INSTANCE OneOf"),
        ("Second", "Same == INSTANCE TwoOf"),
        ("Bags", "BagSum(b) == b"),
        ("Totals", "EXTENDS Bags\nTotal(b) == BagSum(b)"),
        ("Order", "CONSTANT _ ## _\nPair == <<1 ## 2, 2 ## 1>>"),
    ];
    for (name, unit, cfg) in [
        (
            "recursive",
            "RECURSIVE Even(_), Odd(_)\nEven(n) == IF n = 0 THEN TRUE ELSE Odd(n - 1)\n\
             Odd(n) == IF n = 0 THEN FALSE ELSE Even(n - 1)\nASSUME Even(4)",
            "",
        ),
        (
            "function",
            "f[n \\in 0..3] == IF n = 0 THEN 0 ELSE f[n - 1]\nASSUME f[3] = 0",
            "",
        ),
        (
            "bound",
            "Ap(G(_), v) == G(v)\nASSUME Ap(LAMBDA q : q + 1, 1) = 2\n\
             ASSUME \\A <<p, r>> \\in {<<1, 2>>} : LET s == p + r IN {t \\in {s} : t = 3} = {3}\n\
             ASSUME [a |-> 1].a = 1 /\\ [[a |-> 1] EXCEPT !.a = @ + 1].a = 2 /\\ \"unknown\" = \"unknown\"",
            "",
        ),
        (
            "parameters",
            "P(k) == INSTANCE Given WITH c <- k\nASSUME P(3)!Value = 3\n\
             ASSUME LET Q(m) == INSTANCE Given WITH c <- m + 1 IN Q(1)!Value = 2",
            "",
        ),
        (
            "repeated_instance",
            "Uses == H!Value\nH == INSTANCE Given WITH c <- H!Value + 1\nASSUME Uses = 7 /\\ H!Value = 7",
            "",
        ),
        (
            "repeated_with_first",
            "J == INSTANCE Given WITH c <- 1\nJ == INSTANCE Given WITH c <- J!Value\nASSUME J!Value = 1",
            "",
        ),
        (
            "instance_around",
            "J == INSTANCE Given WITH c <- 1\n---- MODULE Inner ----\nV == J!Value\n\
             J == INSTANCE Given WITH c <- 2\n====\nN == INSTANCE Inner\nASSUME N!V = 1",
            "",
        ),
        (
            "nested",
            "Before == 1\n---- MODULE Inner ----\nEXTENDS Integers\nV == Before + C + x\n====\n\
             N == INSTANCE Inner\nASSUME Before = 1\nUses == N!V + H!Value",
            "",
        ),
        (
            "replaced",
            "Lim == 1\nUses == Lim + 1\nMine == 5\nASSUME Uses = 6",
            "CONSTANT Lim <- Mine",
        ),
        (
            "of_either_instance",
            "INSTANCE First\nINSTANCE Second\nUnused == Same!Two\nASSUME Same!One = 1",
            "",
        ),
        (
            "recursive_infix",
            "RECURSIVE _%%_\na %% b == IF b = 0 THEN 0 ELSE a + (a %% (b - 1))\nASSUME 2 %% 3 = 6",
            "",
        ),
        (
            "beside_standard",
            "INSTANCE Totals\nTwice(b) == Total(b) + Total(b)",
            "",
        ),
        ("not_found", "INSTANCE Missing\nHelped == Help(1)", ""),
        (
            "infix_given",
            "a ## b == a\nASSUME 1 ## 2 = 1\n\
             ASSUME LET a %% b == b IN LET O == INSTANCE Order WITH ## <- %% IN O!Pair = <<2, 1>>",
            "",
        ),
        (
            "imported",
            "Uses == Known /\\ y = y /\\ C = C /\\ BOOLEAN = {TRUE, FALSE} /\\ \"a\" \\in STRING",
            "",
        ),
        (
            "parts",
            "Whole == \\A z \\in {1} : lab(z) :: z = 1\nASSUME Whole!lab(1) /\\ Whole!1 = {1}",
            "",
        ),
    ] {
        let root = format!(
            "EXTENDS Holder\nVARIABLE x\nInit == x = 0 /\\ y = 0\nNext == UNCHANGED <<x, y>>\n{unit}"
        );
        let cfg = format!("CONSTANT C = 7\n{cfg}");
        let (code, text) = check(&format!("known_{name}"), &modules, &root, &cfg);
        assert_eq!(code, Some(ACCEPTED), "{name}: {text}");
    }
}
