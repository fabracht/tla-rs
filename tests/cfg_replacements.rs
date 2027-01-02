//! Definitions that the cfg replaces, in nested modules, beside instances and with side effects,
//! on both state engines.

use std::process::Command;

const HOLDS: i32 = 0;
const INVARIANT_VIOLATED: i32 = 12;

/// Checks the modules `files`, of which `Spec` is the root, with `replacements` in the cfg and
/// expects the exit code and `shown` in the output.
fn assert_run(name: &str, files: &[(&str, &str)], replacements: &str, exit_code: i32, shown: &str) {
    for engine in ["walker", "inference"] {
        let dir = std::env::temp_dir().join(format!("tla_cfg_replacements_{name}_{engine}"));
        std::fs::create_dir_all(&dir).unwrap();
        for (module, text) in files {
            let text = format!("---- MODULE {module} ----\n{text}\n====\n");
            std::fs::write(dir.join(format!("{module}.tla")), text).unwrap();
        }
        let cfg = format!(
            "CHECK_DEADLOCK FALSE\nINIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT {replacements}\n"
        );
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
            Some(exit_code),
            "{name} {engine}: {text}"
        );
        assert!(text.contains(shown), "{name} {engine}: {text}");
    }
}

/// `Inner` sees the `Op` that `Outer` extends, not the replaced one of the root (#777).
#[test]
fn a_nested_module_keeps_the_definition_that_the_module_around_it_imports() {
    let library = ("Library", "Op(S) == 1");
    for (name, instance) in [
        ("named", "J == INSTANCE Inner\nWithin == J!Shown"),
        (
            "parameterized",
            "J(q) == INSTANCE Inner\nWithin == J(1)!Shown",
        ),
        ("unnamed", "INSTANCE Inner\nWithin == Shown"),
    ] {
        let root = format!(
            "EXTENDS TLC
VARIABLE x
LOCAL INSTANCE Library
---- MODULE Outer ----
EXTENDS Library
---- MODULE Inner ----
Shown == Op({{1}})
====
{instance}
====
I == INSTANCE Outer
Nine(S) == 9
Init == x = 0
Next == UNCHANGED x
Inv == I!Within = 1 /\\ I!Op({{1}}) = 1 /\\ Op({{1}}) = 9"
        );
        let files = [("Spec", root.as_str()), library];
        assert_run(
            name,
            &files,
            "Op <- Nine",
            HOLDS,
            " 1 distinct states found",
        );
    }
}

/// The instance that `E` of `Middle` uses is there when only the `E` of `Inner` is replaced
/// (#718).
#[test]
fn a_scoped_replacement_keeps_the_instances_of_another_definition_of_the_name() {
    let inner = ("Inner", "G == \"G\"\nE == \"E\"");
    let root = "VARIABLE x
INSTANCE Middle
Other == \"other\"
Init == x = 0
Next == UNCHANGED x
Inv == E = \"G\"";
    for (name, middle) in [
        ("let", "E == LET Z == INSTANCE Inner IN Z!G"),
        ("module", "Z == INSTANCE Inner\nE == Z!G"),
    ] {
        let files = [("Spec", root), ("Middle", middle), inner];
        assert_run(
            &format!("scoped_{name}"),
            &files,
            "E <- [Inner] Other",
            HOLDS,
            " 1 distinct states found",
        );
    }
}

/// TLC takes each disjunct where the replaced definition is used, and the value of a definition
/// that uses it (#812).
#[test]
fn each_disjunct_of_a_replacement_with_a_side_effect_is_taken() {
    let taken = (
        INVARIANT_VIOLATED,
        "3 states generated, 2 distinct states found",
    );
    let valued = (HOLDS, "2 states generated, 1 distinct states found");
    for (name, definitions, guard, (exit_code, shown)) in [
        ("conjunct", "", "E", taken),
        ("argument", "Both(p) == p /\\ E", "Both(TRUE)", taken),
        ("let", "", "LET q == E IN q", taken),
        ("value", "Uses == E /\\ TRUE", "Uses", valued),
        ("alias", "Uses == E", "Uses", valued),
        ("target", "", "D", valued),
    ] {
        let root = format!(
            "EXTENDS Integers, TLC
VARIABLE x
D == TRUE \\/ TLCSet(1, 2)
E == TRUE
{definitions}
Init == x = 0 /\\ TLCSet(1, 0)
Next == {guard} /\\ x < 3 /\\ x' = TLCGet(1)
Inv == x < 2"
        );
        let files = [("Spec", root.as_str())];
        assert_run(
            &format!("effect_{name}"),
            &files,
            "E <- D",
            exit_code,
            shown,
        );
    }
}

/// The same where the replacement, the replaced definition or its use is in another module, also
/// for a constant that an instance takes from the root by its name.
#[test]
fn each_disjunct_is_taken_from_another_module() {
    let taken = (
        INVARIANT_VIOLATED,
        "3 states generated, 2 distinct states found",
    );
    let valued = (HOLDS, "2 states generated, 1 distinct states found");
    let target = "D == TRUE \\/ TLCSet(1, 2)";
    let replaced = "E == TRUE";
    let effect = "EXTENDS TLC\n";
    let both = format!("{effect}{target}\n{replaced}");
    let used = format!("{replaced}\nUses(p) == p /\\ E");
    for (name, other, own, guard, replacement, (exit_code, shown)) in [
        (
            "target",
            format!("{effect}{target}"),
            replaced,
            "E",
            "E <- D",
            taken,
        ),
        (
            "replaced",
            replaced.to_owned(),
            target,
            "E",
            "E <- D",
            taken,
        ),
        ("used", used, target, "Uses(TRUE)", "E <- D", taken),
        ("both", both.clone(), "", "E", "E <- D", taken),
        (
            "scoped",
            replaced.to_owned(),
            target,
            "E",
            "E <- [Other] D",
            taken,
        ),
        ("alias", both, "Uses == E", "Uses", "E <- D", valued),
    ] {
        let root = format!(
            "EXTENDS Integers, TLC, Other
VARIABLE x
{own}
Init == x = 0 /\\ TLCSet(1, 0)
Next == {guard} /\\ x < 3 /\\ x' = TLCGet(1)
Inv == x < 2"
        );
        let files = [("Spec", root.as_str()), ("Other", other.as_str())];
        assert_run(
            &format!("other_{name}"),
            &files,
            replacement,
            exit_code,
            shown,
        );
    }
    let root = format!(
        "EXTENDS Integers, TLC
VARIABLE x
{target}
{replaced}
I == INSTANCE Other
Init == x = 0 /\\ TLCSet(1, 0)
Next == I!Uses(TRUE) /\\ x < 3 /\\ x' = TLCGet(1)
Inv == x < 2"
    );
    let other = ("Other", "CONSTANT E\nUses(p) == p /\\ E");
    let files = [("Spec", root.as_str()), other];
    assert_run("other_implicit", &files, "E <- D", taken.0, taken.1);
}

/// A replacement that reads a variable is the variable where it is primed, also in a spec with
/// a side effect.
#[test]
fn a_replacement_that_reads_a_variable_can_be_primed() {
    let root = "EXTENDS Integers, TLC
VARIABLE x
D == x
E == 5
Mark == TLCSet(1, 2)
Init == x = 0
Next == x < 3 /\\ E' = x + 1
Inv == TRUE";
    let files = [("Spec", root)];
    assert_run(
        "primed",
        &files,
        "E <- D",
        HOLDS,
        " 4 distinct states found",
    );
    let root = "EXTENDS Integers, TLC
VARIABLE x
I == INSTANCE Other
D == I!Value
E == 5
Mark == TLCSet(1, 2)
Init == x = 0
Next == x < 3 /\\ E' = x + 1
Inv == TRUE";
    let files = [("Spec", root), ("Other", "VARIABLE x\nValue == x")];
    let shown = " 4 distinct states found";
    assert_run("primed_instance", &files, "E <- D", HOLDS, shown);
}

/// So is a definition that uses the replaced one, whatever the replaced one is written as.
#[test]
fn a_definition_that_uses_a_replacement_can_be_primed() {
    let shown = " 4 distinct states found";
    for (name, replaced, target, uses) in [
        ("constant", "E == 5", "D == x", "G == E"),
        ("variable", "E == x + 1 - 1", "D == x", "G == E"),
        ("nested", "E == 5", "D == x", "H == E\nG == H"),
        ("arguments", "E(q) == 5", "D(q) == x + q", "G == E(0)"),
    ] {
        let next = "Next == x < 3 /\\ x' \\in 0..3 /\\ G' = x + 1";
        let in_root = format!(
            "EXTENDS Integers, TLC
VARIABLE x
{replaced}
{target}
{uses}
Mark == TLCSet(1, 2)
Init == x = 0
{next}
Inv == G = x"
        );
        let files = [("Spec", in_root.as_str())];
        assert_run(&format!("uses_{name}"), &files, "E <- D", HOLDS, shown);
        let other = format!("EXTENDS Integers\nVARIABLE x\n{replaced}\n{uses}\n{next}");
        let root = format!(
            "EXTENDS Other, TLC
{target}
Mark == TLCSet(1, 2)
Init == x = 0
Inv == G = x"
        );
        let files = [("Spec", root.as_str()), ("Other", other.as_str())];
        assert_run(
            &format!("uses_{name}_other"),
            &files,
            "E <- D",
            HOLDS,
            shown,
        );
    }
    let root = "EXTENDS Integers, TLC, Other
VARIABLE x
D == x + 10
Again == Uses
Mark == TLCSet(1, 2)
Init == x = 0
Next == x < 3 /\\ x' = x + 1 /\\ Again' = x + 11
Inv == TRUE";
    let files = [("Spec", root), ("Other", "E == 5\nUses == E")];
    assert_run("uses_imported", &files, "E <- D", HOLDS, shown);
}

/// The replacement of `Op` is the `Late` of the root, also where a module on the way to the use
/// gives that name to a constant, a variable or a parameter (#950).
#[test]
fn a_replacement_is_not_taken_for_a_name_that_a_module_declares() {
    let base = ("Base", "Op == 1\nOf(a) == a");
    let uses = ("Uses", "EXTENDS Base\nFirst == Op\nSecond == Of(1)");
    let declares = ("Declares", "CONSTANT Late\nVARIABLE LateOf");
    for (name, abstract_module, others, instance) in [
        (
            "constant",
            "EXTENDS Base, Integers\nCONSTANT Late\nV == <<Op, Of(1), Late>>",
            vec![],
            "INSTANCE Abstract WITH Late <- 3",
        ),
        (
            "variable",
            "EXTENDS Base, Integers\nVARIABLE Late\nV == <<Op, Of(1), Late>>",
            vec![],
            "INSTANCE Abstract WITH Late <- 3",
        ),
        (
            "extended",
            "EXTENDS Base, Declares\nV == <<Op, Of(1), LateOf>>",
            vec![declares],
            "INSTANCE Abstract WITH Late <- 2, LateOf <- 3",
        ),
        (
            "instanced",
            "J == INSTANCE Leaf WITH Late <- 3\nV == J!V",
            vec![(
                "Leaf",
                "EXTENDS Base\nCONSTANT Late\nV == <<Op, Of(1), Late>>",
            )],
            "INSTANCE Abstract",
        ),
        (
            "with_parameters",
            "CONSTANT Late\nJ(p) == INSTANCE Uses\nV == <<J(5)!First, J(5)!Second, Late>>",
            vec![uses],
            "INSTANCE Abstract WITH Late <- 3",
        ),
        (
            "parameter",
            "J(Late) == INSTANCE Uses\nV == <<J(5)!First, J(5)!Second, 3>>",
            vec![uses],
            "INSTANCE Abstract",
        ),
        (
            "parameter_of_a_let",
            "V == LET J(Late) == INSTANCE Uses IN <<J(5)!First, J(5)!Second, 3>>",
            vec![uses],
            "INSTANCE Abstract",
        ),
    ] {
        let root = format!(
            "EXTENDS Base, Integers\nVARIABLE x\nLate == x + 7\nLateOf(a) == a + 10\n\
             I == {instance}\nInit == x = 0\nNext == x < 1 /\\ x' = x + 1\n\
             Inv == I!V = <<x + 7, 11, 3>>"
        );
        let mut files = vec![("Spec", root.as_str()), base, ("Abstract", abstract_module)];
        files.extend(others);
        let name = format!("declared_{name}");
        assert_run(&name, &files, "Op <- Late Of <- LateOf", HOLDS, "No errors");
    }
}

/// A replacement can have the name of an operator that is built in where a standard module has it.
#[test]
fn a_replacement_named_like_a_standard_operator_is_the_one_of_the_root() {
    for name in ["Any", "Head", "EmptyBag", "Seq"] {
        for (kind, declared, instance) in [
            ("defined", format!("{name} == 3"), "INSTANCE Abstract"),
            (
                "declared",
                format!("CONSTANT {name}"),
                &*format!("INSTANCE Abstract WITH {name} <- 3"),
            ),
        ] {
            let root = format!(
                "EXTENDS Base\nVARIABLE x\n{name} == 7\nI == {instance}\n\
                 Init == x = 0\nNext == x' = x\nInv == I!V = <<7, 3>>"
            );
            let uses = format!("EXTENDS Base\n{declared}\nV == <<Op, {name}>>");
            let files = [
                ("Spec", root.as_str()),
                ("Base", "Op == 1"),
                ("Abstract", uses.as_str()),
            ];
            let case = format!("standard_{name}_{kind}");
            assert_run(&case, &files, &format!("Op <- {name}"), HOLDS, "No errors");
        }
    }
}
