//! Names that several imported modules define: each module uses the first definition that it
//! imports, as in TLC, and the root's choice does not change what another module sees.

use std::process::Command;

/// Checks that `value`, in the root module after `imports`, is `expected` on both engines.
fn assert_value(name: &str, modules: &[(&str, &str)], imports: &str, value: &str, expected: &str) {
    assert_value_with(name, modules, imports, "", value, expected);
}

fn assert_value_with(
    name: &str,
    modules: &[(&str, &str)],
    imports: &str,
    replacement: &str,
    value: &str,
    expected: &str,
) {
    let root =
        format!("{imports}\nInit == out = 0\nNext == UNCHANGED out\nInv == {value} = {expected}");
    for engine in ["walker", "inference"] {
        let process = std::process::id();
        let dir =
            std::env::temp_dir().join(format!("tla_name_conflicts_{process}_{name}_{engine}"));
        std::fs::create_dir_all(&dir).unwrap();
        for (module, text) in modules.iter().chain(&[("Spec", root.as_str())]) {
            let text = format!("---- MODULE {module} ----\n{text}\n====\n");
            std::fs::write(dir.join(format!("{module}.tla")), text).unwrap();
        }
        let cfg =
            format!("INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n{replacement}\n");
        std::fs::write(dir.join("Spec.cfg"), cfg).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_tla"))
            .arg("Spec.tla")
            .env("TLA_ENGINE", engine)
            .current_dir(&dir)
            .output()
            .unwrap();
        let _ = std::fs::remove_dir_all(&dir);
        let text = String::from_utf8_lossy(&[output.stdout, output.stderr].concat()).into_owned();
        assert_eq!(output.status.code(), Some(0), "{name} {engine}: {text}");
    }
}

const ONE: (&str, &str) = ("One", "D == 1\nUsesOne == D");
const TWO: (&str, &str) = ("Two", "D == 2\nUsesTwo == D");

/// The first import gives the root its definition, whatever brings the others in (#721).
#[test]
fn the_first_import_counts() {
    for (name, imports, value, expected) in [
        (
            "instances",
            "VARIABLE out\nINSTANCE One\nINSTANCE Two",
            "<<D, UsesOne, UsesTwo>>",
            "<<1, 1, 2>>",
        ),
        (
            "extended",
            "EXTENDS Two, One\nVARIABLE out",
            "<<D, UsesOne, UsesTwo>>",
            "<<2, 1, 2>>",
        ),
        (
            "extended_before_instance",
            "EXTENDS Two\nVARIABLE out\nINSTANCE One",
            "<<D, UsesOne, UsesTwo>>",
            "<<2, 1, 2>>",
        ),
        (
            "local",
            "EXTENDS One\nVARIABLE out\nLOCAL INSTANCE Two",
            "<<D, UsesOne, UsesTwo>>",
            "<<1, 1, 2>>",
        ),
    ] {
        assert_value(name, &[ONE, TWO], imports, value, expected);
    }
}

/// A module between keeps what it sees, also for the modules that import it.
#[test]
fn a_module_keeps_what_it_sees() {
    let both = ("Both", "EXTENDS Two, One\nUsesBoth == D");
    let instanced = ("Both", "INSTANCE Two\nINSTANCE One\nUsesBoth == D");
    for (name, middle) in [("extending", both), ("instancing", instanced)] {
        let modules = [ONE, TWO, middle];
        let imports = "EXTENDS One, Both\nVARIABLE out";
        let value = "<<D, UsesOne, UsesTwo, UsesBoth>>";
        assert_value(name, &modules, imports, value, "<<1, 1, 2, 2>>");
        let imports = "VARIABLE out\nINSTANCE Both\nINSTANCE One";
        assert_value(
            &format!("{name}_copy"),
            &modules,
            imports,
            value,
            "<<2, 1, 2, 2>>",
        );
    }
    let assumes = ("Assumes", "EXTENDS Two\nASSUME D = 2");
    let imports = "EXTENDS One, Assumes\nVARIABLE out";
    assert_value("assume", &[ONE, TWO, assumes], imports, "D", "1");
}

/// The named instance of one name in two modules is the one of the module that uses it.
#[test]
fn a_named_instance_belongs_to_its_module() {
    let first = ("First", "I == INSTANCE One\nOfFirst == I!D");
    let second = ("Second", "I == INSTANCE Two\nOfSecond == I!D");
    let modules = [ONE, TWO, first, second];
    for (name, imports, expected) in [
        ("two_modules", "EXTENDS First, Second", "<<1, 1, 2>>"),
        ("other_order", "EXTENDS Second, First", "<<2, 1, 2>>"),
    ] {
        let imports = format!("{imports}\nVARIABLE out");
        let name = format!("named_{name}");
        assert_value(
            &name,
            &modules,
            &imports,
            "<<I!D, OfFirst, OfSecond>>",
            expected,
        );
    }
}

/// An instance takes a constant that its `INSTANCE` leaves out, or a name in its `WITH`, from
/// where it is written.
#[test]
fn a_substitution_sees_the_names_of_its_module() {
    let taking = ("Taking", "CONSTANT D\nTaken == D");
    let modules = [ONE, TWO, taking];
    let imports = "EXTENDS One\nVARIABLE out\nINSTANCE Two\nINSTANCE Taking\nJ == INSTANCE Taking";
    assert_value(
        "implicit",
        &modules,
        imports,
        "<<D, Taken, J!Taken>>",
        "<<1, 1, 1>>",
    );
    let given = ("Given", "CONSTANT c\nTaken == c");
    let within = (
        "Within",
        "EXTENDS Two\nI == INSTANCE Given WITH c <- D\nOfWithin == I!Taken",
    );
    let modules = [ONE, TWO, given, within];
    let imports = "EXTENDS One, Within\nVARIABLE out\nINSTANCE Given WITH c <- D";
    assert_value(
        "explicit",
        &modules,
        imports,
        "<<Taken, OfWithin>>",
        "<<1, 2>>",
    );
}

/// Two instances of one module with other substitutions make two definitions, and so does an
/// instance inside of an imported module.
#[test]
fn instances_with_substitutions_make_definitions_of_their_own() {
    let given = ("Given", "CONSTANT c\nTaken == c");
    let of_seven = ("Seven", "INSTANCE Given WITH c <- 7\nOfSeven == Taken");
    let modules = [given, of_seven];
    let imports = "VARIABLE out\nINSTANCE Given WITH c <- 3\nINSTANCE Seven";
    assert_value(
        "copies",
        &modules,
        imports,
        "<<Taken, OfSeven>>",
        "<<3, 7>>",
    );
    let imports = "EXTENDS Seven\nVARIABLE out\nINSTANCE Given WITH c <- 3";
    assert_value(
        "extended_copy",
        &modules,
        imports,
        "<<Taken, OfSeven>>",
        "<<7, 7>>",
    );
}

/// Operators with arguments and infix operators are kept apart as well, and the cfg replaces
/// the definition that the root sees, for the modules that see it too.
#[test]
fn operators_and_replacements_follow_the_same_rule() {
    let first = (
        "First",
        "Op(p) == <<1, p>>\na ++ b == <<1, a, b>>\nOfFirst == <<Op(0), 0 ++ 0>>",
    );
    let second = (
        "Second",
        "Op(p) == <<2, p>>\na ++ b == <<2, a, b>>\nOfSecond == <<Op(0), 0 ++ 0>>",
    );
    let imports = "EXTENDS First, Second\nVARIABLE out";
    let value = "<<Op(5), 5 ++ 6, OfFirst, OfSecond>>";
    let expected =
        "<<<<1, 5>>, <<1, 5, 6>>, <<<<1, 0>>, <<1, 0, 0>>>>, <<<<2, 0>>, <<2, 0, 0>>>>>>";
    assert_value("operators", &[first, second], imports, value, expected);
    let imports = "EXTENDS One, Two\nVARIABLE out\nNine == 9";
    let value = "<<D, UsesOne, UsesTwo>>";
    let replacement = "CONSTANT D <- Nine";
    assert_value_with(
        "replaced",
        &[ONE, TWO],
        imports,
        replacement,
        value,
        "<<9, 9, 2>>",
    );
}

/// A `LOCAL` definition is not what its module shows: it leaves the others of that name in
/// conflict, and hides what an instance of its module brings in.
#[test]
fn a_local_definition_is_not_shown() {
    let hiding = ("Hiding", "LOCAL D == 0\nUsesHiding == D");
    let first = ("First", "EXTENDS Hiding, One");
    let second = ("Second", "EXTENDS Hiding, Two");
    let modules = [ONE, TWO, hiding, first, second];
    for (name, imports, expected) in [
        (
            "local_one",
            "INSTANCE First\nINSTANCE Second",
            "<<1, 0, 1, 2>>",
        ),
        (
            "local_two",
            "INSTANCE Second\nINSTANCE First",
            "<<2, 0, 1, 2>>",
        ),
    ] {
        let imports = format!("VARIABLE out\n{imports}");
        let value = "<<D, UsesHiding, UsesOne, UsesTwo>>";
        assert_value(name, &modules, &imports, value, expected);
    }
    let hiding = ("Hiding", "LOCAL D == 0\nINSTANCE Two\nUsesHiding == D");
    let own = ("Own", "EXTENDS Hiding\nD == 1\nUsesOwn == D");
    let third = ("Third", "D == 3\nUsesThird == D");
    assert_value(
        "local_hides",
        &[TWO, hiding, own, third],
        "EXTENDS Own, Third\nVARIABLE out",
        "<<D, UsesHiding, UsesOwn, UsesThird, UsesTwo>>",
        "<<1, 0, 1, 3, 2>>",
    );
}

/// A `LOCAL INSTANCE` before another import of the name hides that one from the modules
/// importing its module, which then see the next one, also through a cfg replacement scoped to
/// the module of a hidden definition. All values are TLC's.
#[test]
fn a_name_from_a_local_instance_is_not_shown() {
    let three = ("Three", "D == 3\nUsesThree == D");
    let hiding = (
        "Hiding",
        "LOCAL INSTANCE One\nINSTANCE Two\nUsesHiding == D",
    );
    let extending = ("Hiding", "EXTENDS Two\nLOCAL INSTANCE One\nUsesHiding == D");
    let between = (
        "Between",
        "INSTANCE Hiding\nINSTANCE Three\nUsesBetween == D",
    );
    let imports = "VARIABLE out\nINSTANCE Hiding\nINSTANCE Three";
    let value = "<<D, UsesHiding>>";
    for (name, module, expected) in [
        ("local_instance", hiding, "<<3, 1>>"),
        ("local_instance_after", extending, "<<2, 2>>"),
    ] {
        assert_value(name, &[ONE, TWO, three, module], imports, value, expected);
    }
    let modules = [ONE, TWO, three, hiding, between];
    assert_value(
        "local_instance_between",
        &modules,
        "VARIABLE out\nI == INSTANCE Between\nINSTANCE Between",
        "<<D, UsesHiding, UsesBetween, I!D, I!UsesBetween>>",
        "<<3, 1, 3, 3, 3>>",
    );
    assert_value(
        "local_instance_around",
        &modules,
        "EXTENDS Hiding\nVARIABLE out\n---- MODULE Inner ----\nINSTANCE Three\n\
         Both == <<D, UsesHiding>>\n====\nI == INSTANCE Inner",
        "<<I!Both, I!D>>",
        "<<<<3, 1>>, 3>>",
    );
    let written = ("Hiding", "LOCAL D == 1\nINSTANCE Two\nUsesHiding == D");
    let uses = [
        ("ExtendsTwo", "EXTENDS Two\nSeesTwo == D"),
        ("ExtendsThree", "EXTENDS Three\nSeesThree == D"),
    ];
    for (kind, module) in [("written", written), ("instanced", hiding)] {
        for (target, expected) in [("Two", "<<3, 1, 9, 3>>"), ("Three", "<<9, 1, 2, 9>>")] {
            assert_value_with(
                &format!("hidden_{kind}_{target}"),
                &[ONE, TWO, three, module, uses[0], uses[1]],
                "EXTENDS Hiding, Three, ExtendsTwo, ExtendsThree\nVARIABLE out\nNine == 9",
                &format!("CONSTANT D <- [{target}] Nine"),
                "<<D, UsesHiding, SeesTwo, SeesThree>>",
                expected,
            );
        }
    }
}

/// A standard module takes part in the rule: its operator counts where it is imported first,
/// and a `LOCAL INSTANCE` of it hides one that comes later. All values are TLC's.
#[test]
fn a_standard_module_can_be_the_first() {
    let one = ("OneJoin", "f \\o g == 1");
    let two = ("TwoJoin", "f \\o g == 2");
    let after = (
        "After",
        "EXTENDS Sequences\nINSTANCE OneJoin\nUsesAfter == <<3>> \\o <<4>>",
    );
    let hiding = (
        "Hiding",
        "LOCAL INSTANCE Sequences\nINSTANCE OneJoin\nUsesHiding == <<3>> \\o <<4>>",
    );
    let before = (
        "Before",
        "INSTANCE OneJoin\nINSTANCE Sequences\nUsesBefore == <<3>> \\o <<4>>",
    );
    let modules = [one, two, after, hiding, before];
    for (name, imports, uses, expected) in [
        (
            "after",
            "INSTANCE After\nINSTANCE TwoJoin",
            "UsesAfter",
            "<<<<3, 4>>, <<3, 4>>>>",
        ),
        (
            "hiding",
            "INSTANCE Hiding\nINSTANCE TwoJoin",
            "UsesHiding",
            "<<2, <<3, 4>>>>",
        ),
        (
            "before",
            "INSTANCE Before\nINSTANCE TwoJoin",
            "UsesBefore",
            "<<1, 1>>",
        ),
        (
            "root",
            "INSTANCE Sequences\nINSTANCE Before",
            "UsesBefore",
            "<<<<3, 4>>, 1>>",
        ),
    ] {
        let value = format!("<<<<3>> \\o <<4>>, {uses}>>");
        let imports = format!("VARIABLE out\n{imports}");
        assert_value(
            &format!("standard_{name}"),
            &modules,
            &imports,
            &value,
            expected,
        );
    }
}

/// A module file named like a standard module stands for it, so it brings in the operators that
/// it defines and no others, with the meaning it gives them. All values are TLC's except those of
/// "with", "extending" and "instancing", where TLC's Java override of `\o` in Sequences ignores
/// the definition.
#[test]
fn a_file_replaces_a_standard_module() {
    let one = ("OneJoin", "f \\o g == 1");
    let two = ("TwoJoin", "f \\o g == 2");
    let hiding = ("Hiding", "LOCAL INSTANCE Sequences\nINSTANCE OneJoin");
    let value = "<<3>> \\o <<4>>";
    for (name, file, imports, expected) in [
        (
            "without",
            "Other == 3",
            "INSTANCE Sequences\nINSTANCE OneJoin",
            "1",
        ),
        (
            "local",
            "LOCAL f \\o g == 5",
            "INSTANCE Sequences\nINSTANCE OneJoin",
            "1",
        ),
        (
            "hiding",
            "Other == 3",
            "INSTANCE Hiding\nINSTANCE TwoJoin",
            "1",
        ),
        (
            "with",
            "f \\o g == 5",
            "INSTANCE Sequences\nINSTANCE OneJoin",
            "5",
        ),
        (
            "extending",
            "EXTENDS TwoJoin",
            "INSTANCE Sequences\nINSTANCE OneJoin",
            "2",
        ),
        (
            "instancing",
            "INSTANCE TwoJoin",
            "INSTANCE Sequences\nINSTANCE OneJoin",
            "2",
        ),
        (
            "instancing_locally",
            "LOCAL INSTANCE TwoJoin",
            "INSTANCE Sequences\nINSTANCE OneJoin",
            "1",
        ),
        (
            "hiding_extending",
            "EXTENDS OneJoin",
            "INSTANCE Hiding\nINSTANCE TwoJoin",
            "2",
        ),
    ] {
        let modules = [one, two, hiding, ("Sequences", file)];
        let imports = format!("VARIABLE out\n{imports}");
        assert_value(&format!("file_{name}"), &modules, &imports, value, expected);
    }
}

/// What the modules around a nested module import comes before what it instances itself, and
/// after what it extends. All values are TLC's.
#[test]
fn a_nested_module_sees_the_standard_module_around_it() {
    let one = ("OneJoin", "f \\o g == 1");
    for (name, around, inside, expected) in [
        (
            "extends",
            "EXTENDS Sequences",
            "INSTANCE OneJoin",
            "<<3, 4>>",
        ),
        (
            "instance",
            "INSTANCE Sequences",
            "INSTANCE OneJoin",
            "<<3, 4>>",
        ),
        (
            "local",
            "EXTENDS Sequences",
            "LOCAL INSTANCE OneJoin",
            "<<3, 4>>",
        ),
        ("extending", "INSTANCE Sequences", "EXTENDS OneJoin", "1"),
        ("nothing", "", "INSTANCE OneJoin", "1"),
        (
            "standard_inside",
            "EXTENDS OneJoin",
            "EXTENDS Sequences",
            "<<3, 4>>",
        ),
        (
            "standard_inside_instance",
            "INSTANCE OneJoin",
            "EXTENDS Sequences",
            "<<3, 4>>",
        ),
    ] {
        let imports = format!(
            "{around}\nVARIABLE out\n---- MODULE Inner ----\n{inside}\n\
             Joined == <<3>> \\o <<4>>\n====\nInside == INSTANCE Inner"
        );
        let name = format!("around_{name}");
        assert_value(&name, &[one], &imports, "Inside!Joined", expected);
    }
}

/// An infix constant that the module around a nested module extends is that constant in the
/// nested one, and what a sibling of the nested module sees around it is not a constant of the
/// sibling. All values are TLC's.
#[test]
fn a_nested_module_tells_constants_from_what_it_sees() {
    let sibling = "---- MODULE Sibling ----\nOther == 1\n====\n";
    let inner = |extends: &str| {
        format!(
            "---- MODULE Inner ----\nEXTENDS {extends}\nJoined == <<3>> \\o <<4>>\n====\n\
             Inside == INSTANCE Inner"
        )
    };
    let around = format!("EXTENDS Declaring\n{}", inner("Naturals"));
    let modules = [
        ("TwoJoin", "f \\o g == 2"),
        ("Declaring", "CONSTANT _ \\o _"),
        ("Around", around.as_str()),
        (
            "Hiding",
            "LOCAL INSTANCE TwoJoin\n---- MODULE Hidden ----\nOther == 1\n====",
        ),
    ];
    for (name, imports, value, expected) in [
        (
            "constant",
            "VARIABLE out\nSeventy(a, b) == 70\nA == INSTANCE Around WITH \\o <- Seventy".into(),
            "A!Inside!Joined",
            "70",
        ),
        (
            "outermost",
            format!(
                "EXTENDS Naturals\nINSTANCE Sequences\nVARIABLE out\n\
                 ---- MODULE Between ----\nINSTANCE TwoJoin\n{sibling}{}\n====\n\
                 B == INSTANCE Between",
                inner("Sibling")
            ),
            "B!Inside!Joined",
            "<<3, 4>>",
        ),
        (
            "sibling",
            format!(
                "EXTENDS TwoJoin\nVARIABLE out\n{sibling}{}",
                inner("Sequences, Sibling")
            ),
            "Inside!Joined",
            "<<3, 4>>",
        ),
        (
            "hidden",
            format!(
                "EXTENDS Sequences, Hiding\nVARIABLE out\n{}",
                inner("Hidden")
            ),
            "Inside!Joined",
            "<<3, 4>>",
        ),
    ] {
        assert_value(
            &format!("constants_{name}"),
            &modules,
            &imports,
            value,
            expected,
        );
    }
}

/// The definitions kept for the imported modules are neither counted nor taken for a use of
/// the predicate that the root sees.
#[test]
fn the_other_definitions_are_not_reported() {
    let dir = std::env::temp_dir().join("tla_name_conflicts_reported");
    std::fs::create_dir_all(&dir).unwrap();
    for (module, text) in [
        ("First", "VARIABLE x\nSafe == x = 0"),
        ("Second", "VARIABLE x\nSafe == x = 1"),
        (
            "Spec",
            "EXTENDS First, Second\nInit == x = 2\nNext == UNCHANGED x",
        ),
    ] {
        let text = format!("---- MODULE {module} ----\n{text}\n====\n");
        std::fs::write(dir.join(format!("{module}.tla")), text).unwrap();
    }
    let run = |args: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_tla"))
            .arg("Spec.tla")
            .args(args)
            .current_dir(&dir)
            .output()
            .unwrap();
        String::from_utf8_lossy(&[output.stdout, output.stderr].concat()).into_owned()
    };
    let (checked, validated) = (run(&[]), run(&["--validate"]));
    let _ = std::fs::remove_dir_all(&dir);
    assert!(checked.contains("not being checked: Safe."), "{checked}");
    assert!(validated.contains("Definitions: 3 declared"), "{validated}");
}
