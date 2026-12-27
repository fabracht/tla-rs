//! What reads the search, with `TLCGet` or a register, is read where TLC reads it: at each
//! use of a constant the cfg replaces by such a definition (#790), and for each copy of a
//! state that one step generates, in a constraint (#787) or a property (#564). The counts and
//! verdicts are TLC's.

use std::path::PathBuf;
use std::process::{Command, Output};

const HOLDS: i32 = 0;
const ASSUMPTION_VIOLATED: i32 = 10;
const INVARIANT_VIOLATED: i32 = 12;
const PROPERTY_VIOLATED: i32 = 13;
const EVALUATION_ERROR: i32 = 75;
const CONFIG_ERROR: i32 = 151;

const ENGINES: [&str; 2] = ["walker", "inference"];

const LEVELS: &str = "---- MODULE Levels ----
EXTENDS Integers, TLC, TLCExt
CONSTANTS c, d
VARIABLE x
Level == TLCGet(\"level\")
Early == Level < 3
Later == c + 1
Stored == TLCGetOrDefault(1, 0)
Unset == TLCGet(1)
Sets == TLCSet(1, 5)
Three == 3
Instanced == INSTANCE Low WITH limit <- c
Given(limit) == INSTANCE Low
FromInstance == Given(0)!Level
FromArgument == Given(Level)!Limit
FromBinders == Given(1)!Binders
Same(v) == v
OwnValue == Level + c
OwnThroughOther == Level + d
OwnLater == IF Level < 3 THEN 1 ELSE c
OwnInArgument == IF Level < 3 THEN 1 ELSE Same(c)
OwnInInstance == IF Level < 3 THEN 1 ELSE Instanced!Limit
OwnInGiven == IF Level < 3 THEN 1 ELSE Given(c)!Limit
OwnInLet == LET I == INSTANCE Low WITH limit <- c IN IF Level < 3 THEN 1 ELSE I!Limit
OwnCondition == Early \\/ c
Init == x = 0
Up == x < 5 /\\ x' = x + 1
ToLevel == x < 5 /\\ x' \\in {c, c + 1}
Store == x < 5 /\\ TLCSet(1, x) /\\ x' = c + 1
SetAgain == x < 2 /\\ TLCSet(1, 0) /\\ c /\\ x' = x + 1
Small == c < 3
SmallNext == d < 4
SmallInstance == Instanced!Within
IsSet == x = 0 \\/ TLCGet(1) = 5
FirstThree == x < 3
AlwaysSmall == [](c < 3)
SmallSteps == [][c < 2]_x
Value == c
Reaches == <>(x > c)
Fair == Init /\\ [][Up]_x /\\ WF_x(Up)
ASSUME TLCGetOrDefault(1, 0) = 0
====
";

const LOW: &str = "---- MODULE Low ----
EXTENDS Integers, TLC
CONSTANT limit
Three == 100
Level == limit + TLCGet(\"level\")
Limit == limit
Shifted(c) == c + 0
Binders == LET d == 0 IN CHOOSE c \\in 0..9 : Shifted(c) = TLCGet(\"level\") + d
Within == \\E Early \\in {Three} : limit < 3
====
";

const COPIES: &str = "---- MODULE Copies ----
EXTENDS Integers, TLC
VARIABLES x, h
Init == x = 0 /\\ h = 0 /\\ TLCSet(1, 0) /\\ TLCSet(2, 0)
InitTwice == h = 0 /\\ \\E n \\in 1..2 : TLCSet(1, n) /\\ x = 0
Up == x < 3 /\\ x' = x + 1 /\\ h' = h
Twice == /\\ h' = h
         /\\ \\/ x = 0 /\\ \\E n \\in 1..2 : TLCSet(1, n) /\\ x' = 1
            \\/ x = 1 /\\ TLCSet(2, TLCGet(2) + 1) /\\ x' = 1 + TLCGet(2)
Repeated == x < 6 /\\ h' = h /\\ \\E n \\in 1..4 : x' = x + (IF n = 3 THEN 2 ELSE 1)
Ways == \\/ x < 3 /\\ \\E n \\in 1..2 : TLCSet(1, n) /\\ x' = x + 1 /\\ h' = h
        \\/ x < 3 /\\ h = 0 /\\ TLCSet(1, 2) /\\ h' = 1 /\\ x' = x
        \\/ x = 3 /\\ TLCSet(1, 2) /\\ UNCHANGED <<x, h>>
Fair == Init /\\ [][Ways]_<<x, h>> /\\ WF_<<x, h>>(Ways)
Register == TLCGet(1)
Counter(k) == INSTANCE Reads
SecondCopy == x = 0 \\/ Register = 2
SecondByInstance == x = 0 \\/ Counter(1)!Next = 3
SecondStep == Register' = 2
FirstCopy == x > 0 \\/ Register = 1
ThirdGenerated == x < 2 \\/ TLCGet(\"generated\") % 3 = 1
Small == x < 2
Position == x
Either == x < 1 /\\ h' = h /\\ \\E n \\in 1..3 : x' \\in {0, 1}
ShortRuns == TLCGet(\"level\") < 9
StaysLow == <>[](x < 2)
NeverThree == <>[](x # 3)
====
";

const READS: &str = "---- MODULE Reads ----
EXTENDS Integers, TLC
CONSTANT k
Next == TLCGet(1) + k
====
";

/// The outcome of `tla` for the first of `modules` with each state generation engine.
fn outcomes(
    name: &str,
    modules: &[(&str, &str)],
    cfg: &str,
    options: &[&str],
) -> Vec<(String, Output)> {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("search_reads_{name}"));
    std::fs::create_dir_all(&dir).unwrap();
    for (module, source) in modules {
        std::fs::write(dir.join(format!("{module}.tla")), source).unwrap();
    }
    let root = modules[0].0;
    std::fs::write(dir.join(format!("{root}.cfg")), cfg).unwrap();
    ENGINES
        .map(|engine| {
            let output = Command::new(env!("CARGO_BIN_EXE_tla"))
                .arg(format!("{root}.tla"))
                .args(options)
                .env("TLA_ENGINE", engine)
                .current_dir(&dir)
                .output()
                .unwrap();
            (format!("{name} {engine}"), output)
        })
        .into()
}

fn assert_outcome(
    name: &str,
    modules: &[(&str, &str)],
    cfg: &str,
    exit_code: i32,
    counts: Option<(usize, usize)>,
) {
    for (run, output) in outcomes(name, modules, cfg, &["--max-states", "1000"]) {
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            output.status.code(),
            Some(exit_code),
            "{run}: {stdout}{stderr}"
        );
        if let Some((generated, distinct)) = counts {
            let found = format!("{generated} states generated, {distinct} distinct states found");
            assert!(stdout.contains(&found), "{run}: {stdout}");
        }
    }
}

/// Checks `Levels` with `replaced` as the cfg's replacement of `c`.
fn assert_levels(
    name: &str,
    replaced: &str,
    directives: &str,
    exit_code: i32,
    counts: Option<(usize, usize)>,
) {
    let cfg = format!("CONSTANT c <- {replaced}\nCHECK_DEADLOCK FALSE\n{directives}\n");
    let modules = [("Levels", LEVELS), ("Low", LOW)];
    assert_outcome(name, &modules, &cfg, exit_code, counts);
}

/// The constant is read in every place a definition can use it, and where the cfg names it.
#[test]
fn a_replaced_constant_is_read_at_each_use() {
    let up = "CONSTANT d = 0\nINIT Init\nNEXT Up\n";
    for (name, replaced, directives, exit_code, counts) in [
        (
            "invariant",
            "Level",
            "INVARIANT Small",
            INVARIANT_VIOLATED,
            (3, 3),
        ),
        (
            "instance",
            "Level",
            "INVARIANT SmallInstance",
            INVARIANT_VIOLATED,
            (3, 3),
        ),
        (
            "from_instance",
            "FromInstance",
            "INVARIANT Small",
            INVARIANT_VIOLATED,
            (3, 3),
        ),
        (
            "from_argument",
            "FromArgument",
            "INVARIANT Small",
            INVARIANT_VIOLATED,
            (3, 3),
        ),
        (
            "from_binders",
            "FromBinders",
            "INVARIANT Small",
            INVARIANT_VIOLATED,
            (3, 3),
        ),
        ("constraint", "Level", "CONSTRAINT Small", HOLDS, (3, 2)),
        (
            "action_constraint",
            "Level",
            "ACTION_CONSTRAINT Small",
            HOLDS,
            (4, 3),
        ),
        (
            "view",
            "Level",
            "VIEW Value\nINVARIANT FirstThree",
            INVARIANT_VIOLATED,
            (4, 4),
        ),
        (
            "always",
            "Level",
            "PROPERTY AlwaysSmall",
            INVARIANT_VIOLATED,
            (3, 3),
        ),
        (
            "steps",
            "Level",
            "PROPERTY SmallSteps",
            PROPERTY_VIOLATED,
            (3, 3),
        ),
        (
            "named_invariant",
            "Early",
            "INVARIANT c",
            INVARIANT_VIOLATED,
            (3, 3),
        ),
        ("named_constraint", "Early", "CONSTRAINT c", HOLDS, (3, 2)),
        ("named_view", "Level", "VIEW c", HOLDS, (6, 6)),
        ("postcondition", "Early", "POSTCONDITION c", HOLDS, (6, 6)),
    ] {
        let directives = format!("{up}{directives}");
        assert_levels(name, replaced, &directives, exit_code, Some(counts));
    }
}

#[test]
fn a_step_reads_the_replaced_constant() {
    for (name, replaced, next, counts) in [
        ("next", "Level", "ToLevel", (11, 6)),
        ("register", "Stored", "Store", (6, 6)),
    ] {
        let directives = format!("CONSTANT d = 0\nINIT Init\nNEXT {next}");
        assert_levels(name, replaced, &directives, HOLDS, Some(counts));
    }
}

/// The definition of `d` uses `c`, which the cfg replaces before or after it.
#[test]
fn a_constant_defined_by_a_replaced_one_is_read_at_each_use() {
    let behavior = "INIT Init\nNEXT Up\nINVARIANT SmallNext\nCHECK_DEADLOCK FALSE\n";
    for (name, constants) in [
        ("after", "CONSTANT c <- Level\nCONSTANT d <- Later\n"),
        ("before", "CONSTANT d <- Later\nCONSTANT c <- Level\n"),
    ] {
        assert_outcome(
            name,
            &[("Levels", LEVELS), ("Low", LOW)],
            &format!("{constants}{behavior}"),
            INVARIANT_VIOLATED,
            Some((3, 3)),
        );
    }
}

/// As in TLC, the definition must have a value before the search, and a register it sets
/// there is not kept: the `ASSUME` finds none, and the step sets it again.
#[test]
fn a_replacing_definition_is_evaluated_before_the_search_too() {
    let up = "CONSTANT d = 0\nINIT Init\nNEXT Up";
    assert_levels("unset", "Unset", up, CONFIG_ERROR, None);
    assert_levels("sets", "Sets", up, HOLDS, Some((6, 6)));
    let again = "CONSTANT d = 0\nINIT Init\nNEXT SetAgain\nINVARIANT IsSet";
    assert_levels("sets_again", "Sets", again, HOLDS, Some((3, 3)));
}

/// `ASSUME` reads level 0. A value given on the command line or by a sweep replaces the
/// definition, so a liveness property can use the constant, which cannot read the search.
#[test]
fn a_replaced_constant_has_a_value_outside_the_search() {
    let assumes = LEVELS.replace("TLCGetOrDefault(1, 0) = 0\n=", "c = 1\n=");
    let modules = [("Levels", assumes.as_str()), ("Low", LOW)];
    let cfg = "CONSTANT c <- Level\nCONSTANT d = 0\nINIT Init\nNEXT Up\nCHECK_DEADLOCK FALSE\n";
    assert_outcome("assume", &modules, cfg, ASSUMPTION_VIOLATED, None);
    let cfg = "CONSTANT c <- Level\nCONSTANT d = 0\nSPECIFICATION Fair\nINVARIANT Small\n\
        PROPERTY Reaches\nCHECK_DEADLOCK FALSE\n";
    let modules = [("Levels", LEVELS), ("Low", LOW)];
    assert_outcome("refused", &modules, cfg, CONFIG_ERROR, None);
    for (name, options) in [("given", ["-c", "c=1"]), ("swept", ["--sweep", "c=1;2"])] {
        for (run, output) in outcomes(name, &modules, cfg, &options) {
            let stdout = String::from_utf8_lossy(&output.stdout);
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert_eq!(output.status.code(), Some(HOLDS), "{run}: {stdout}{stderr}");
            assert!(!stdout.contains("violated"), "{run}: {stdout}");
        }
    }
}

/// Only the argument of the instance reads the search, and nothing in its module does.
#[test]
fn an_argument_of_an_instance_reads_the_search() {
    let holder = "---- MODULE Holder ----\nCONSTANT held\nHeld == held\n====\n";
    let root = |definitions: &str| {
        format!(
            "---- MODULE Root ----\nEXTENDS Integers, TLC\n{definitions}\nVARIABLE x\n\
            Given(held) == INSTANCE Holder\nLevel == Given(TLCGet(\"level\"))!Held\n\
            Init == x = 0 /\\ TLCSet(1, 0)\n\
            Next == x < 3 /\\ \\E n \\in 1..2 : TLCSet(1, n) /\\ x' = x + 1\n\
            Second == x = 0 \\/ Given(TLCGet(1))!Held = 2\n====\n"
        )
    };
    let behavior = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let constant = root("CONSTANT c\nSmall == c < 3");
    let modules = [("Root", constant.as_str()), ("Holder", holder)];
    let cfg = format!("{behavior}CONSTANT c <- Level\nINVARIANT Small\n");
    let counts = Some((4, 3));
    assert_outcome("argument", &modules, &cfg, INVARIANT_VIOLATED, counts);
    let plain = root("");
    let modules = [("Root", plain.as_str()), ("Holder", holder)];
    let cfg = format!("{behavior}CONSTRAINT Second\n");
    assert_outcome("argument_copies", &modules, &cfg, HOLDS, Some((7, 4)));
}

/// Evaluating such a constant would never end, at once or from some level on: TLC stops with
/// a StackOverflowError when it gets there. It is refused also where a directive names it.
#[test]
fn a_constant_that_its_own_replacement_uses_is_refused() {
    let small = "INVARIANT Small";
    for (name, replaced, other, directive) in [
        ("own_value", "OwnValue", "= 0", small),
        ("own_through_other", "OwnThroughOther", "<- Later", small),
        ("own_through_both", "OwnThroughOther", "<- OwnValue", small),
        ("own_later", "OwnLater", "= 0", small),
        ("own_in_argument", "OwnInArgument", "= 0", small),
        ("own_in_instance", "OwnInInstance", "= 0", small),
        ("own_in_given", "OwnInGiven", "= 0", small),
        ("own_in_let", "OwnInLet", "= 0", small),
        ("own_invariant", "OwnCondition", "= 0", "INVARIANT c"),
        ("own_constraint", "OwnCondition", "= 0", "CONSTRAINT c"),
        ("own_property", "OwnCondition", "= 0", "PROPERTY c"),
    ] {
        let cfg = format!(
            "CONSTANT c <- {replaced}\nCONSTANT d {other}\nINIT Init\nNEXT Up\n{directive}\n"
        );
        let modules = [("Levels", LEVELS), ("Low", LOW)];
        for (run, output) in outcomes(name, &modules, &cfg, &["--max-states", "1000"]) {
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert_eq!(output.status.code(), Some(CONFIG_ERROR), "{run}: {stderr}");
            let refused = stderr.contains("reads the search and uses 'c' itself");
            assert!(refused, "{run}: {stderr}");
        }
    }
}

/// Neither the `VIEW` nor the `CONSTRAINT` changes between two copies, and all of them are
/// counted.
#[test]
fn copies_are_counted_with_a_view_and_a_constraint_on_the_level() {
    let cfg = "INIT Init\nNEXT Either\nVIEW Position\nCONSTRAINT ShortRuns\n\
        CHECK_DEADLOCK FALSE\n";
    let modules = [("Copies", COPIES), ("Reads", READS)];
    assert_outcome("counted", &modules, cfg, HOLDS, Some((7, 2)));
}

/// A constraint that reads a register or a statistic is asked about each copy of a
/// successor or an initial state, since what it reads can change between two of them.
#[test]
fn a_constraint_is_asked_about_each_copy_of_a_state() {
    for (name, behavior, conditions, exit_code, counts) in [
        (
            "second",
            "INIT Init\nNEXT Twice",
            "CONSTRAINT SecondCopy",
            HOLDS,
            (4, 3),
        ),
        (
            "second_violates",
            "INIT Init\nNEXT Twice",
            "CONSTRAINT SecondCopy\nINVARIANT Small",
            INVARIANT_VIOLATED,
            (4, 3),
        ),
        (
            "second_by_instance",
            "INIT Init\nNEXT Twice",
            "CONSTRAINT SecondByInstance",
            HOLDS,
            (4, 3),
        ),
        (
            "second_step",
            "INIT Init\nNEXT Twice",
            "ACTION_CONSTRAINT SecondStep",
            HOLDS,
            (4, 3),
        ),
        (
            "initial",
            "INIT InitTwice\nNEXT Up",
            "CONSTRAINT FirstCopy",
            HOLDS,
            (5, 4),
        ),
        (
            "generated",
            "INIT Init\nNEXT Repeated",
            "CONSTRAINT ThirdGenerated",
            HOLDS,
            (21, 6),
        ),
    ] {
        let cfg = format!("{behavior}\n{conditions}\nCHECK_DEADLOCK FALSE\n");
        let modules = [("Copies", COPIES), ("Reads", READS)];
        assert_outcome(name, &modules, &cfg, exit_code, Some(counts));
    }
}

/// A liveness property is checked on the states that only a later copy leads to, also when a
/// `VIEW` leaves some of them out of the search.
#[test]
fn liveness_reaches_the_states_of_a_later_copy() {
    for (view, counts) in [("", (18, 8)), ("VIEW Position\n", (11, 4))] {
        for property in ["StaysLow", "NeverThree"] {
            let cfg = format!(
                "SPECIFICATION Fair\nCONSTRAINT SecondCopy\n{view}PROPERTY {property}\nCHECK_DEADLOCK FALSE\n"
            );
            let name = format!("{property}_{}", view.len());
            let modules = [("Copies", COPIES), ("Reads", READS)];
            assert_outcome(&name, &modules, &cfg, PROPERTY_VIOLATED, Some(counts));
        }
    }
}

const STEPS: &str = r#"---- MODULE Steps ----
EXTENDS Integers, TLC, TLCExt
CONSTANTS c, Members
VARIABLE x
Counted == TLCGetOrDefault(1, 0)
Register == TLCGet(1)
Init == x = 0 /\ TLCSet(1, 0)
InitTwice == \E n \in 1..2 : TLCSet(1, n) /\ x = n
InitCopies == \E n \in 1..2 : TLCSet(1, n) /\ x \in {0, 1}
Choice == x = 0 /\ x' \in {1, 2} /\ TLCSet(1, x')
Up == x < 3 /\ \E n \in 1..3 : TLCSet(1, n) /\ x' = x + 1
Stay == x' = x
StayOrUp == Stay \/ (x < 2 /\ x' = x + 1)
Fails == \/ x' = x + 1 /\ TLCSet(1, 1)
         \/ x' = 1 \div 0
Reads(limit) == INSTANCE Never
InitSet == x = {} /\ TLCSet(1, 0)
Add == \E m \in Members \ x : TLCSet(1, TLCGet(1) + 1) /\ x' = x \cup {m}
Renamings == Permutations(Members)
Parity == x % 2
AtStart == x < 1
Within == x < 2
FirstCopy == TLCGet(1) = 1
FewSteps == TLCGet(1) < 3
IsLast == [][TLCGet(1) = x']_x
NotFirst == [][TLCGet(1) # 1]_x
NotSecond == [][TLCGet(1) # 2]_x
NotThird == [][TLCGet(1) # 3]_x
NotFifth == [][TLCGet(1) # 5]_x
NoneOf == \A n \in {5, 2} : [][TLCGet(1) # n]_x
ByInstance == Reads(2)!Never
Replaced == [][c # 2]_x
Primed == [][Register' # 2]_x
NotSixth == [][TLCGet("generated") # 6]_x
NotToTwo == [][x' # 2]_(IF TLCGet(1) = 1 THEN 0 ELSE x)
ThirdFromOdd == [][TLCGet(1) # 3 \/ x # 1]_x
Counts == [][TLCSet(1, TLCGet(1) + 1)]_x
Divides == [][1 \div (2 - TLCGet(1)) # 7]_x
StartsAtCopy == TLCGet(1) = x
StartsFirst == TLCGet(1) = 1
StartsLater == TLCGet(1) # 1
InitOverlap == x \in {0} \/ x \in {0, 1}
FewGenerated == x = 0 \/ TLCGet("generated") < 3
Both == TLCGet(1) = x /\ [][TLCGet(1) # 3]_x
====
"#;

const NEVER: &str = "---- MODULE Never ----
EXTENDS Integers, TLC
CONSTANT limit
VARIABLE x
Never == [][TLCGet(1) # limit]_x
====
";

/// The exit status and the output of `Steps` with each engine.
fn steps(name: &str, directives: &str, options: &[&str]) -> Vec<(String, Option<i32>, String)> {
    let cfg = format!(
        "{directives}\nCHECK_DEADLOCK FALSE\nCONSTANT c <- Counted\nCONSTANT Members = {{p, q, r}}\n"
    );
    let name = format!("steps_{name}");
    outcomes(&name, &[("Steps", STEPS), ("Never", NEVER)], &cfg, options)
        .into_iter()
        .map(|(run, output)| {
            let text = [output.stdout, output.stderr].concat();
            let text = String::from_utf8_lossy(&text).into_owned();
            (run, output.status.code(), text)
        })
        .collect()
}

/// A run of `Steps` as TLC does it: its name, the cfg directives, the exit status, what is
/// reported as violated, and the states generated and distinct, which are not printed when an
/// initial state violates something.
type StepsCase<'a> = (&'a str, &'a str, i32, &'a str, Option<(usize, usize)>);

fn assert_steps(cases: &[StepsCase<'_>]) {
    for (name, directives, exit_code, violated, counts) in cases {
        for (run, status, text) in steps(name, directives, &["--max-states", "1000"]) {
            assert_eq!(status, Some(*exit_code), "{run}: {text}");
            assert!(text.contains(violated), "{run}: {text}");
            if let Some((generated, distinct)) = counts {
                let found =
                    format!("{generated} states generated, {distinct} distinct states found");
                assert!(text.contains(&found), "{run}: {text}");
            }
        }
    }
}

/// An action property is asked about each copy of a successor right after it is generated,
/// before a later one changes what the property reads.
#[test]
fn an_action_property_is_asked_about_each_copy_of_a_successor() {
    assert_steps(&[
        (
            "later_value",
            "INIT Init\nNEXT Choice\nPROPERTY IsLast",
            HOLDS,
            "",
            Some((3, 3)),
        ),
        (
            "middle_copy",
            "INIT Init\nNEXT Up\nPROPERTY NotSecond",
            PROPERTY_VIOLATED,
            "NotSecond is violated",
            Some((3, 2)),
        ),
        (
            "quantified",
            "INIT Init\nNEXT Up\nPROPERTY NoneOf",
            PROPERTY_VIOLATED,
            "NoneOf is violated",
            Some((3, 2)),
        ),
        (
            "instance",
            "INIT Init\nNEXT Up\nPROPERTY ByInstance",
            PROPERTY_VIOLATED,
            "ByInstance is violated",
            Some((3, 2)),
        ),
        (
            "replaced",
            "INIT Init\nNEXT Up\nPROPERTY Replaced",
            PROPERTY_VIOLATED,
            "Replaced is violated",
            Some((3, 2)),
        ),
        (
            "primed",
            "INIT Init\nNEXT Up\nPROPERTY Primed",
            PROPERTY_VIOLATED,
            "Primed is violated",
            Some((3, 2)),
        ),
        (
            "generated",
            "INIT Init\nNEXT Up\nPROPERTY NotSixth",
            PROPERTY_VIOLATED,
            "NotSixth is violated",
            Some((6, 3)),
        ),
        (
            "subscript",
            "INIT Init\nNEXT Up\nPROPERTY NotToTwo",
            PROPERTY_VIOLATED,
            "NotToTwo is violated",
            Some((6, 3)),
        ),
        (
            "view",
            "INIT Init\nNEXT Up\nVIEW Parity\nPROPERTY ThirdFromOdd",
            PROPERTY_VIOLATED,
            "ThirdFromOdd is violated",
            Some((7, 2)),
        ),
        (
            "symmetry",
            "INIT InitSet\nNEXT Add\nSYMMETRY Renamings\nPROPERTY NotFifth",
            PROPERTY_VIOLATED,
            "NotFifth is violated",
            Some((6, 3)),
        ),
    ]);
}

/// The constraint comes before the invariants and these before the properties, of which
/// `A` comes before the subscript, and the first violation ends the step.
#[test]
fn a_step_is_checked_in_the_order_of_tlc() {
    assert_steps(&[
        (
            "outside",
            "INIT Init\nNEXT Up\nCONSTRAINT Within\nPROPERTY ThirdFromOdd",
            PROPERTY_VIOLATED,
            "ThirdFromOdd is violated",
            Some((7, 2)),
        ),
        (
            "outside_copy",
            "INIT Init\nNEXT Up\nACTION_CONSTRAINT FirstCopy\nPROPERTY NotSecond",
            PROPERTY_VIOLATED,
            "NotSecond is violated",
            Some((3, 2)),
        ),
        (
            "before_invariant",
            "INIT Init\nNEXT Up\nINVARIANT Within\nPROPERTY NotThird",
            PROPERTY_VIOLATED,
            "NotThird is violated",
            Some((4, 2)),
        ),
        (
            "after_invariant",
            "INIT Init\nNEXT Up\nINVARIANT AtStart\nPROPERTY NotFirst",
            INVARIANT_VIOLATED,
            "Invariant 0 (AtStart) violated",
            Some((2, 2)),
        ),
        (
            "before_plain",
            "INIT Init\nNEXT Up\nPROPERTY NotThird NotToTwo",
            PROPERTY_VIOLATED,
            "NotThird is violated",
            Some((4, 2)),
        ),
        (
            "stuttering",
            "INIT Init\nNEXT StayOrUp\nINVARIANT FewSteps\nPROPERTY Counts",
            INVARIANT_VIOLATED,
            "Invariant 0 (FewSteps) violated",
            Some((5, 3)),
        ),
        (
            "before_error",
            "INIT Init\nNEXT Up\nPROPERTY NotSecond Divides",
            PROPERTY_VIOLATED,
            "NotSecond is violated",
            Some((3, 2)),
        ),
        (
            "before_next_error",
            "INIT Init\nNEXT Fails\nPROPERTY NotFirst",
            PROPERTY_VIOLATED,
            "NotFirst is violated",
            Some((2, 2)),
        ),
    ]);
}

/// The part of a property on the initial states is asked about each as it is generated.
#[test]
fn an_initial_property_is_asked_about_each_state_as_it_is_generated() {
    assert_steps(&[
        (
            "init_each",
            "INIT InitTwice\nNEXT Stay\nPROPERTY StartsAtCopy",
            HOLDS,
            "",
            Some((4, 2)),
        ),
        (
            "init_repeat",
            "INIT InitCopies\nNEXT Stay\nPROPERTY StartsFirst",
            HOLDS,
            "",
            Some((6, 2)),
        ),
        (
            "init_outside",
            "INIT InitCopies\nNEXT Stay\nCONSTRAINT AtStart\nPROPERTY StartsFirst",
            PROPERTY_VIOLATED,
            "StartsFirst is violated",
            None,
        ),
        (
            "init_and_step",
            "INIT InitTwice\nNEXT Up\nPROPERTY Both",
            PROPERTY_VIOLATED,
            "Both is violated",
            Some((5, 2)),
        ),
    ]);
}

/// An invariant is asked about each initial state as it is generated.
#[test]
fn an_invariant_is_asked_about_each_initial_state_as_it_is_generated() {
    assert_steps(&[
        (
            "invariant_each",
            "INIT InitTwice\nNEXT Stay\nINVARIANT StartsAtCopy",
            HOLDS,
            "",
            Some((4, 2)),
        ),
        (
            "invariant_first",
            "INIT InitTwice\nNEXT Stay\nINVARIANT StartsLater",
            INVARIANT_VIOLATED,
            "Invariant 0 (StartsLater) violated",
            None,
        ),
        (
            "invariant_generated",
            "INIT InitOverlap\nNEXT Stay\nINVARIANT FewGenerated",
            INVARIANT_VIOLATED,
            "Invariant 0 (FewGenerated) violated",
            None,
        ),
    ]);
}

#[test]
fn the_violations_of_each_copy_are_counted() {
    for (run, status, text) in steps(
        "continued",
        "INIT Init\nNEXT Up\nPROPERTY NotSecond NotFirst\nINVARIANT Within",
        &["--continue"],
    ) {
        assert_eq!(status, Some(INVARIANT_VIOLATED), "{run}: {text}");
        for count in ["NotSecond: 3", "NotFirst: 3", "Within: 2"] {
            assert!(text.contains(count), "{run}: {text}");
        }
    }
}

#[test]
fn an_error_of_a_property_on_a_later_copy_is_reported() {
    for options in [&["--max-states", "1000"][..], &["--continue"]] {
        let directives = "INIT Init\nNEXT Up\nPROPERTY Divides";
        for (run, status, text) in steps("error", directives, options) {
            assert_eq!(status, Some(EVALUATION_ERROR), "{run}: {text}");
            assert!(text.contains("an action PROPERTY"), "{run}: {text}");
        }
    }
}
