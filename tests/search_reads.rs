//! What reads the search, with `TLCGet` or a register, is read where TLC reads it: at each
//! use of a constant the cfg replaces by such a definition (#790), and for each copy of a
//! state that one step generates, in a constraint (#787) or a property (#564). A definition
//! that sets a register is walked at each use (#803), and a formula is not taken for a
//! definition with the same body (#561). The counts and verdicts are TLC's.

use std::path::PathBuf;
use std::process::{Command, Output};

const HOLDS: i32 = 0;
const ASSUMPTION_VIOLATED: i32 = 10;
const INVARIANT_VIOLATED: i32 = 12;
const PROPERTY_VIOLATED: i32 = 13;
const STEP_ERROR: i32 = 75;
const INVARIANT_ERROR: i32 = 76;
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
Positive == Level >= 0
Recorded == TLCSet(1, 2) \\/ FALSE
Init == x = 0
Often == \\A i, j \\in 1..40 : c
OftenInit == Often /\\ Init
Up == x < 5 /\\ x' = x + 1
OftenUp == Often /\\ Up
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

/// `F` and `Applied` are constant operators, which the cfg replaces too.
const OPERATORS: &str = "---- MODULE Operators ----
EXTENDS Integers, TLC, TLCExt
CONSTANTS c, F(_)
VARIABLE x
Level == TLCGet(\"level\")
Plain(n) == n
AddLevel(n) == Level + n
AddRegister(n) == TLCGet(1) + n
AddLater(n) == IF Level < 3 THEN 1 ELSE c
First(a, b) == a
Apply(G(_)) == G(0)
Called == F(1)
Passed == Apply(F)
IsEarly == F(0) < 3
ByWith(n) == INSTANCE Holds WITH H <- AddLevel
ByWithReplaced(n) == INSTANCE Holds WITH H <- F
ByArgument(H(_), n) == INSTANCE Holds
Registers(n) == INSTANCE Holds WITH H <- AddRegister
Quiet(n) == INSTANCE Holds WITH H <- Plain
Unnamed == INSTANCE Holds WITH H <- F, n <- 0
FromWith == ByWith(0)!Get
FromReplaced == ByWithReplaced(1)!Get
FromArgument == ByArgument(AddLevel, 0)!Get
FromNamed == Unnamed!Get
FromLet == LET I(n) == INSTANCE Holds WITH H <- F IN I(1)!Get
OwnBranch == IF Level >= 0 THEN Level ELSE c
OwnBefore == IF Level < 1 THEN c ELSE Level
OwnLet == LET unused == c IN Level
OwnLetValue == LET unused == c IN 7
OwnArgument == First(Level, c)
OwnParameter == ByWith(First(0, c))!Get
OwnTwice == IF Level < 3 THEN 1 ELSE First(1, c) + First(1, c) + c + c
OwnSet == IF Level < 3 THEN 1 ELSE CHOOSE n \\in {c} \\cup 0..c : TRUE
OwnUntilSet == IF TLCGetOrDefault(1, 0) > 0 THEN 1 ELSE IF TLCSet(1, 1) THEN c ELSE 0
NotRandom == IF Quiet(1)!Get = 1 THEN RandomElement(1..1000000) ELSE 0
Init == x = 0 /\\ TLCSet(1, 0) /\\ TLCSet(2, 0)
Up == x < 5 /\\ x' = x + 1
ToConstant == x < 5 /\\ x' \\in {c, c + 1}
Twice == \\/ x = 0 /\\ \\E n \\in 1..2 : TLCSet(1, n) /\\ x' = 1
         \\/ x = 1 /\\ TLCSet(2, TLCGet(2) + 1) /\\ x' = 1 + TLCGet(2)
Small == c < 3
SameValue == c = c
FirstTwo == x < 2
FirstThree == x < 3
SetAgain == TLCSet(1, 0) /\\ c = 1
ByWithSecond == x = 0 \\/ Registers(0)!Get = 2
ByArgumentSecond == x = 0 \\/ ByArgument(AddRegister, 0)!Get = 2
====
";

const HOLDS_MODULE: &str = "---- MODULE Holds ----
CONSTANTS H(_), n
Get == H(n)
====
";

/// `Next` and `Init` of the cfg are `Step` or `Before` with one of the definitions.
const SETTERS: &str = "---- MODULE Setters ----
EXTENDS Integers, TLC, Shared
CONSTANT c
VARIABLE x
Either == TLCSet(1, 1) \\/ TLCSet(1, 2)
Chained == Either
Within == 1 < 2 /\\ Either
From(a) == TLCSet(1, a) \\/ TLCSet(1, a + 1)
Applied == From(1)
Local == LET L == TLCSet(1, 1) \\/ TLCSet(1, 2) IN L
Some == \\E i \\in {1, 2} : TLCSet(1, i)
Branch == IF 1 < 2 THEN Either ELSE FALSE
Chosen == CASE 1 < 2 -> Either [] OTHER -> FALSE
Implied == TRUE => Either
Printed == TLCSet(1, 1) \\/ (PrintT(\"set\") /\\ TLCSet(1, 2))
Checked == TLCSet(1, 1) \\/ (Assert(TRUE, \"set\") /\\ TLCSet(1, 2))
LastWitness == \\E i \\in {1, 2} : i = 2 \\/ TLCSet(1, i)
Named == INSTANCE Given WITH n <- 1
Parameterized(n) == INSTANCE Given
ByName == Named!Set
ByParameter == Parameterized(1)!Set
Unset == TRUE \\/ TLCSet(1, 2)
UnsetWithin == 1 < 2 /\\ (TRUE \\/ TLCSet(1, 2))
UnsetOver == TRUE \\/ Either
UnsetWitness == 1 < 2 /\\ \\E i \\in {1, 2} : i = 1 \\/ TLCSet(1, i)
UnsetGuarded == (1 > 2 /\\ TLCSet(1, 2)) \\/ TRUE
UnsetByName == Named!Unset
UnsetOverInstance == 1 < 2 /\\ (TRUE \\/ Named!Set)
UnsetOverBoolean == \\A b \\in BOOLEAN : TRUE \\/ TLCSet(1, 2)
UnsetIfNamed == IF Named!Itself = 1 THEN TRUE \\/ TLCSet(1, 2) ELSE FALSE
RECURSIVE Even(_), Odd(_)
Even(k) == IF k = 0 THEN TRUE ELSE Odd(k - 1)
Odd(k) == IF k = 0 THEN FALSE ELSE Even(k - 1)
UnsetOverRecursion == \\A i \\in {2} : Even(i) \\/ TLCSet(1, 2)
UnsetOverExtended == 1 < 2 /\\ (TRUE \\/ Extended)
BesideUnset == TLCSet(1, 1) \\/ Unset
UnsetBesideExtended == 1 < 2 /\\ (TRUE \\/ (Extended /\\ 2 < 1) \\/ TLCSet(1, 2))
OnlyPrints == 1 < 2 /\\ (PrintT(\"a\") \\/ PrintT(\"b\"))
UsesReplaced == c
UsesReplacedWithin == 1 < 2 /\\ c
Renames == Unset
OfReplaced == INSTANCE Given WITH n <- c
p ++ q == p \\/ q
Joined == TLCSet(1, 1) ++ TLCSet(1, 2)
JoinedUnset == (1 < 2 \\/ TLCSet(1, 2)) ++ FALSE
Init == x = 0 /\\ TLCSet(1, 0)
Small == x < 2
Always == x < 9
Counted == TLCGet(1) < 9
Second == x < 3 /\\ ENABLED (Either /\\ TLCGet(1) = 2 /\\ x' = 7) /\\ x' = x + 1
SecondAfter == x < 3 /\\ ENABLED (x' = 7 /\\ Either /\\ TLCGet(1) = 2) /\\ x' = x + 1
After == x < 1 /\\ x' = x + 1 /\\ @
Afterwards == x < 3 /\\ x' = x + 1 /\\ Either
Advance == x < 2 /\\ Either /\\ x' = x + TLCGet(1)
Fair == Init /\\ [][Advance]_x /\\ WF_x(Advance)
Reaches == <>(x >= 3)
Step == @ /\\ x < 3 /\\ x' = TLCGet(1)
Count == @ /\\ TLCSet(1, TLCGet(1) + 1) /\\ x < 3 /\\ x' = TLCGet(1)
Before == TLCSet(1, 0) /\\ @ /\\ x = TLCGet(1)
Unnamed == (x < 3 /\\ (@ \\/ x' = 1) /\\ x' = TLCGet(1)) \\/ (x = 7 /\\ x' = x)
Stay == UNCHANGED x
====
";

const SHARED: &str = "---- MODULE Shared ----
EXTENDS Integers, TLC
Extended == TLCSet(1, 1) \\/ TLCSet(1, 2)
====
";

const GIVEN: &str = "---- MODULE Given ----
EXTENDS Integers, TLC
CONSTANT n
Set == TLCSet(1, n) \\/ TLCSet(1, n + 1)
Unset == TRUE \\/ TLCSet(1, n + 1)
Itself == n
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

/// Such a constant is an error where its evaluation does not end: before the search, or from
/// some level on, where TLC stops with a StackOverflowError.
#[test]
fn a_constant_that_its_own_replacement_uses_fails_where_it_does_not_end() {
    let small = "INVARIANT Small";
    for (name, replaced, other, directive, exit_code) in [
        ("own_value", "OwnValue", "= 0", small, CONFIG_ERROR),
        (
            "own_other",
            "OwnThroughOther",
            "<- Later",
            small,
            CONFIG_ERROR,
        ),
        (
            "own_both",
            "OwnThroughOther",
            "<- OwnValue",
            small,
            CONFIG_ERROR,
        ),
        ("own_plain", "Later", "= 0", small, CONFIG_ERROR),
        ("own_later", "OwnLater", "= 0", small, INVARIANT_ERROR),
        (
            "own_argument",
            "OwnInArgument",
            "= 0",
            small,
            INVARIANT_ERROR,
        ),
        (
            "own_instance",
            "OwnInInstance",
            "= 0",
            small,
            INVARIANT_ERROR,
        ),
        ("own_given", "OwnInGiven", "= 0", small, INVARIANT_ERROR),
        ("own_let", "OwnInLet", "= 0", small, INVARIANT_ERROR),
        (
            "own_invariant",
            "OwnCondition",
            "= 0",
            "INVARIANT c",
            INVARIANT_ERROR,
        ),
        (
            "own_constraint",
            "OwnCondition",
            "= 0",
            "CONSTRAINT c",
            STEP_ERROR,
        ),
        (
            "own_action",
            "OwnCondition",
            "= 0",
            "ACTION_CONSTRAINT c",
            STEP_ERROR,
        ),
        (
            "own_steps",
            "OwnLater",
            "= 0",
            "PROPERTY SmallSteps",
            STEP_ERROR,
        ),
    ] {
        let cfg = format!(
            "CONSTANT c <- {replaced}\nCONSTANT d {other}\nINIT Init\nNEXT Up\n{directive}\n"
        );
        let modules = [("Levels", LEVELS), ("Low", LOW)];
        assert_uses_itself(name, &modules, &cfg, exit_code);
    }
}

fn assert_uses_itself(name: &str, modules: &[(&str, &str)], cfg: &str, exit_code: i32) {
    for (run, output) in outcomes(name, modules, cfg, &["--max-states", "1000"]) {
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(exit_code), "{run}: {stderr}");
        let is_explained = stderr.contains("itself, and its evaluation does not end");
        assert!(is_explained, "{run}: {stderr}");
    }
}

/// Checks `Operators` with `directives` as the end of the cfg.
fn assert_operators(name: &str, directives: &str, exit_code: i32, counts: (usize, usize)) {
    let modules = [("Operators", OPERATORS), ("Holds", HOLDS_MODULE)];
    let cfg = format!("{directives}\nCHECK_DEADLOCK FALSE\n");
    assert_outcome(name, &modules, &cfg, exit_code, Some(counts));
}

/// The operator is a constant operator the cfg replaces, or is passed to an instance or to
/// another operator by its name.
#[test]
fn a_replaced_constant_reads_the_search_through_an_operator() {
    for (name, constants, behavior, exit_code, counts) in [
        (
            "called",
            "c <- Called\nF <- AddLevel",
            "NEXT Up\nINVARIANT Small",
            INVARIANT_VIOLATED,
            (2, 2),
        ),
        (
            "with",
            "c <- FromWith\nF <- Plain",
            "NEXT Up\nINVARIANT Small",
            INVARIANT_VIOLATED,
            (3, 3),
        ),
        (
            "with_step",
            "c <- FromWith\nF <- Plain",
            "NEXT ToConstant",
            HOLDS,
            (11, 6),
        ),
        (
            "with_replaced",
            "c <- FromReplaced\nF <- AddLevel",
            "NEXT Up\nINVARIANT Small",
            INVARIANT_VIOLATED,
            (2, 2),
        ),
        (
            "named_instance",
            "c <- FromNamed\nF <- AddLevel",
            "NEXT Up\nINVARIANT Small",
            INVARIANT_VIOLATED,
            (3, 3),
        ),
        (
            "let_instance",
            "c <- FromLet\nF <- AddLevel",
            "NEXT Up\nINVARIANT Small",
            INVARIANT_VIOLATED,
            (2, 2),
        ),
        (
            "view_by_operator",
            "c <- Called\nF <- AddLevel",
            "NEXT Up\nVIEW c\nINVARIANT FirstThree",
            INVARIANT_VIOLATED,
            (4, 4),
        ),
        (
            "invariant_by_operator",
            "c <- IsEarly\nF <- AddLevel",
            "NEXT Up\nINVARIANT c",
            INVARIANT_VIOLATED,
            (3, 3),
        ),
    ] {
        let cfg = format!("CONSTANTS {constants}\nINIT Init\n{behavior}");
        assert_operators(name, &cfg, exit_code, counts);
    }
}

/// TLC takes the level for a constant when it is reached only through an operator given as an
/// argument, and evaluates it once.
#[test]
fn an_operator_given_as_an_argument_is_read_at_each_use() {
    for (name, constants, counts) in [
        ("passed", "c <- Passed\nF <- AddLevel", (3, 3)),
        ("argument_operator", "c <- FromArgument\nF <- Plain", (3, 3)),
    ] {
        let cfg = format!("CONSTANTS {constants}\nINIT Init\nNEXT Up\nINVARIANT Small");
        assert_operators(name, &cfg, INVARIANT_VIOLATED, counts);
    }
}

#[test]
fn a_constraint_reads_a_register_through_an_operator_of_an_instance() {
    for constraint in ["ByWithSecond", "ByArgumentSecond"] {
        let cfg =
            format!("CONSTANTS c = 0\nF <- Plain\nINIT Init\nNEXT Twice\nCONSTRAINT {constraint}");
        assert_operators(constraint, &cfg, HOLDS, (4, 3));
        let name = format!("{constraint}_violates");
        let cfg = format!("{cfg}\nINVARIANT FirstTwo");
        assert_operators(&name, &cfg, INVARIANT_VIOLATED, (4, 3));
    }
}

/// The definition names the constant, and has a value without it.
#[test]
fn a_replacement_that_does_not_evaluate_the_constant_itself_is_no_error() {
    let small = "NEXT Up\nINVARIANT Small";
    for (name, replaced, behavior, exit_code, counts) in [
        ("branch", "OwnBranch", small, INVARIANT_VIOLATED, (3, 3)),
        ("before", "OwnBefore", small, INVARIANT_VIOLATED, (3, 3)),
        ("let", "OwnLet", small, INVARIANT_VIOLATED, (3, 3)),
        (
            "let_value",
            "OwnLetValue",
            "NEXT Up\nINVARIANT SameValue",
            HOLDS,
            (6, 6),
        ),
        ("unused", "OwnArgument", small, INVARIANT_VIOLATED, (3, 3)),
        (
            "parameter",
            "OwnParameter",
            small,
            INVARIANT_VIOLATED,
            (3, 3),
        ),
        (
            "until_set",
            "OwnUntilSet",
            "NEXT Up\nINVARIANT SetAgain",
            HOLDS,
            (6, 6),
        ),
    ] {
        let cfg = format!("CONSTANTS c <- {replaced}\nF <- Plain\nINIT Init\n{behavior}");
        let name = format!("no_need_{name}");
        assert_operators(&name, &cfg, exit_code, counts);
    }
}

/// 1,600 uses of the constant that follow one another in a conjunction are not nested. TLC
/// ends the search with these steps with a StackOverflowError.
#[test]
fn a_constant_can_be_used_many_times_in_a_conjunction() {
    for (name, replaced, behavior) in [
        ("often_init", "Positive", "INIT OftenInit\nNEXT Up"),
        ("often_step", "Recorded", "INIT Init\nNEXT OftenUp"),
    ] {
        let cfg =
            format!("CONSTANT c <- {replaced}\nCONSTANT d = 0\n{behavior}\nCHECK_DEADLOCK FALSE\n");
        let modules = [("Levels", LEVELS), ("Low", LOW)];
        assert_outcome(name, &modules, &cfg, HOLDS, Some((6, 6)));
    }
}

/// One that uses itself several times fails as soon as the others.
#[test]
fn a_constant_that_uses_itself_through_an_operator_fails_where_it_does_not_end() {
    let modules = [("Operators", OPERATORS), ("Holds", HOLDS_MODULE)];
    for (name, constants) in [
        ("called", "c <- Called\nF <- AddLater"),
        ("passed", "c <- Passed\nF <- AddLater"),
        ("named", "c <- FromNamed\nF <- AddLater"),
        ("given", "c <- FromReplaced\nF <- AddLater"),
        ("let", "c <- FromLet\nF <- AddLater"),
        ("twice", "c <- OwnTwice\nF <- Plain"),
        ("set", "c <- OwnSet\nF <- Plain"),
    ] {
        let cfg = format!("CONSTANTS {constants}\nINIT Init\nNEXT Up\nINVARIANT Small\n");
        let name = format!("operator_{name}");
        assert_uses_itself(&name, &modules, &cfg, INVARIANT_ERROR);
    }
}

/// The instance reads the search, and the definition of the constant calls another one.
#[test]
fn an_instance_that_the_definition_does_not_use_does_not_matter() {
    let unrelated = "Counter(k) == INSTANCE Reads\nInit ==";
    let root = OPERATORS.replacen("Init ==", unrelated, 1);
    let modules = [
        ("Operators", root.as_str()),
        ("Holds", HOLDS_MODULE),
        ("Reads", READS),
    ];
    let cfg = "CONSTANTS c <- NotRandom\nF <- Plain\nINIT Init\nNEXT Up\nINVARIANT SameValue\n\
        CHECK_DEADLOCK FALSE\n";
    assert_outcome("one_random_value", &modules, cfg, HOLDS, Some((6, 6)));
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

/// Checks `Setters` with `used` as the definition that its `Step`, `Count` and `Before` use.
fn assert_setters(name: &str, used: &str, cfg: &str, exit_code: i32, counts: (usize, usize)) {
    let cfg = format!("CONSTANT c <- Either\n{cfg}");
    assert_replaced(name, used, &cfg, exit_code, counts);
}

/// [`assert_setters`] with a `cfg` that replaces `c`.
fn assert_replaced(name: &str, used: &str, cfg: &str, exit_code: i32, counts: (usize, usize)) {
    let setters = SETTERS.replace('@', used);
    let modules = [("Setters", &*setters), ("Shared", SHARED), ("Given", GIVEN)];
    let cfg = format!("CHECK_DEADLOCK FALSE\n{cfg}\n");
    assert_outcome(name, &modules, &cfg, exit_code, Some(counts));
}

/// Each disjunct of a definition that sets a register leads to a state of its own.
#[test]
fn a_step_takes_each_disjunct_of_a_definition_that_sets_a_register() {
    for used in [
        "Either",
        "Chained",
        "Within",
        "Applied",
        "Local",
        "Some",
        "Branch",
        "Chosen",
        "Implied",
        "Printed",
        "Checked",
        "ByName",
        "ByParameter",
        "Named!Set",
        "Parameterized(1)!Set",
        "Extended",
        "c",
    ] {
        let name = format!("set_{}", used.replace(['!', '(', ')'], "_"));
        let cfg = "INIT Init\nNEXT Step\nINVARIANT Small";
        assert_setters(&name, used, cfg, INVARIANT_VIOLATED, (3, 3));
    }
    let cfg = "INIT Init\nNEXT Step\nINVARIANT Small";
    assert_setters(
        "last_witness",
        "LastWitness",
        cfg,
        INVARIANT_VIOLATED,
        (4, 3),
    );
}

/// A definition whose evaluation sets no register has one value, also where a part of it
/// that is not reached would set one, and its disjuncts are not walked.
#[test]
fn a_definition_that_does_not_reach_a_register_has_one_value() {
    for used in [
        "Unset",
        "UnsetWithin",
        "UnsetOver",
        "UnsetWitness",
        "UnsetGuarded",
        "UnsetByName",
        "UnsetOverInstance",
        "UnsetOverBoolean",
        "UnsetIfNamed",
        "UnsetOverRecursion",
        "UnsetOverExtended",
    ] {
        let cfg = "INIT Init\nNEXT Step\nINVARIANT Small";
        assert_setters(&format!("one_value_{used}"), used, cfg, HOLDS, (2, 1));
        let cfg = "INIT Before\nNEXT Stay\nINVARIANT Small";
        assert_setters(&format!("initial_{used}"), used, cfg, HOLDS, (2, 1));
    }
    let cfg = "INIT Before\nNEXT Stay\nINVARIANT Small";
    assert_setters("initial_beside", "BesideUnset", cfg, HOLDS, (3, 1));
    let cfg = "INIT Init\nNEXT Count\nINVARIANT Always";
    assert_setters("prints", "OnlyPrints", cfg, HOLDS, (4, 4));
}

/// A constant that the cfg replaces has no value of its own: TLC walks the definition that
/// replaces it at each use, also in `Init`, until every variable is assigned.
#[test]
fn a_definition_that_replaces_a_constant_is_walked_at_each_use() {
    for (name, cfg, exit_code, counts) in [
        (
            "step",
            "INIT Init\nNEXT Step\nINVARIANT Small",
            INVARIANT_VIOLATED,
            (3, 2),
        ),
        ("initial", "INIT Before\nNEXT Stay", HOLDS, (4, 2)),
        ("assigned", "INIT Init\nNEXT After", HOLDS, (2, 2)),
    ] {
        let cfg = format!("CONSTANT c <- Unset\n{cfg}");
        assert_replaced(&format!("replaced_{name}"), "c", &cfg, exit_code, counts);
    }
}

/// A definition that uses the replaced constant is evaluated once, also through an instance,
/// and so is a definition that the one replacing it uses.
#[test]
fn a_definition_that_uses_a_replaced_constant_has_one_value() {
    for (used, replacement) in [
        ("UsesReplaced", "Unset"),
        ("UsesReplacedWithin", "Unset"),
        ("OfReplaced!Itself", "Unset"),
        ("c", "Renames"),
    ] {
        let name = used.replace('!', "_");
        for (from, behavior) in [
            ("step", "INIT Init\nNEXT Step"),
            ("initial", "INIT Before\nNEXT Stay"),
        ] {
            let cfg = format!("CONSTANT c <- {replacement}\nINVARIANT Small\n{behavior}");
            assert_replaced(&format!("{from}_{name}"), used, &cfg, HOLDS, (2, 1));
        }
    }
}

/// A formula written in an action is walked, also when a definition of the module has the
/// same body (#561).
#[test]
fn a_formula_equal_to_a_definition_is_walked() {
    for (name, used) in [
        ("disjunction", "(TRUE \\/ TLCSet(1, 2))"),
        ("conjunction", "(1 < 2 /\\ (TRUE \\/ TLCSet(1, 2)))"),
        (
            "extended",
            "(1 < 2 /\\ (TRUE \\/ (Extended /\\ 2 < 1) \\/ TLCSet(1, 2)))",
        ),
        ("local", "(LET G == 1 < 2 /\\ (TRUE \\/ TLCSet(1, 2)) IN G)"),
    ] {
        let step = "INIT Init\nNEXT Step\nINVARIANT Small";
        let name = format!("equal_{name}");
        assert_setters(&name, used, step, INVARIANT_VIOLATED, (3, 2));
        let initial = "INIT Before\nNEXT Stay";
        assert_setters(&format!("{name}_initial"), used, initial, HOLDS, (4, 2));
    }
}

/// An infix operator of the module is walked as an operator called by its name is.
#[test]
fn an_infix_operator_that_sets_a_register_is_walked() {
    let cfg = "INIT Init\nNEXT Step\nINVARIANT Small";
    for (name, used) in [
        ("infix", "Joined"),
        ("infix_written", "(TLCSet(1, 1) ++ TLCSet(1, 2))"),
    ] {
        assert_setters(name, used, cfg, INVARIANT_VIOLATED, (3, 3));
    }
    assert_setters(
        "infix_last",
        "(TLCSet(1, 2) ++ TLCSet(1, 1))",
        cfg,
        INVARIANT_VIOLATED,
        (2, 2),
    );
    assert_setters("infix_unset", "JoinedUnset", cfg, HOLDS, (2, 1));
}

/// The value of a definition is one disjunct beside others, one that primes a variable too.
#[test]
fn a_definition_with_one_value_is_one_disjunct() {
    let cfg = "INIT Init\nNEXT Unnamed\nINVARIANT Small";
    assert_setters("one_disjunct", "Unset", cfg, HOLDS, (2, 1));
}

/// A definition that prints does so when it is evaluated, once in a run.
#[test]
fn a_definition_that_prints_does_it_once() {
    let setters = SETTERS.replace('@', "OnlyPrints");
    let modules = [("Setters", &*setters), ("Shared", SHARED), ("Given", GIVEN)];
    let cfg = "CONSTANT c <- Either\nCHECK_DEADLOCK FALSE\nINIT Init\nNEXT Count\n";
    for (run, output) in outcomes("prints_once", &modules, cfg, &[]) {
        let shown = String::from_utf8_lossy(&output.stdout).into_owned()
            + &String::from_utf8_lossy(&output.stderr);
        assert_eq!(shown.matches("[Print]").count(), 1, "{run}: {shown}");
    }
}

/// `ENABLED` and fairness walk the definition as `Next` does. Once every variable is
/// assigned, the rest of `Next` is a condition, and its first true disjunct decides.
#[test]
fn a_definition_that_sets_a_register_is_walked_under_enabled_and_fairness() {
    for (name, cfg, exit_code, counts) in [
        (
            "enabled",
            "INIT Init\nNEXT Second\nINVARIANT Small",
            INVARIANT_VIOLATED,
            (3, 3),
        ),
        (
            "enabled_after",
            "INIT Init\nNEXT SecondAfter\nINVARIANT Small",
            INVARIANT_VIOLATED,
            (3, 3),
        ),
        (
            "fair",
            "SPECIFICATION Fair\nPROPERTY Reaches",
            PROPERTY_VIOLATED,
            (5, 4),
        ),
        (
            "assigned",
            "INIT Init\nNEXT Afterwards\nINVARIANT Counted",
            HOLDS,
            (4, 4),
        ),
    ] {
        assert_setters(name, "Either", cfg, exit_code, counts);
    }
}

const STEPS: &str = r#"---- MODULE Steps ----
EXTENDS Integers, Sequences, TLC, TLCExt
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
QueueAtFirst == [][TLCGet("queue") # 1 \/ TLCGet(1) # 1]_x
LevelAtSecond == [][TLCGet("level") # 1 \/ TLCGet(1) # 2]_x
TraceAtSecond == [][Len(Trace) # 1 \/ TLCGet(1) # 2]_x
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

/// A property reads the statistics of the step it is asked about: the level and the trace of the
/// state the step starts from, and the queue without the successor.
#[test]
fn an_action_property_reads_the_statistics_of_its_step() {
    assert_steps(&[
        (
            "queue",
            "INIT Init\nNEXT Up\nPROPERTY QueueAtFirst",
            HOLDS,
            "",
            Some((10, 4)),
        ),
        (
            "level",
            "INIT Init\nNEXT Up\nPROPERTY LevelAtSecond",
            PROPERTY_VIOLATED,
            "LevelAtSecond is violated",
            Some((3, 2)),
        ),
        (
            "trace",
            "INIT Init\nNEXT Up\nPROPERTY TraceAtSecond",
            PROPERTY_VIOLATED,
            "TraceAtSecond is violated",
            Some((3, 2)),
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
            assert_eq!(status, Some(STEP_ERROR), "{run}: {text}");
            assert!(text.contains("an action PROPERTY"), "{run}: {text}");
        }
    }
}

/// A cfg replacement for one module gives the root's definition of the same name, which
/// uses a definition of a copy of an instanced module, back as written.
#[test]
fn a_replacement_scoped_to_a_module_keeps_the_definitions_a_copy_uses() {
    for (name, next) in [
        ("scoped_plain", "x < 2 /\\ x' = x + 1 /\\ E = 3"),
        (
            "scoped_prints",
            "PrintT(x) /\\ x < 2 /\\ x' = x + 1 /\\ E = 3",
        ),
    ] {
        let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("search_reads_{name}"));
        std::fs::create_dir_all(&dir).unwrap();
        let root = format!(
            "---- MODULE Root ----\nEXTENDS Integers, TLC\nVARIABLE x\nZr == TRUE\n\
             I == INSTANCE B\nINSTANCE A WITH k <- 2\nInit == x = 0\nNext == {next}\n====\n"
        );
        let a = "---- MODULE A ----\nEXTENDS Integers\nCONSTANT k\nF(a) == a + 1\nW == F(k)\n\
                 E == W\n====\n";
        let b = "---- MODULE B ----\nE == TRUE\n====\n";
        let cfg = "CONSTANT E <- [B] Zr\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
        for (file, text) in [
            ("Root.tla", root.as_str()),
            ("A.tla", a),
            ("B.tla", b),
            ("Root.cfg", cfg),
        ] {
            std::fs::write(dir.join(file), text).unwrap();
        }
        for engine in ENGINES {
            let output = Command::new(env!("CARGO_BIN_EXE_tla"))
                .arg("Root.tla")
                .env("TLA_ENGINE", engine)
                .current_dir(&dir)
                .output()
                .unwrap();
            let text = String::from_utf8_lossy(&output.stdout);
            assert_eq!(output.status.code(), Some(HOLDS), "{name} {engine}: {text}");
            assert!(text.contains(" 3 distinct"), "{name} {engine}: {text}");
        }
    }
}

/// A definition beside the operator of a parameterized instance, which is taken to have a side
/// effect, has one value: its witnesses lead to no successors of their own.
#[test]
fn a_definition_beside_a_parameterized_instance_has_one_value() {
    let modules = [
        (
            "Beside",
            "---- MODULE Beside ----
EXTENDS Integers
VARIABLE x
I(k) == INSTANCE Whether
D == \\A i \\in {1, 2, 3} : \\E b \\in {1, 2} : b > 0
Init == x = 0
Next == D /\\ I(1)!Op /\\ x < 2 /\\ x' = x + 1
====
",
        ),
        (
            "Whether",
            "---- MODULE Whether ----
EXTENDS Integers
CONSTANT k
Op == k = 1
====
",
        ),
    ];
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    assert_outcome("beside_parameterized", &modules, cfg, 0, Some((3, 3)));
}

/// What the walker knows of a definition does not depend on formulas equal to its body, and one
/// that uses an operator of an instance has one value, unless a `LET` declares the instance and
/// its module shows a definition that TLC takes for no constant.
#[test]
fn a_definition_that_uses_an_instance_is_told_from_an_equal_formula() {
    let walked = (INVARIANT_VIOLATED, (3, 2));
    let one_value = (HOLDS, (2, 1));
    let equal = "TRUE \\/ J!Set";
    let guarded = "1 = 1 /\\ (TRUE \\/ J!Set)";
    let of_let = "(LET K == INSTANCE Sets IN K!Holds) \\/ TLCSet(1, 2)";
    let of_plain_let = "(LET K == INSTANCE Plain IN K!Holds) \\/ TLCSet(1, 2)";
    let of_setting_let = "(LET K == INSTANCE Setting IN K!Holds) \\/ TLCSet(1, 2)";
    let of_getting_let = "(LET K == INSTANCE Getting IN K!Holds) \\/ TLCSet(1, 2)";
    let of_counting_let = "(LET K == INSTANCE Counting IN K!Holds) \\/ TLCSet(1, 2)";
    let over_let = "LET K == INSTANCE Sets IN 1 < 2 /\\ (TRUE \\/ K!Set)";
    for (name, definition, used, constant, (exit_code, counts)) in [
        ("equal", equal, "(TRUE \\/ J!Set)", "c = 1", walked),
        ("named", equal, "D", "c = 1", one_value),
        ("guarded", guarded, "D", "c = 1", one_value),
        ("replacing", guarded, "c", "c <- D", walked),
        ("let", of_let, "D", "c = 1", walked),
        ("plain_let", of_plain_let, "D", "c = 1", one_value),
        ("setting_let", of_setting_let, "D", "c = 1", one_value),
        ("getting_let", of_getting_let, "D", "c = 1", walked),
        ("counting_let", of_counting_let, "D", "c = 1", walked),
        ("over_let", over_let, "D", "c = 1", walked),
        (
            "of_imported",
            "Same(1, 1) \\/ TLCSet(1, 2)",
            "D",
            "c = 1",
            one_value,
        ),
    ] {
        let root = format!(
            "---- MODULE Root ----\nEXTENDS Integers, TLC, Imported\nCONSTANT c\nVARIABLE x\n\
             J == INSTANCE Sets\nD == {definition}\nInit == x = 0 /\\ TLCSet(1, 0)\n\
             Next == x < 3 /\\ {used} /\\ x' = TLCGet(1)\nInv == x < 2\n====\n"
        );
        let modules = [
            ("Root", root.as_str()),
            (
                "Sets",
                "---- MODULE Sets ----\nEXTENDS TLC\nSet == TLCSet(1, 2)\nHolds == TRUE\n====\n",
            ),
            ("Plain", "---- MODULE Plain ----\nHolds == TRUE\n====\n"),
            (
                "Setting",
                "---- MODULE Setting ----\nLOCAL INSTANCE TLC\nSet == TLCSet(1, 2)\n\
                 LOCAL Got == TLCGet(1)\nHolds == TRUE\n====\n",
            ),
            (
                "Getting",
                "---- MODULE Getting ----\nLOCAL INSTANCE TLC\nGot == TLCGet(1)\nHolds == TRUE\n\
                 ====\n",
            ),
            (
                "Counting",
                "---- MODULE Counting ----\nEXTENDS FiniteSets\nHolds == TRUE\n====\n",
            ),
            (
                "Imported",
                "---- MODULE Imported ----\nQ == INSTANCE Equality\nSame(a, b) == Q!Eq(a, b)\n\
                 ====\n",
            ),
            (
                "Equality",
                "---- MODULE Equality ----\nEq(a, b) == a = b\n====\n",
            ),
        ];
        let cfg = format!(
            "CONSTANT {constant}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n"
        );
        let name = format!("of_instance_{name}");
        assert_outcome(&name, &modules, &cfg, exit_code, Some(counts));
    }
}

/// An instance that a `LET` declares inside an instanced module is told by its module as one of
/// the root is, also through another instance and for one with parameters.
#[test]
fn a_let_instance_of_an_instanced_module_is_told_by_its_module() {
    let of = |module: &str| {
        format!(
            "---- MODULE Uses ----\nLOCAL INSTANCE TLC\n\
             D == (LET K == INSTANCE {module} IN K!Holds) \\/ TLCSet(1, 2)\n====\n"
        )
    };
    let next = "x < 3 /\\ I!D /\\ x' = TLCGet(1)";
    let init = "TLCSet(1, 0) /\\ I!D /\\ x = TLCGet(1)";
    let set = "x = 0 /\\ TLCSet(1, 0)";
    let walked = (INVARIANT_VIOLATED, Some((3, 2)));
    for (name, module, init, next, (exit_code, counts)) in [
        ("setting", "Setting", set, next, (HOLDS, Some((2, 1)))),
        ("getting", "Getting", set, next, walked),
        ("nested", "Nested", set, next, walked),
        (
            "init",
            "Getting",
            init,
            "x < 0 /\\ x' = x",
            (INVARIANT_VIOLATED, None),
        ),
    ] {
        let root = format!(
            "---- MODULE Root ----\nEXTENDS Integers, TLC\nVARIABLE x\nI == INSTANCE Uses\n\
             Init == {init}\nNext == {next}\nInv == x < 2\n====\n"
        );
        let uses = of(module);
        let modules = [
            ("Root", root.as_str()),
            ("Uses", uses.as_str()),
            (
                "Setting",
                "---- MODULE Setting ----\nLOCAL INSTANCE TLC\nSet == TLCSet(1, 2)\nHolds == TRUE\n\
                 ====\n",
            ),
            (
                "Getting",
                "---- MODULE Getting ----\nLOCAL INSTANCE TLC\nGot == TLCGet(1)\nHolds == TRUE\n\
                 ====\n",
            ),
            (
                "Nested",
                "---- MODULE Nested ----\nK2(q) == INSTANCE Getting\nHolds == TRUE\n====\n",
            ),
        ];
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        assert_outcome(&format!("of_uses_{name}"), &modules, cfg, exit_code, counts);
    }
}

/// A definition of an extended module that uses one of a module it instances without a name has
/// one value, as one that uses a definition of its own has.
#[test]
fn a_definition_over_an_unnamed_instance_of_an_extended_module_has_one_value() {
    for instance in ["INSTANCE Setter", "LOCAL INSTANCE Setter"] {
        let extended = format!(
            "---- MODULE Extended ----\nEXTENDS Integers, TLC\nVARIABLE x\n{instance}\n\
             Some == TRUE \\/ Set\nBoth == Some /\\ x < 9\n====\n"
        );
        let modules = [
            (
                "Root",
                "---- MODULE Root ----\nEXTENDS Integers, TLC, Extended\n\
                 Init == x = 0 /\\ TLCSet(1, 0)\nNext == x < 3 /\\ Both /\\ x' = TLCGet(1)\n\
                 Inv == x < 2\n====\n",
            ),
            ("Extended", extended.as_str()),
            (
                "Setter",
                "---- MODULE Setter ----\nLOCAL INSTANCE TLC\nSet == TLCSet(1, 2)\n====\n",
            ),
        ];
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let name = format!("over_{}", instance.replace(' ', "_"));
        assert_outcome(&name, &modules, cfg, HOLDS, Some((2, 1)));
    }
}

/// A definition that reaches an operator of an instance, or one defined later, through a
/// function, an infix operator or an argument has one value.
#[test]
fn a_definition_that_reaches_an_unknown_operator_has_one_value() {
    let of_instance = "Y == INSTANCE Plain\n";
    let defined_later = "RECURSIVE F(_)\n";
    let later = "F(n) == IF n = 0 THEN TRUE ELSE F(n - 1)\n";
    for (name, before, reaching, after, used) in [
        (
            "function",
            of_instance,
            "f[a \\in {1}] == Y!Eq(a, 1)\n",
            "",
            "f[1]",
        ),
        (
            "argument",
            of_instance,
            "H(a) == Y!Eq(a, 1)\nAp(G(_)) == G(1)\n",
            "",
            "Ap(H)",
        ),
        (
            "infix",
            of_instance,
            "a ++ b == Y!Eq(a, b)\n",
            "",
            "(1 ++ 1)",
        ),
        (
            "later",
            defined_later,
            "f[b \\in {1}] == F(b)\n",
            later,
            "f[1]",
        ),
    ] {
        let root = format!(
            "---- MODULE Root ----\nEXTENDS Integers, TLC\nVARIABLE x\n{before}{reaching}{after}\
             D == {used} \\/ TLCSet(1, 2)\nInit == x = 0 /\\ TLCSet(1, 0)\n\
             Next == x < 3 /\\ D /\\ x' = TLCGet(1)\nInv == x < 2\n====\n"
        );
        let modules = [
            ("Root", root.as_str()),
            ("Plain", "---- MODULE Plain ----\nEq(a, b) == a = b\n====\n"),
        ];
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        assert_outcome(
            &format!("reaching_{name}"),
            &modules,
            cfg,
            HOLDS,
            Some((2, 1)),
        );
    }
}

/// A caller of the library that does not merge the modules a specification uses has the side
/// effects of an instanced one all the same.
#[test]
fn a_library_run_has_the_side_effects_of_an_instanced_module() {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("search_reads_library");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Sets.tla"),
        "---- MODULE Sets ----\nEXTENDS TLC\nSet(n) == TLCSet(1, n)\n====\n",
    )
    .unwrap();
    let root = "---- MODULE Root ----\nEXTENDS Integers, TLC\nVARIABLE x\nJ == INSTANCE Sets\n\
         Init == x = 0 /\\ J!Set(0)\nNext == x < 3 /\\ (TRUE \\/ J!Set(2)) /\\ x' = TLCGet(1)\n\
         Inv == x < 2\n====\n";
    let spec = tla_checker::parser::parse(root).unwrap();
    let config = tla_checker::checker::CheckerConfig {
        spec_path: Some(dir.join("Root.tla")),
        quiet: true,
        ..Default::default()
    };
    let result = tla_checker::checker::check(&spec, &tla_checker::ast::Env::new(), &config);
    assert!(
        matches!(
            result,
            tla_checker::checker::CheckResult::InvariantViolation(..)
        ),
        "{result:?}"
    );
}
