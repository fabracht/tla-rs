//! `ENABLED` and fairness reached through instances, temporal operators that a `LET` defines
//! as infix, and what an extended module keeps to itself. All results are TLC's.

use std::process::Command;

const HOLDS: i32 = 0;
const ASSUMPTION_FAILS: i32 = 10;
const INVARIANT_VIOLATED: i32 = 12;
const PROPERTY_VIOLATED: i32 = 13;
const CONSTANT_REPLACEMENT_FAILS: i32 = 151;
const EVALUATION_FAILS: i32 = 75;

/// Checks that `check`, a line of the cfg about the root module, a counter `x` from 0 to 3
/// followed by `body`, gives the exit code `expected` on both engines.
fn assert_exit(name: &str, modules: &[(&str, &str)], body: &str, check: &str, expected: i32) {
    let root = format!(
        "VARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\n\
         Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\n{body}"
    );
    assert_root(name, modules, &root, check, expected);
}

fn assert_root(name: &str, modules: &[(&str, &str)], root: &str, check: &str, expected: i32) {
    for engine in ["walker", "inference"] {
        let dir = std::env::temp_dir().join(format!("tla_instance_enabled_{name}_{engine}"));
        std::fs::create_dir_all(&dir).unwrap();
        for (module, text) in modules.iter().chain(&[("Root", root)]) {
            let extends = match text.starts_with("EXTENDS") {
                true => "",
                false => "EXTENDS Naturals\n",
            };
            let text = format!("---- MODULE {module} ----\n{extends}{text}\n====\n");
            std::fs::write(dir.join(format!("{module}.tla")), text).unwrap();
        }
        let cfg = format!("SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n{check}\n");
        std::fs::write(dir.join("Root.cfg"), cfg).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_tla"))
            .arg("Root.tla")
            .env("TLA_ENGINE", engine)
            .current_dir(&dir)
            .output()
            .unwrap();
        let _ = std::fs::remove_dir_all(&dir);
        let text = String::from_utf8_lossy(&[output.stdout, output.stderr].concat()).into_owned();
        assert_eq!(
            output.status.code(),
            Some(expected),
            "{name} {engine}: {text}"
        );
    }
}

const SHOWS: (&str, &str) = ("Shows", "VARIABLE z\nZ == z");

/// `ENABLED` in the `WITH` of an instance that an instanced module declares is about that
/// module's variables, whatever they are mapped to (#716).
#[test]
fn enabled_in_the_with_of_a_nested_instance_is_about_its_module() {
    let step =
        "VARIABLE y\nJ == INSTANCE Shows WITH z <- IF ENABLED (y' = y + 1 /\\ y < 2) THEN 1 ELSE 0";
    let operator = "VARIABLE y\nUp(k) == y' = y + 1 /\\ y < k\n\
                    J == INSTANCE Shows WITH z <- IF ENABLED Up(2) THEN 1 ELSE 0";
    let parameter = "VARIABLE y\n\
                     J(k) == INSTANCE Shows WITH z <- IF ENABLED (y' = y + k /\\ y < k) THEN 1 ELSE 0";
    let between = (
        "Between",
        "VARIABLE v\nINSTANCE Mid WITH y <- v + 1\nR == J!Z",
    );
    for (name, mid, body, value, last) in [
        (
            "step",
            step,
            "I == INSTANCE Mid WITH y <- x + 0",
            "I!J!Z",
            1,
        ),
        (
            "operator",
            operator,
            "I == INSTANCE Mid WITH y <- x * 2",
            "I!J!Z",
            0,
        ),
        (
            "parameter",
            parameter,
            "I == INSTANCE Mid WITH y <- x + 1",
            "I!J(2)!Z",
            0,
        ),
        (
            "parameterized",
            step,
            "I(y) == INSTANCE Mid",
            "I(x + 1)!J!Z",
            0,
        ),
        ("unnamed", step, "INSTANCE Mid WITH y <- x + 1", "J!Z", 0),
        (
            "between",
            step,
            "I == INSTANCE Between WITH v <- x",
            "I!R",
            0,
        ),
    ] {
        let modules = [SHOWS, ("Mid", mid), between];
        let holds = format!("{body}\nInv == {value} = IF x <= {last} THEN 1 ELSE 0");
        assert_exit(name, &modules, &holds, "INVARIANT Inv", HOLDS);
        let fails = format!("{body}\nInv == {value} = 0");
        assert_exit(name, &modules, &fails, "INVARIANT Inv", INVARIANT_VIOLATED);
    }
}

/// An instance reached through two `INSTANCE`s without a name keeps apart what `ENABLED` binds in
/// each of the modules, also for an instance there that nothing uses.
#[test]
fn enabled_through_unnamed_instances_is_about_each_module() {
    let unused = "VARIABLE y\nJ == INSTANCE Shows WITH z <- y\n\
                  K == INSTANCE Shows WITH z <- ENABLED (y' = 1)";
    let used =
        "VARIABLE y\nJ == INSTANCE Shows WITH z <- IF ENABLED (y' = 1 /\\ y < 1) THEN 0 ELSE 1";
    let plain = "VARIABLE y\nJ == INSTANCE Shows WITH z <- y";
    let stepping = "VARIABLE y\nJ == INSTANCE Shows WITH z <- IF ENABLED (y' = 1) THEN y ELSE 0";
    let own = "VARIABLE y\nJ == INSTANCE Shows WITH z <- y\nD == ENABLED (y' = 1)";
    let current = "VARIABLE v\nINSTANCE Mid WITH y <- v\nR == ENABLED (v' = 1 /\\ J!Z = 1)";
    let next = "VARIABLE v\nLOCAL INSTANCE Mid WITH y <- v + 1\n\
                R == ENABLED (v' = 0 /\\ J!Z' = 1)";
    let again = "VARIABLE v\nINSTANCE Between";
    for (name, mid, between, body, value, holding) in [
        (
            "unused",
            unused,
            current,
            "INSTANCE Between WITH v <- x",
            "R",
            "x = 1",
        ),
        (
            "used",
            used,
            current,
            "INSTANCE Between WITH v <- x",
            "R",
            "x >= 1",
        ),
        (
            "own",
            own,
            current,
            "INSTANCE Between WITH v <- x",
            "R",
            "x = 1",
        ),
        (
            "named",
            unused,
            current,
            "I == INSTANCE Again WITH v <- x + 0",
            "I!R",
            "x = 1",
        ),
        (
            "primed",
            plain,
            next,
            "I == INSTANCE Again WITH v <- x + 0",
            "I!R",
            "TRUE",
        ),
        (
            "primed_used",
            stepping,
            next,
            "I == INSTANCE Between WITH v <- x + 0",
            "I!R",
            "TRUE",
        ),
    ] {
        let modules = [SHOWS, ("Mid", mid), ("Between", between), ("Again", again)];
        let holds = format!("{body}\nInv == {value} <=> {holding}");
        assert_exit(
            &format!("copies_{name}"),
            &modules,
            &holds,
            "INVARIANT Inv",
            HOLDS,
        );
        let fails = format!("{body}\nInv == ~{value}");
        let name = format!("copies_{name}_not");
        assert_exit(&name, &modules, &fails, "INVARIANT Inv", INVARIANT_VIOLATED);
    }
}

/// `UNCHANGED vs` and `[A]_vs` in the `ENABLED` of a `WITH`, where `vs` is a tuple of variables.
#[test]
fn enabled_in_a_with_sees_a_tuple_of_variables() {
    for (name, enabled, holding) in [
        ("unchanged", "UNCHANGED vs", "TRUE"),
        ("guarded", "UNCHANGED vs /\\ y > 1", "x > 1"),
        ("box", "[y' = 5 /\\ y > 1]_vs", "TRUE"),
        ("angle", "<<y' = 2>>_vs", "x # 2"),
    ] {
        let mid =
            format!("VARIABLE y\nvs == <<y>>\nJ == INSTANCE Shows WITH z <- ENABLED ({enabled})");
        let modules = [SHOWS, ("Mid", mid.as_str())];
        let body = format!("I == INSTANCE Mid WITH y <- x + 0\nInv == I!J!Z <=> {holding}");
        assert_exit(
            &format!("tuple_{name}"),
            &modules,
            &body,
            "INVARIANT Inv",
            HOLDS,
        );
    }
}

/// An `ENABLED` in a primed expression reads the next values of the variables it is about, and
/// needs none of the others.
#[test]
fn a_primed_enabled_needs_only_its_variables() {
    let mid = "VARIABLE v\nD == IF ENABLED (v' = 1) THEN v + 1 ELSE 0\n\
               R(k) == ENABLED (v' = 0 /\\ D' = k)";
    let body = "I == INSTANCE Mid WITH v <- x + 0\nInv == I!R(1) /\\ ~I!R(0)";
    assert_exit("primed", &[("Mid", mid)], body, "INVARIANT Inv", HOLDS);
}

/// An `ENABLED` in a primed expression can assign a variable that has no next value, and leave
/// one without a value to itself. Reading one is an error.
#[test]
fn a_primed_enabled_assigns_a_variable_without_a_value() {
    let assigns = "VARIABLES v, w\nD == ENABLED (w' = 1)\nR == ENABLED (v' = 0 /\\ D')";
    let body = "I == INSTANCE Mid WITH v <- x, w <- x + 1\nInv == I!R";
    assert_exit("assigns", &[("Mid", assigns)], body, "INVARIANT Inv", HOLDS);
    let root = |action: &str| {
        format!(
            "VARIABLES x, y\nInit == x = 0 /\\ y = 0\n\
             Next == x < 3 /\\ x' = x + 1 /\\ y' = 1 - y\nSpec == Init /\\ [][Next]_<<x, y>>\n\
             Inv == ENABLED (x' = 1 /\\ ({action})')"
        )
    };
    for (name, action, expected) in [
        ("equal", "ENABLED (y' = 1)", HOLDS),
        ("member", "ENABLED (y' \\in {1, 2})", HOLDS),
        ("empty", "~ENABLED (y' \\in {})", HOLDS),
        ("box", "ENABLED [y' = 1]_y", HOLDS),
        ("angle", "ENABLED <<x' = 2>>_x", HOLDS),
        ("angle_both", "ENABLED <<x' = 2 /\\ y' = 3>>_x", HOLDS),
        ("angle_same", "~ENABLED <<x' = 1>>_x", HOLDS),
        ("never", "ENABLED <<x' = 1>>_x", INVARIANT_VIOLATED),
        ("reads", "ENABLED (y' = y)", EVALUATION_FAILS),
    ] {
        let name = format!("without_value_{name}");
        assert_root(&name, &[], &root(action), "INVARIANT Inv", expected);
    }
}

/// `ENABLED` in a definition used by the `WITH` of an extended module's instance (#716).
#[test]
fn enabled_through_an_extended_module_is_about_its_variables() {
    let modules = [
        (
            "Base",
            "VARIABLE z\nG == IF ENABLED (z' = z + 1 /\\ z < 4) THEN 1 ELSE 0",
        ),
        (
            "Mid",
            "EXTENDS Naturals, Base\nVARIABLE y\nD == IF ENABLED (y' = y + 1 /\\ y < G) THEN 1 ELSE 0",
        ),
        (
            "Top",
            "VARIABLES x, y\nT == x + 7\nINSTANCE Mid WITH z <- T",
        ),
    ];
    let body = "I == INSTANCE Top WITH y <- x\nInv == I!D = 0\nBad == I!D = 1";
    assert_exit("extended", &modules, body, "INVARIANT Inv", HOLDS);
    assert_exit(
        "extended_bad",
        &modules,
        body,
        "INVARIANT Bad",
        INVARIANT_VIOLATED,
    );
}

/// The subscript of a fairness condition is found through an instance of a module that
/// instances the one with the condition (#724), as are its other formulas.
#[test]
fn fairness_of_an_instance_in_an_instance_is_checked() {
    let leaf = (
        "Leaf",
        "VARIABLES a, b\nvs == <<a, b>>\nFr == WF_vs(a' = a + 1 /\\ b' = b)\nLv == <>(vs = <<9, 0>>)",
    );
    let shown = ("Mid", "VARIABLE p\nINSTANCE Leaf WITH a <- p, b <- 0");
    let hidden = (
        "Mid",
        "VARIABLE p\nLOCAL INSTANCE Leaf WITH a <- p, b <- 0\nFr2 == Fr\nLv2 == Lv",
    );
    for (name, mid, fair, live) in [
        ("shown", shown, "I!Fr", "I!Lv"),
        ("hidden", hidden, "I!Fr2", "I!Lv2"),
    ] {
        let body = format!("I == INSTANCE Mid WITH p <- x\nFair == ~{fair}\nLive == {live}");
        let modules = [leaf, mid];
        assert_exit(name, &modules, &body, "PROPERTY Fair", HOLDS);
        assert_exit(name, &modules, &body, "PROPERTY Live", PROPERTY_VIOLATED);
    }
}

/// A function that `ENABLED` applies in an instance reads the variables of its module (#725).
#[test]
fn a_function_under_enabled_reads_the_module_of_the_instance() {
    let modules = [
        (
            "Leaf",
            "VARIABLE v\nf[i \\in 0..1] == v + i\nEn == ENABLED (v' = f[1])",
        ),
        ("Mid", "VARIABLE w\nINSTANCE Leaf WITH v <- w"),
    ];
    let body = "I == INSTANCE Mid WITH w <- x\nInv == I!En";
    assert_exit("function", &modules, body, "INVARIANT Inv", HOLDS);
}

/// A temporal operator of a `LET` is the one its body uses, whatever a quantifier binds or the
/// module defines later under that name (#697).
#[test]
fn a_temporal_operator_of_a_let_is_the_one_its_body_uses() {
    for (name, body, expected) in [
        (
            "bound",
            "F == LET R(k) == <>(x = k) IN R(3)\nProp == \\A R \\in {1, 2} : F /\\ <>(x = R)",
            HOLDS,
        ),
        (
            "bound_fails",
            "F == LET R(k) == <>(x = k) IN R(4)\nProp == \\A R \\in {1, 2} : F /\\ <>(x = R)",
            PROPERTY_VIOLATED,
        ),
        (
            "infix",
            "F == LET a ++ b == <>(x = a + b) IN 1 ++ 2\na ++ b == 5\nProp == F",
            HOLDS,
        ),
        (
            "infix_fails",
            "F == LET a ++ b == <>(x = a + b) IN 3 ++ 2\na ++ b == 5\nProp == F",
            PROPERTY_VIOLATED,
        ),
    ] {
        assert_exit(name, &[], body, "PROPERTY Prop", expected);
    }
}

/// The assumptions of an extended module are checked, with what that module alone sees (#321).
#[test]
fn the_assumptions_of_an_extended_module_are_checked() {
    let helper = ("Helper", "Double(a) == 2 * a");
    let other = ("Other", "Double(a) == 9 * a");
    let root = "EXTENDS Base\nVARIABLE x\nSpec == x = 0 /\\ [][UNCHANGED x]_x";
    let named = format!("{root}\nH == INSTANCE Other");
    for (name, base, root, expected) in [
        ("plain", "ASSUME 1 = 2", root, ASSUMPTION_FAILS),
        (
            "local_instance",
            "LOCAL INSTANCE Helper\nASSUME Double(2) = 4",
            root,
            HOLDS,
        ),
        (
            "local_instance_fails",
            "LOCAL INSTANCE Helper\nASSUME Double(2) = 5",
            root,
            ASSUMPTION_FAILS,
        ),
        (
            "local_named_instance",
            "LOCAL H == INSTANCE Helper\nASSUME H!Double(2) = 4",
            named.as_str(),
            HOLDS,
        ),
    ] {
        assert_root(name, &[helper, other, ("Base", base)], root, "", expected);
    }
}

/// A `LOCAL` named instance of an extended module stays its own when the root names another
/// instance alike (#322).
#[test]
fn a_local_instance_is_not_replaced_by_one_of_the_root() {
    let modules = [
        ("Helper", "Double(a) == 2 * a"),
        ("Other", "Double(a) == 1000 * a"),
        (
            "Base",
            "CONSTANT N\nLOCAL H == INSTANCE Helper\nValue == H!Double(N)",
        ),
    ];
    let root = "EXTENDS Base\nVARIABLE x\nH == INSTANCE Other\n\
                Spec == x = 0 /\\ [][UNCHANGED x]_x\nSmall == Value < 100";
    let check = "CONSTANT N = 5\nINVARIANT Small";
    assert_root("same_alias", &modules, root, check, HOLDS);
}

/// A definition that uses `ENABLED` can replace a constant when it needs no value of a variable,
/// as in TLC.
#[test]
fn a_constant_is_replaced_by_what_needs_no_state() {
    let cfg = "CONSTANT c <- E\nINVARIANT Inv";
    for (name, definition, exit_code) in [
        ("closed", "ENABLED (1 = 1)", HOLDS),
        ("next", "ENABLED (x' = 1)", HOLDS),
        ("unused", "LET Q == ENABLED (x' = x) IN TRUE", HOLDS),
        (
            "other_branch",
            "IF TRUE THEN TRUE ELSE ENABLED (x' = x)",
            HOLDS,
        ),
        (
            "reads",
            "ENABLED (x' = x /\\ x = 0)",
            CONSTANT_REPLACEMENT_FAILS,
        ),
    ] {
        let body = format!("CONSTANT c\nE == {definition}\nInv == c");
        assert_exit(&format!("constant_{name}"), &[], &body, cfg, exit_code);
    }
}

/// `Mid` takes `D` from an unnamed instance and defines a tuple of its variables. An `ENABLED`
/// around its own still finds what `D` reads.
#[test]
fn enabled_through_two_unnamed_instances_reads_its_own_variables() {
    let top = "VARIABLE a\nINSTANCE Mid WITH a <- a + 1\nT == ENABLED (a' = 1 /\\ E)";
    let instance = "I == INSTANCE Top WITH a <- x + 0";
    for (name, leaf, enabled, value) in [
        ("defined", "F == b < 2\nD == F", "a' = 1 /\\ D", "x = 0"),
        ("applied", "F(k) == k\nD == F(b)", "D < 2", "x = 0"),
        ("holds", "F == b >= 0\nD == F", "a' = 1 /\\ D", "TRUE"),
    ] {
        let leaf = format!("VARIABLE b\n{leaf}");
        let mid = format!(
            "VARIABLE a\nINSTANCE Leaf WITH b <- a\nvars == <<a>>\nE == ENABLED ({enabled})"
        );
        let modules = [("Leaf", &*leaf), ("Mid", &*mid), ("Top", top)];
        let body = format!("{instance}\nInv == I!T = ({value})");
        assert_exit(
            &format!("unnamed_{name}"),
            &modules,
            &body,
            "INVARIANT Inv",
            HOLDS,
        );
    }
}

/// What a copy made for one unnamed instance reads is not copied for the next one again.
#[test]
fn a_chain_of_unnamed_instances_takes_no_exponential_time() {
    let shows = "VARIABLE z\nZ == z";
    let first = "VARIABLE v0\nJ == INSTANCE Shows WITH z <- v0\n\
                 D == ENABLED (v0' = 1 /\\ J!Z < 2)";
    let chain: Vec<(String, String)> = (1..=12)
        .map(|level| {
            let below = level - 1;
            let text =
                format!("VARIABLE v{level}\nINSTANCE M{below} WITH v{below} <- v{level} + 0");
            (format!("M{level}"), text)
        })
        .collect();
    let mut modules = vec![("Shows", shows), ("M0", first)];
    modules.extend(chain.iter().map(|(name, text)| (&**name, &**text)));
    let body = "INSTANCE M12 WITH v12 <- x\nInv == D = (x < 2)";
    let start = std::time::Instant::now();
    assert_exit("chain", &modules, body, "INVARIANT Inv", HOLDS);
    assert!(start.elapsed() < std::time::Duration::from_secs(30));
}

/// A temporal property taken from an instance can use an instance that its module imports (#769).
#[test]
fn a_property_of_an_instance_uses_an_instance_its_module_imports() {
    let modules = [
        ("Lib", "CONSTANT k\nR(n) == n + k"),
        (
            "Mid",
            "Y == INSTANCE Lib WITH k <- 1\nReaches(x) == <>(Y!R(0) = x)",
        ),
        ("Holder", "INSTANCE Mid"),
    ];
    for (name, next, expected) in [
        ("holds", "x = 0 /\\ x' = 1", HOLDS),
        ("fails", "x = 0 /\\ x' = 2", PROPERTY_VIOLATED),
    ] {
        let root = format!(
            "VARIABLE x\nI == INSTANCE Holder\nInit == x = 0\nNext == {next}\n\
             Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\nProp == I!Reaches(x)"
        );
        let name = format!("imported_instance_{name}");
        assert_root(&name, &modules, &root, "PROPERTY Prop", expected);
    }
}

/// Fairness of an action of a named instance (#258): `Prop` needs it, so it is not ignored.
#[test]
fn fairness_of_an_action_of_an_instance_is_applied() {
    let counter = (
        "Counter",
        "VARIABLES x, z\nStep(i) == x' = x + i\nOther(i) == z' = i\n\
         Act(i) == x < 4 /\\ Step(i) /\\ Other(i)\nInit == x = 0 /\\ z = 0\n\
         Next == \\E i \\in 1..2 : Act(i)",
    );
    for (name, fairness, expected) in [
        ("call", "WF_vars(I!Act(2))", HOLDS),
        ("quantified", "WF_vars(\\E j \\in {2} : I!Act(j))", HOLDS),
        ("none", "TRUE", PROPERTY_VIOLATED),
    ] {
        let root = format!(
            "VARIABLES p, q\nvars == <<p, q>>\nStep(i) == TRUE\nAct(i) == FALSE\n\
             I == INSTANCE Counter WITH x <- p, z <- q\n\
             Spec == I!Init /\\ [][I!Next]_vars /\\ {fairness}\n\
             EnInv == (p < 4) = ENABLED I!Act(1)\nProp == <>(p >= 4)\n\
             Prop2 == []<>(q = 2) \\/ <>[](p >= 4)"
        );
        let name = format!("fair_action_{name}");
        let check = "INVARIANT EnInv\nPROPERTY Prop Prop2";
        assert_root(&name, &[counter], &root, check, expected);
    }
}

/// A fairness action can hold an `ENABLED` (#275): `B` is never enabled, so `x` may stay 1.
#[test]
fn a_fairness_action_can_hold_enabled() {
    let root = "VARIABLE x\nA == x = 2 /\\ x' = 0\nStep1 == x = 0 /\\ x' = 1\n\
                Step2 == x = 1 /\\ x' = 2\nInit == x = 0\n\
                Spec == Init /\\ [][Step1 \\/ Step2]_x /\\ WF_x(Step1) /\\ WF_x(B)\n\
                One == <>(x = 1)\nTwo == <>(x = 2)";
    for (name, action, check, expected) in [
        ("reached", "A", "PROPERTY One", HOLDS),
        ("not_reached", "A", "PROPERTY Two", PROPERTY_VIOLATED),
        ("fair", "Step2", "PROPERTY Two", HOLDS),
    ] {
        let root = root.replace(
            "Init ==",
            &format!("B == Step2 /\\ ENABLED {action}\nInit =="),
        );
        assert_root(&format!("fair_enabled_{name}"), &[], &root, check, expected);
    }
}

/// The `SPECIFICATION` can be that of a named instance whose variables are mapped (#637).
#[test]
fn the_specification_of_an_instance_is_the_behavior() {
    let module = (
        "Flip",
        "VARIABLES y, w\navars == <<y, w>>\nANext == y' = 1 - y /\\ UNCHANGED w\n\
         Unfair == y = 0 /\\ w = 0 /\\ [][ANext]_avars\nASpec == Unfair /\\ WF_avars(ANext)",
    );
    for (name, specification, expected) in [
        ("direct", "Spec == I!ASpec", HOLDS),
        ("through", "Fair == I!ASpec\nSpec == Fair", HOLDS),
        ("unfair", "Spec == I!Unfair", PROPERTY_VIOLATED),
    ] {
        let root = format!(
            "VARIABLE x\nI == INSTANCE Flip WITH y <- x, w <- 0\n{specification}\n\
             Live == []<>(x = 1)"
        );
        let name = format!("instance_specification_{name}");
        assert_root(&name, &[module], &root, "PROPERTY Live", expected);
    }
}
