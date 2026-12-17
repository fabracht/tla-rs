use std::process::{Command, Output};

fn run(dir: &str, spec: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg(spec)
        .current_dir(dir)
        .output()
        .expect("tla runs")
}

/// TLC's Reals and RealTime are served without a file: a spec that extends
/// them keeps the integer operators, `Real` is the string `"Reals"` and the
/// module's `now` is a variable, with TLC's distinct-state counts. A nested
/// module that extends Reals has the Reals `/` in its own scope, beside a
/// root that defines `/` (#227).
#[test]
fn reals_and_realtime_specs_check_as_in_tlc() {
    for (spec, distinct) in [
        ("reals_integers.tla", 6),
        ("reals_real_value.tla", 1),
        ("reals_slash_defined.tla", 1),
        ("realtime_now.tla", 3),
        ("realtime_now_redeclared.tla", 1),
        ("reals_nested_module.tla", 1),
    ] {
        let output = run("test_cases/should_pass/reals", spec);
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            output.status.code(),
            Some(0),
            "{spec}\nstdout: {stdout}\nstderr: {stderr}"
        );
        assert!(
            stdout.contains(&format!(" {distinct} distinct states found")),
            "{spec} should have {distinct} distinct states: {stdout}"
        );
        assert!(!stderr.contains("Warning"), "{spec}: {stderr}");
    }
}

/// Where TLC fails on Reals or RealTime, tla-rs fails too: `/` is the Reals
/// module's `CHOOSE m \in Real : m * b = a`, never integer division, so it
/// fails on `"Reals"` like `x \in Real`; `Infinity` is an unbounded `CHOOSE`;
/// RealTime's `now` must be assigned, `RTnow` adds a second next-state
/// relation and `RTBound` needs `\EE`. A `/` where no definition of it is in
/// scope, in a spec that defines `/` elsewhere (later in the module or in a
/// `LET`, in a nested module, or in a module that extends or instances, by
/// any form of `INSTANCE`, the one using it),
/// refers to no definition, as SANY reports,
/// rather than being integer division (#227).
#[test]
fn reals_and_realtime_fail_where_tlc_fails() {
    for (spec, exit, expected) in [
        ("reals_division.tla", 75, "expected Set, got Str"),
        ("reals_division_exact.tla", 75, "expected Set, got Str"),
        ("reals_division_extended.tla", 75, "expected Set, got Str"),
        ("reals_member.tla", 75, "expected Set, got Str"),
        ("reals_infinity.tla", 75, "unbounded CHOOSE"),
        (
            "realtime_now_unassigned.tla",
            75,
            "variable(s) not assigned: now",
        ),
        (
            "realtime_rtnow.tla",
            151,
            "has 2 conjuncts of the form [][Next]_v",
        ),
        ("realtime_rtbound.tla", 151, "temporal quantifier \\EE"),
        (
            "slash_used_before_definition.tla",
            150,
            "could not find a definition of `/` where it is used",
        ),
        (
            "slash_used_before_let_definition.tla",
            150,
            "could not find a definition of `/` where it is used",
        ),
        (
            "slash_defined_in_nested_module.tla",
            150,
            "could not find a definition of `/` where it is used",
        ),
        (
            "slash_used_in_extended_module.tla",
            150,
            "slash_integer_division_module.tla:3:11: could not find a definition of `/`",
        ),
        (
            "slash_used_in_named_instance.tla",
            150,
            "slash_integer_division_module.tla:3:11: could not find a definition of `/`",
        ),
        (
            "slash_used_in_parameterized_instance.tla",
            150,
            "slash_integer_division_parameter.tla:4:11: could not find a definition of `/`",
        ),
    ] {
        let output = run("test_cases/should_error/reals", spec);
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            output.status.code(),
            Some(exit),
            "{spec}\nstdout: {stdout}\nstderr: {stderr}"
        );
        assert!(
            stdout.contains(expected) || stderr.contains(expected),
            "{spec} should fail with {expected}\nstdout: {stdout}\nstderr: {stderr}"
        );
        assert!(!stderr.contains("integer division"), "{spec}: {stderr}");
    }
}
