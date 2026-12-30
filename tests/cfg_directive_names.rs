//! A definition that a cfg directive uses is not an invariant because of its name (#773):
//! TLC checks as invariants only those listed under `INVARIANT`.

use std::path::{Path, PathBuf};
use std::process::Command;

use tla_checker::mcp::runner;
use tla_checker::mcp::schema::{CheckOutcome, CheckSpecInput, CheckSpecOutput};

const HOLDS: i32 = 0;
const VIOLATED: i32 = 12;

const LOW: &str = "InvLow == x < 2";

fn write_spec(name: &str, definitions: &str, cfg: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("directive_{name}"));
    std::fs::create_dir_all(&dir).unwrap();
    let module = format!(
        "---- MODULE Named ----\nEXTENDS Integers, TLC\nCONSTANTS a, b\nVARIABLE x\n\
         Init == x = 0\nNext == x' = (x + 1) % 4\n{definitions}\n====\n"
    );
    let path = dir.join("Named.tla");
    std::fs::write(&path, module).unwrap();
    std::fs::write(
        dir.join("Named.cfg"),
        format!("CONSTANTS a = a b = b\n{cfg}\n"),
    )
    .unwrap();
    path
}

fn assert_exit_code(name: &str, definitions: &str, cfg: &str, exit_code: i32) {
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg(write_spec(name, definitions, cfg))
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(exit_code),
        "{name}: {}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn a_definition_a_directive_uses_is_no_invariant_by_its_name() {
    let search = "INIT Init\nNEXT Next\n";
    for (name, definitions, directive) in [
        ("constraint", LOW, "CONSTRAINT InvLow"),
        ("action", "InvStep == x' < 2", "ACTION_CONSTRAINT InvStep"),
        ("view", "InvView == x \\div 2", "VIEW InvView"),
        ("alias", "InvShow == [y |-> x]", "ALIAS InvShow"),
        (
            "symmetry",
            "InvPerms == Permutations({a, b})",
            "SYMMETRY InvPerms",
        ),
        (
            "postcondition",
            "InvAfter == TLCGet(\"distinct\") = 4",
            "POSTCONDITION InvAfter",
        ),
        (
            "replaced",
            "Low == TRUE\nInvLow == x < 2",
            "CONSTANT Low <- InvLow\nCONSTRAINT Low",
        ),
    ] {
        assert_exit_code(name, definitions, &format!("{search}{directive}"), HOLDS);
    }
    assert_exit_code("init", "InvInit == x = 0", "INIT InvInit\nNEXT Next", HOLDS);
    let next = "InvNext == x' = (x + 1) % 4";
    assert_exit_code("next", next, "INIT Init\nNEXT InvNext", HOLDS);
}

/// The other detected invariants are checked, and so is one that the cfg lists under
/// `INVARIANT` too.
#[test]
fn the_other_invariants_are_still_checked() {
    let search = "INIT Init\nNEXT Next\nCONSTRAINT InvLow";
    let other = format!("{LOW}\nInvZero == x = 0");
    assert_exit_code("beside", &other, search, VIOLATED);
    let listed = format!("{search}\nINVARIANT InvLow");
    assert_exit_code("listed", LOW, &listed, VIOLATED);
}

fn check_spec(path: &Path, state_constraint: Option<&str>) -> CheckSpecOutput {
    runner::check_spec(&CheckSpecInput {
        spec_path: path.display().to_string(),
        max_states: 100,
        max_depth: 50,
        max_seconds: 30,
        constants: Default::default(),
        symmetry: None,
        allow_deadlock: None,
        check_liveness: None,
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: state_constraint.map(str::to_string),
        liveness_engine: None,
        config_path: None,
    })
}

/// The `state_constraint` of the MCP server's `check_spec` is a use as a `CONSTRAINT`.
#[test]
fn the_mcp_server_reads_the_directives_alike() {
    let search = "INIT Init\nNEXT Next";
    let constrained = write_spec("mcp_cfg", LOW, &format!("{search}\nCONSTRAINT InvLow"));
    let given = write_spec("mcp_input", LOW, search);
    for (path, state_constraint) in [(&constrained, None), (&given, Some("InvLow"))] {
        let output = check_spec(path, state_constraint);
        assert!(
            matches!(output.outcome, CheckOutcome::Ok { .. }),
            "{:?}",
            output.outcome
        );
        let warned = output.warnings.iter().any(|w| w.message.contains("InvLow"));
        assert!(!warned, "{:?}", output.warnings);
    }
    let expression = check_spec(&given, Some("x < 2"));
    assert!(matches!(
        expression.outcome,
        CheckOutcome::InvariantViolation { .. }
    ));
}

/// A `state_constraint` means by `Nat` what the spec or its cfg does.
#[test]
fn the_state_constraint_has_the_names_of_the_spec() {
    let search = "INIT Init\nNEXT Next\nCONSTANT Nat";
    for (name, definitions, given) in [
        ("constraint_value", "", "= {0, 1}"),
        ("constraint_replaced", "Few == {0, 1}", "<- Few"),
    ] {
        let path = write_spec(name, definitions, &format!("{search} {given}"));
        let output = check_spec(&path, Some("x \\in Nat"));
        assert!(
            matches!(&output.outcome, CheckOutcome::Ok { stats, .. } if stats.states_explored == 2),
            "{name}: {:?}",
            output.outcome
        );
    }
}

/// The error for a `state_constraint` that the cfg makes FALSE names it as the spec does, and a
/// comment beside the name is not part of it.
#[test]
fn an_error_names_the_state_constraint_as_the_spec_does() {
    let cfg = "INIT Init\nNEXT Next\nCONSTANT Limit = FALSE";
    let path = write_spec("constraint_error", "Limit == x < 2", cfg);
    for constraint in ["Limit", "(Limit) \\* a comment"] {
        let output = check_spec(&path, Some(constraint));
        let text = format!("{:?}", output.outcome);
        assert!(
            text.contains("the constraint Limit is equal to FALSE"),
            "{text}"
        );
    }
}

/// The warning about the invariants detected by their names leaves the `state_constraint`
/// out also when a `PROPERTY` adds an invariant of its own, and is absent when none is left.
#[test]
fn the_warning_leaves_the_mcp_constraint_out() {
    let search = "INIT Init\nNEXT Next\nPROPERTY Bounded";
    let bounded = "Bounded == [](x < 8)";
    let alone = write_spec("mcp_alone", &format!("{LOW}\n{bounded}"), search);
    let beside = format!("{LOW}\nInvAny == x < 9\n{bounded}");
    let beside = write_spec("mcp_beside", &beside, search);
    for (path, detected) in [(&alone, None), (&beside, Some("InvAny checked as"))] {
        let output = check_spec(path, Some("InvLow"));
        assert!(
            matches!(output.outcome, CheckOutcome::Ok { .. }),
            "{:?}",
            output.outcome
        );
        let about_names: Vec<&str> = output
            .warnings
            .iter()
            .map(|warning| warning.message.as_str())
            .filter(|message| message.contains("naming convention"))
            .collect();
        assert_eq!(about_names.len(), usize::from(detected.is_some()));
        assert!(
            about_names
                .iter()
                .all(|message| { detected.is_some_and(|detected| message.starts_with(detected)) })
        );
    }
}
