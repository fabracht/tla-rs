use std::collections::BTreeMap;
use std::path::PathBuf;

use serde_json::json;
use tla_checker::mcp::runner;
use tla_checker::mcp::schema::{
    AppendBeatInput, CheckOutcome, CheckSpecInput, DemoStatus, ErrorPhase, ExportDemoDocInput,
    ExportDemoHtmlInput, LimitKind, ListInvariantsInput, LivenessEngineInput, ReplayScenarioInput,
    ScenarioStatus, ValidateDemoInput, ValidateSpecInput, ValidationStatus,
};

fn pass_spec(name: &str) -> String {
    format!("test_cases/should_pass/{}.tla", name)
}

fn violate_spec(name: &str) -> String {
    format!("test_cases/should_violate/{}.tla", name)
}

#[test]
fn validate_spec_returns_summary_for_valid_spec() {
    let input = ValidateSpecInput {
        spec_path: pass_spec("base_counter"),
        constants: [("start_val".to_string(), "0".to_string())]
            .into_iter()
            .collect(),
        config_path: None,
        liveness_engine: None,
    };
    let out = runner::validate_spec(&input);
    assert_eq!(out.schema_version, "3");
    assert!(matches!(out.status, ValidationStatus::Ok));
    let spec = out.spec.expect("spec summary present on Ok");
    assert_eq!(spec.vars, vec!["x".to_string()]);
    assert!(spec.has_init);
    assert!(spec.has_next);
    assert!(
        spec.invariants
            .iter()
            .any(|i| i.name.as_deref() == Some("InvBounded"))
    );
}

#[test]
fn validate_spec_counts_the_definitions_an_unnamed_instance_declares_once() {
    let out = runner::validate_spec(&ValidateSpecInput {
        spec_path: pass_spec("nested_instance_enabled/EnabledUnnamed"),
        constants: BTreeMap::new(),
        config_path: None,
        liveness_engine: None,
    });
    assert!(matches!(out.status, ValidationStatus::Ok));
    assert_eq!(out.spec.expect("spec summary").definition_count, 9);
}

#[test]
fn validate_spec_reports_what_the_tableau_engine_cannot_check() {
    let validate = |spec: &str, config: &str| {
        runner::validate_spec(&ValidateSpecInput {
            spec_path: format!("tests/liveness_corpus/specs/{spec}.tla"),
            constants: BTreeMap::new(),
            config_path: Some(format!("tests/liveness_corpus/cfgs/{config}.cfg")),
            liveness_engine: Some(LivenessEngineInput::Tableau),
        })
    };
    let rejected = validate("Guards", "C103");
    assert!(matches!(rejected.status, ValidationStatus::Error));
    let body = serde_json::to_value(rejected.error.expect("error present")).unwrap();
    assert_eq!(body["kind"], json!("config"));
    assert!(
        body["message"].as_str().unwrap().contains("TLCGet"),
        "the property check_spec would reject before the state search: {body}"
    );
    assert!(
        matches!(validate("MutexFair", "C167").status, ValidationStatus::Ok),
        "an SF obligation is checkable by the tableau engine"
    );
}

#[test]
fn validate_spec_reports_io_error_for_missing_file() {
    let input = ValidateSpecInput {
        spec_path: "does_not_exist.tla".into(),
        constants: BTreeMap::new(),
        config_path: None,
        liveness_engine: None,
    };
    let out = runner::validate_spec(&input);
    assert!(matches!(out.status, ValidationStatus::Error));
    let err = out.error.expect("error present");
    let body = serde_json::to_value(&err).unwrap();
    assert_eq!(body["kind"], json!("io"));
    assert!(
        body["message"]
            .as_str()
            .unwrap()
            .contains("does_not_exist.tla")
    );
}

#[test]
fn list_invariants_returns_invariant_names() {
    let input = ListInvariantsInput {
        spec_path: pass_spec("base_counter"),
        constants: [("start_val".to_string(), "0".to_string())]
            .into_iter()
            .collect(),
        config_path: None,
        liveness_engine: None,
    };
    let out = runner::list_invariants(&input);
    assert_eq!(out.schema_version, "3");
    assert!(matches!(out.status, ValidationStatus::Ok));
    assert_eq!(out.invariants.len(), 1);
    assert_eq!(out.invariants[0].name.as_deref(), Some("InvBounded"));
}

#[test]
fn check_spec_returns_invariant_violation_with_trace() {
    let input = CheckSpecInput {
        spec_path: violate_spec("counter_overflow"),
        max_states: 100,
        max_depth: 50,
        max_seconds: 30,
        constants: BTreeMap::new(),
        symmetry: None,
        allow_deadlock: None,
        check_liveness: None,
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    };
    let out = runner::check_spec(&input);
    assert_eq!(out.schema_version, "3");
    match out.outcome {
        CheckOutcome::InvariantViolation {
            invariant,
            trace,
            actions,
            properties_checked,
            stats,
        } => {
            assert_eq!(invariant.as_deref(), Some("Inv"));
            assert!(properties_checked.is_empty());
            assert!(!trace.is_empty());
            assert_eq!(trace.len(), actions.len());
            let first = trace.first().unwrap();
            let val = first.vars.get("count").expect("count var present");
            assert_eq!(val.display, "0");
            assert_eq!(val.json, json!(0));
            assert!(stats.states_explored > 0);
        }
        other => panic!("expected invariant_violation, got {:?}", other),
    }
}

#[test]
fn check_spec_reports_limit_reached_when_budget_exhausted() {
    let input = CheckSpecInput {
        spec_path: violate_spec("counter_overflow"),
        max_states: 2,
        max_depth: 50,
        max_seconds: 30,
        constants: BTreeMap::new(),
        symmetry: None,
        allow_deadlock: None,
        check_liveness: None,
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    };
    let out = runner::check_spec(&input);
    match out.outcome {
        CheckOutcome::LimitReached { limit, stats } => {
            assert!(matches!(limit, LimitKind::MaxStates));
            assert!(stats.states_explored >= 2);
        }
        other => panic!("expected limit_reached, got {:?}", other),
    }
}

#[test]
fn check_spec_gives_no_liveness_verdict_on_representative_states_under_symmetry() {
    let input = CheckSpecInput {
        spec_path: "test_cases/cli_limits/Tok.tla".to_string(),
        max_states: 1_000_000,
        max_depth: 100,
        max_seconds: 30,
        constants: BTreeMap::new(),
        symmetry: Some("P".to_string()),
        allow_deadlock: None,
        check_liveness: None,
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: Some("test_cases/cli_limits/Tok10.cfg".to_string()),
    };
    match runner::check_spec(&input).outcome {
        CheckOutcome::Error { phase, error, .. } => {
            assert!(matches!(phase, ErrorPhase::Liveness), "{phase:?}");
            assert!(
                error
                    .message
                    .contains("PROPERTY 'Live': liveness under SYMMETRY was not checked"),
                "{}",
                error.message
            );
        }
        other => panic!("expected a liveness error, got {:?}", other),
    }
}

#[test]
fn check_spec_keeps_its_depth_budget_where_the_cli_has_none() {
    let input = CheckSpecInput {
        spec_path: "test_cases/cli_limits/DeepCounter.tla".to_string(),
        max_states: 1_000_000,
        max_depth: 100,
        max_seconds: 30,
        constants: BTreeMap::new(),
        symmetry: None,
        allow_deadlock: None,
        check_liveness: None,
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    };
    match runner::check_spec(&input).outcome {
        CheckOutcome::LimitReached { limit, stats } => {
            assert!(matches!(limit, LimitKind::MaxDepth));
            assert_eq!(stats.states_explored, 101);
        }
        other => panic!("expected limit_reached, got {:?}", other),
    }
}

#[test]
fn check_spec_reports_missing_constant_as_structured_error() {
    let input = CheckSpecInput {
        spec_path: pass_spec("base_counter"),
        max_states: 100,
        max_depth: 50,
        max_seconds: 30,
        constants: BTreeMap::new(),
        symmetry: None,
        allow_deadlock: None,
        check_liveness: None,
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    };
    let out = runner::check_spec(&input);
    match out.outcome {
        CheckOutcome::Error { phase, error, .. } => {
            assert!(matches!(phase, ErrorPhase::Constant));
            assert!(error.message.contains("start_val"));
        }
        other => panic!("expected error, got {:?}", other),
    }
}

#[test]
fn check_spec_reports_parse_error_with_span() {
    let path = std::env::temp_dir().join("tla_mcp_bad_spec.tla");
    std::fs::write(&path, "this is not a tla spec at all\n").unwrap();
    let input = CheckSpecInput {
        spec_path: path.to_string_lossy().into_owned(),
        max_states: 10,
        max_depth: 10,
        max_seconds: 30,
        constants: BTreeMap::new(),
        symmetry: None,
        allow_deadlock: None,
        check_liveness: None,
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    };
    let out = runner::check_spec(&input);
    let _ = std::fs::remove_file(&path);
    match out.outcome {
        CheckOutcome::Error { phase, .. } => {
            assert!(matches!(phase, ErrorPhase::Parse));
        }
        other => panic!("expected parse error, got {:?}", other),
    }
}

#[test]
fn check_spec_passes_for_safe_spec() {
    let input = CheckSpecInput {
        spec_path: pass_spec("base_counter"),
        max_states: 100,
        max_depth: 50,
        max_seconds: 30,
        constants: [("start_val".to_string(), "0".to_string())]
            .into_iter()
            .collect(),
        symmetry: None,
        allow_deadlock: Some(true),
        check_liveness: None,
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    };
    let out = runner::check_spec(&input);
    match out.outcome {
        CheckOutcome::Ok { .. } | CheckOutcome::InvariantViolation { .. } => {}
        other => panic!("expected ok or violation, got {:?}", other),
    }
}

#[test]
fn check_spec_warns_about_misnamed_invariant_alongside_a_checked_one() {
    let dir = std::env::temp_dir().join("tla_mcp_misnamed_inv");
    std::fs::create_dir_all(&dir).unwrap();
    let spec_path = dir.join("Mixed.tla");
    std::fs::write(
        &spec_path,
        "---- MODULE Mixed ----\nVARIABLES x\nInit == x = 0\nNext == x' = x + 1 /\\ x < 5\nTypeOK == x \\in 0..10\nSafety == x < 2\n====\n",
    )
    .unwrap();
    let input = CheckSpecInput {
        spec_path: spec_path.to_string_lossy().into_owned(),
        max_states: 100,
        max_depth: 50,
        max_seconds: 30,
        constants: BTreeMap::new(),
        symmetry: None,
        allow_deadlock: Some(true),
        check_liveness: None,
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    };
    let out = runner::check_spec(&input);
    assert!(
        out.warnings
            .iter()
            .any(|w| w.message.contains("Safety") && w.message.contains("intended as invariants")),
        "expected a misnamed-invariant warning for Safety, got: {:?}",
        out.warnings
    );
}

fn bounded_integer_warnings(symbolic_integers: Option<bool>) -> Vec<String> {
    let input = CheckSpecInput {
        spec_path: "test_cases/bounded_integers/bounded_nat_quantifier.tla".to_string(),
        max_states: 100,
        max_depth: 50,
        max_seconds: 30,
        constants: BTreeMap::new(),
        symmetry: None,
        allow_deadlock: Some(true),
        check_liveness: None,
        symbolic_integers,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    };
    runner::check_spec(&input)
        .warnings
        .into_iter()
        .map(|w| w.message)
        .filter(|message| message.contains("--symbolic-integers"))
        .collect()
}

#[test]
fn check_spec_warns_once_when_nat_is_enumerated_over_the_bound() {
    let warnings = bounded_integer_warnings(None);
    assert_eq!(warnings.len(), 1, "got: {warnings:?}");
    assert!(
        warnings[0].contains("Nat was enumerated as 0..100"),
        "got: {warnings:?}"
    );
}

#[test]
fn check_spec_does_not_warn_about_the_bound_with_symbolic_integers() {
    let warnings = bounded_integer_warnings(Some(true));
    assert!(warnings.is_empty(), "got: {warnings:?}");
}

#[test]
fn check_spec_reports_an_evaluation_error_in_the_liveness_phase_as_such() {
    let input = CheckSpecInput {
        spec_path: "test_cases/should_error/liveness_error.tla".into(),
        max_states: 100,
        max_depth: 10,
        max_seconds: 30,
        constants: BTreeMap::new(),
        symmetry: None,
        allow_deadlock: None,
        check_liveness: None,
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: Some(LivenessEngineInput::Tableau),
        config_path: None,
    };
    let CheckOutcome::Error {
        phase,
        error,
        partial_stats,
    } = runner::check_spec(&input).outcome
    else {
        panic!("WF_vars(OnlyX) cannot be evaluated: OnlyX leaves y, part of vars, unassigned");
    };
    assert!(matches!(phase, ErrorPhase::Liveness), "{phase:?}");
    assert!(
        error.message.starts_with("PROPERTY 'FairOnlyX': ") && error.message.contains("y"),
        "{}",
        error.message
    );
    assert_eq!(
        partial_stats
            .expect("the state search completed")
            .states_explored,
        3
    );
}

#[test]
fn check_spec_gives_the_violations_counted_before_an_error_of_next() {
    let dir = std::env::temp_dir().join("tla_mcp_error_after_violation");
    std::fs::create_dir_all(&dir).unwrap();
    let spec_path = dir.join("Order.tla");
    std::fs::write(
        &spec_path,
        "---- MODULE Order ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\n\
         Next == x' = 1 \\/ x' = 1 \\div 0\nInvZero == x = 0\n====\n",
    )
    .unwrap();
    let check = |continue_on_violation| {
        runner::check_spec(&CheckSpecInput {
            spec_path: spec_path.to_string_lossy().into_owned(),
            max_states: 100,
            max_depth: 10,
            max_seconds: 30,
            constants: BTreeMap::new(),
            symmetry: None,
            allow_deadlock: Some(true),
            check_liveness: None,
            symbolic_integers: None,
            count_satisfying: vec![],
            continue_on_violation,
            state_constraint: None,
            liveness_engine: None,
            config_path: None,
        })
        .outcome
    };
    let first = check(false);
    assert!(
        matches!(first, CheckOutcome::InvariantViolation { .. }),
        "{first:?}"
    );
    let CheckOutcome::Error {
        phase,
        partial_stats,
        ..
    } = check(true)
    else {
        panic!("the search ends in an error");
    };
    assert!(matches!(phase, ErrorPhase::Next), "{phase:?}");
    let stats = partial_stats.expect("a violation was counted");
    assert_eq!(stats.violation_count, Some(1));
    assert_eq!(stats.violations[0].name.as_deref(), Some("InvZero"));
}

#[test]
fn check_spec_honors_cfg_check_deadlock_false_when_input_unset() {
    let dir = std::env::temp_dir().join("tla_mcp_cfg_deadlock");
    std::fs::create_dir_all(&dir).unwrap();
    let spec_path = dir.join("Stuck.tla");
    let cfg_path = dir.join("Stuck.cfg");
    std::fs::write(
        &spec_path,
        "---- MODULE Stuck ----\nVARIABLE x\nInit == x = 0\nNext == x = 1 /\\ x' = 2\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg_path, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").unwrap();

    let input = CheckSpecInput {
        spec_path: spec_path.to_string_lossy().into_owned(),
        max_states: 10,
        max_depth: 10,
        max_seconds: 30,
        constants: BTreeMap::new(),
        symmetry: None,
        allow_deadlock: None,
        check_liveness: None,
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    };
    let out = runner::check_spec(&input);
    let _ = std::fs::remove_file(&spec_path);
    let _ = std::fs::remove_file(&cfg_path);
    let _ = std::fs::remove_dir(&dir);

    assert!(
        matches!(out.outcome, CheckOutcome::Ok { .. }),
        "cfg CHECK_DEADLOCK FALSE should make deadlock acceptable; got {:?}",
        out.outcome
    );
}

#[test]
fn check_spec_reports_deadlock_by_default_when_neither_cfg_nor_input_allows() {
    let dir = std::env::temp_dir().join("tla_mcp_no_cfg_deadlock");
    std::fs::create_dir_all(&dir).unwrap();
    let spec_path = dir.join("Stuck2.tla");
    std::fs::write(
        &spec_path,
        "---- MODULE Stuck2 ----\nVARIABLE x\nInit == x = 0\nNext == x = 1 /\\ x' = 2\n====\n",
    )
    .unwrap();

    let input = CheckSpecInput {
        spec_path: spec_path.to_string_lossy().into_owned(),
        max_states: 10,
        max_depth: 10,
        max_seconds: 30,
        constants: BTreeMap::new(),
        symmetry: None,
        allow_deadlock: None,
        check_liveness: None,
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    };
    let out = runner::check_spec(&input);
    let _ = std::fs::remove_file(&spec_path);
    let _ = std::fs::remove_dir(&dir);

    assert!(
        matches!(out.outcome, CheckOutcome::Deadlock { .. }),
        "with no cfg and allow_deadlock unset, deadlock should be reported; got {:?}",
        out.outcome
    );
}

#[test]
fn validate_spec_surfaces_parser_warnings() {
    let path = std::env::temp_dir().join("tla_mcp_warn_spec.tla");
    std::fs::write(
        &path,
        "---- MODULE WarnSpec ----\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nHalf == x / 2\n====\n",
    )
    .unwrap();
    let input = ValidateSpecInput {
        spec_path: path.to_string_lossy().into_owned(),
        constants: BTreeMap::new(),
        config_path: None,
        liveness_engine: None,
    };
    let out = runner::validate_spec(&input);
    let _ = std::fs::remove_file(&path);

    assert!(matches!(out.status, ValidationStatus::Ok));
    assert!(
        out.warnings
            .iter()
            .any(|w| w.message.contains("integer division")),
        "expected the integer-division warning; got {:?}",
        out.warnings
    );
}

#[test]
fn validate_spec_does_not_warn_about_an_infix_symbol_the_spec_extends() {
    let input = ValidateSpecInput {
        spec_path: pass_spec("circ_and_ampersand/ampersand_extends"),
        constants: BTreeMap::new(),
        config_path: None,
        liveness_engine: None,
    };
    let out = runner::validate_spec(&input);
    assert!(matches!(out.status, ValidationStatus::Ok));
    assert!(
        out.warnings.is_empty(),
        "`|` is defined by the extended AmpersandBase, so `Init` parses: {:?}",
        out.warnings
    );
}

#[test]
fn a_definition_that_fails_to_parse_is_a_warning_until_it_is_used() {
    let path = std::env::temp_dir().join("tla_mcp_bad_definition_spec.tla");
    std::fs::write(
        &path,
        "---- MODULE BadDef ----\nVARIABLE x\nInit == x = 0\nNext == x' = BadOp\nBadOp == [a |-> ]\n====\n",
    )
    .unwrap();
    let validated = runner::validate_spec(&ValidateSpecInput {
        spec_path: path.to_string_lossy().into_owned(),
        constants: BTreeMap::new(),
        config_path: None,
        liveness_engine: None,
    });
    let checked = runner::check_spec(&CheckSpecInput {
        spec_path: path.to_string_lossy().into_owned(),
        max_states: 10,
        max_depth: 10,
        max_seconds: 30,
        constants: BTreeMap::new(),
        symmetry: None,
        allow_deadlock: None,
        check_liveness: None,
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    });
    let _ = std::fs::remove_file(&path);

    assert!(matches!(validated.status, ValidationStatus::Ok));
    assert!(
        validated
            .warnings
            .iter()
            .any(|w| w.message.contains("'BadOp'")),
        "{:?}",
        validated.warnings
    );
    match checked.outcome {
        CheckOutcome::Error { error, .. } => assert!(
            error.message.contains(
                "`BadOp` is defined, but its definition did not parse: line 5, column 17"
            ),
            "{error:?}"
        ),
        other => panic!("using BadOp must report why it did not parse, got {other:?}"),
    }
}

#[test]
fn replay_scenario_returns_step_by_step_trace() {
    let input = ReplayScenarioInput {
        spec_path: pass_spec("base_counter"),
        scenario: "step: x' = 1\nstep: x' = 2\n".to_string(),
        constants: [("start_val".to_string(), "0".to_string())]
            .into_iter()
            .collect(),
        config_path: None,
        liveness_engine: None,
    };
    let out = runner::replay_scenario(&input);
    assert_eq!(out.schema_version, "3");
    assert!(
        matches!(out.status, ScenarioStatus::Ok),
        "expected ok, got {:?}",
        out.status
    );
    assert_eq!(out.trace.len(), 3, "initial state + 2 steps");
    assert_eq!(out.trace[0].step_index, None);
    assert_eq!(out.trace[1].step_index, Some(0));
    assert_eq!(out.trace[2].step_index, Some(1));
    let first = &out.trace[0].state;
    assert_eq!(first.vars.get("x").unwrap().display, "0");
    let last = &out.trace[2].state;
    assert_eq!(last.vars.get("x").unwrap().display, "2");
}

/// A step through a `LOCAL` instance of an extended module has the name of the instance
/// and its action in the trace, the statistics and a scenario.
#[test]
fn a_step_through_a_local_instance_is_named_as_written() {
    let dir = unique_temp_dir("local_instance_actions");
    for (file, text) in [
        (
            "Channel.tla",
            "---- MODULE Channel ----\nEXTENDS Naturals\nVARIABLE q\nSend == q < 5 /\\ q' = q + 1\n\
             Reset == q = 5 /\\ q' = 0\nStep == Send \\/ Reset\n====\n",
        ),
        (
            "User.tla",
            "---- MODULE User ----\nEXTENDS Naturals\nVARIABLE v\nLOCAL Ch == INSTANCE Channel WITH q <- v\n\
             Init == v = 0\nNext == Ch!Step \\/ (v = 9 /\\ v' = 1)\nLow == v < 3\n====\n",
        ),
        ("Root.tla", "---- MODULE Root ----\nEXTENDS User\n====\n"),
        ("Root.cfg", "INIT Init\nNEXT Next\nINVARIANT Low\n"),
    ] {
        std::fs::write(dir.join(file), text).unwrap();
    }
    let spec_path = dir.join("Root.tla").to_string_lossy().into_owned();
    let checked = runner::check_spec(&CheckSpecInput {
        spec_path: spec_path.clone(),
        max_states: 100,
        max_depth: 50,
        max_seconds: 30,
        constants: BTreeMap::new(),
        symmetry: None,
        allow_deadlock: None,
        check_liveness: None,
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    });
    let replayed = runner::replay_scenario(&ReplayScenarioInput {
        spec_path,
        scenario: "action: Ch.Send\naction: Ch.Send\n".to_string(),
        constants: BTreeMap::new(),
        config_path: None,
        liveness_engine: None,
    });
    let _ = std::fs::remove_dir_all(&dir);

    match checked.outcome {
        CheckOutcome::InvariantViolation { actions, stats, .. } => {
            let taken: Vec<&str> = actions.iter().flatten().map(AsRef::as_ref).collect();
            assert_eq!(taken, ["Ch.Send"; 3]);
            let counted = json!(stats);
            assert_eq!(counted["actions"][0]["name"], json!("Ch.Send"));
        }
        other => panic!("expected invariant_violation, got {other:?}"),
    }
    assert!(
        matches!(replayed.status, ScenarioStatus::Ok),
        "expected ok, got {:?}",
        replayed.status
    );
}

#[test]
fn replay_scenario_reports_failure_with_available_actions() {
    let input = ReplayScenarioInput {
        spec_path: pass_spec("base_counter"),
        scenario: "step: x' = 42\n".to_string(),
        constants: [("start_val".to_string(), "0".to_string())]
            .into_iter()
            .collect(),
        config_path: None,
        liveness_engine: None,
    };
    let out = runner::replay_scenario(&input);
    assert!(
        matches!(out.status, ScenarioStatus::Failed),
        "expected failed, got {:?}",
        out.status
    );
    let failure = out.failure.expect("failure info present");
    assert_eq!(failure.step_index, 0);
    assert!(!failure.available_actions.is_empty());
}

#[test]
fn check_spec_honors_cfg_constraint_directive() {
    let dir = std::env::temp_dir().join("tla_mcp_cfg_constraint");
    std::fs::create_dir_all(&dir).unwrap();
    let spec_path = dir.join("Counter.tla");
    let cfg_path = dir.join("Counter.cfg");
    std::fs::write(
        &spec_path,
        "---- MODULE Counter ----\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nBounded == x < 5\n====\n",
    )
    .unwrap();
    std::fs::write(
        &cfg_path,
        "INIT Init\nNEXT Next\nCONSTRAINT Bounded\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    let input = CheckSpecInput {
        spec_path: spec_path.to_string_lossy().into_owned(),
        max_states: 100,
        max_depth: 50,
        max_seconds: 30,
        constants: BTreeMap::new(),
        symmetry: None,
        allow_deadlock: None,
        check_liveness: None,
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    };
    let out = runner::check_spec(&input);
    let _ = std::fs::remove_file(&spec_path);
    let _ = std::fs::remove_file(&cfg_path);
    let _ = std::fs::remove_dir(&dir);

    match out.outcome {
        CheckOutcome::Ok { stats, .. } => {
            assert_eq!(
                stats.states_explored, 5,
                "Bounded constraint should cap at 5 states (x=0..4); got {}",
                stats.states_explored
            );
        }
        other => panic!("expected ok with bounded state space, got {:?}", other),
    }
}

#[test]
fn check_spec_honors_input_state_constraint() {
    let dir = std::env::temp_dir().join("tla_mcp_input_constraint");
    std::fs::create_dir_all(&dir).unwrap();
    let spec_path = dir.join("Counter2.tla");
    std::fs::write(
        &spec_path,
        "---- MODULE Counter2 ----\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\n====\n",
    )
    .unwrap();

    let input = CheckSpecInput {
        spec_path: spec_path.to_string_lossy().into_owned(),
        max_states: 100,
        max_depth: 50,
        max_seconds: 30,
        constants: BTreeMap::new(),
        symmetry: None,
        allow_deadlock: Some(true),
        check_liveness: None,
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: Some("x < 3".to_string()),
        liveness_engine: None,
        config_path: None,
    };
    let out = runner::check_spec(&input);
    let _ = std::fs::remove_file(&spec_path);
    let _ = std::fs::remove_dir(&dir);

    match out.outcome {
        CheckOutcome::Ok { stats, .. } => {
            assert_eq!(
                stats.states_explored, 3,
                "x<3 should cap at 3 states (x=0,1,2); got {}",
                stats.states_explored
            );
        }
        other => panic!("expected ok with bounded state space, got {:?}", other),
    }
}

#[test]
fn check_spec_reports_state_constraint_parse_error() {
    let input = CheckSpecInput {
        spec_path: pass_spec("base_counter"),
        max_states: 10,
        max_depth: 10,
        max_seconds: 30,
        constants: [("start_val".to_string(), "0".to_string())]
            .into_iter()
            .collect(),
        symmetry: None,
        allow_deadlock: Some(true),
        check_liveness: None,
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: Some(")))".to_string()),
        liveness_engine: None,
        config_path: None,
    };
    let out = runner::check_spec(&input);
    match out.outcome {
        CheckOutcome::Error { phase, error, .. } => {
            assert!(matches!(phase, ErrorPhase::Config));
            assert!(error.message.contains("state_constraint"));
        }
        other => panic!(
            "expected config error for bad state_constraint, got {:?}",
            other
        ),
    }
}

#[test]
fn check_spec_extracts_wf_from_non_spec_named_specification() {
    let dir = std::env::temp_dir().join("tla_mcp_wf_progress");
    std::fs::create_dir_all(&dir).unwrap();
    let spec_path = dir.join("Progress.tla");
    let cfg_path = dir.join("Progress.cfg");
    std::fs::write(
        &spec_path,
        "---- MODULE Progress ----\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Step == x' = x + 1 /\\ x < 3\n\
         vars == <<x>>\n\
         ProgressFormula == Init /\\ [][Step]_vars /\\ WF_vars(Step)\n\
         EventuallyDone == <>(x = 3)\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(
        &cfg_path,
        "SPECIFICATION ProgressFormula\n\
         PROPERTY EventuallyDone\n\
         CHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    let input = CheckSpecInput {
        spec_path: spec_path.to_string_lossy().into_owned(),
        max_states: 100,
        max_depth: 50,
        max_seconds: 30,
        constants: BTreeMap::new(),
        symmetry: None,
        allow_deadlock: None,
        check_liveness: Some(true),
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    };
    let out = runner::check_spec(&input);
    let _ = std::fs::remove_file(&spec_path);
    let _ = std::fs::remove_file(&cfg_path);
    let _ = std::fs::remove_dir(&dir);

    match out.outcome {
        CheckOutcome::Ok { .. } => {}
        CheckOutcome::Error { ref error, .. } if error.message.contains("WF") => {
            panic!(
                "WF_vars leaked into eval path — extraction did not run for non-*Spec named SPECIFICATION; got {:?}",
                out.outcome
            );
        }
        other => panic!("expected ok, got {:?}", other),
    }
}

#[test]
fn check_spec_handles_wf_in_spec_named_definition() {
    let dir = std::env::temp_dir().join("tla_mcp_wf_spec_named");
    std::fs::create_dir_all(&dir).unwrap();
    let spec_path = dir.join("WithSpec.tla");
    let cfg_path = dir.join("WithSpec.cfg");
    std::fs::write(
        &spec_path,
        "---- MODULE WithSpec ----\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Step == x' = x + 1 /\\ x < 3\n\
         vars == <<x>>\n\
         Spec == Init /\\ [][Step]_vars /\\ WF_vars(Step)\n\
         EventuallyDone == <>(x = 3)\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(
        &cfg_path,
        "SPECIFICATION Spec\n\
         PROPERTY EventuallyDone\n\
         CHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    let input = CheckSpecInput {
        spec_path: spec_path.to_string_lossy().into_owned(),
        max_states: 100,
        max_depth: 50,
        max_seconds: 30,
        constants: BTreeMap::new(),
        symmetry: None,
        allow_deadlock: None,
        check_liveness: Some(true),
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    };
    let out = runner::check_spec(&input);
    let _ = std::fs::remove_file(&spec_path);
    let _ = std::fs::remove_file(&cfg_path);
    let _ = std::fs::remove_dir(&dir);

    match out.outcome {
        CheckOutcome::Ok { .. } => {}
        other => panic!(
            "expected ok for *Spec named SPECIFICATION with WF, got {:?}",
            other
        ),
    }
}

#[test]
fn check_spec_detects_leads_to_violation_in_sub_scc() {
    let dir = std::env::temp_dir().join("tla_mcp_leads_to_sub_scc");
    std::fs::create_dir_all(&dir).unwrap();
    let spec_path = dir.join("RwStarve.tla");
    let cfg_path = dir.join("RwStarve.cfg");
    std::fs::write(
        &spec_path,
        "---- MODULE RwStarve ----\n\
         EXTENDS Naturals\n\
         CONSTANT MaxReaders\n\
         VARIABLES readers, writer, writerWaiting\n\
         vars == << readers, writer, writerWaiting >>\n\
         Init == readers = 0 /\\ writer = \"none\" /\\ writerWaiting = FALSE\n\
         ReaderArrive  == writer = \"none\" /\\ readers + 1 <= MaxReaders\n\
                       /\\ readers' = readers + 1 /\\ UNCHANGED <<writer, writerWaiting>>\n\
         ReaderLeave   == readers > 0 /\\ readers' = readers - 1\n\
                       /\\ UNCHANGED <<writer, writerWaiting>>\n\
         WriterRequest == ~writerWaiting /\\ writer = \"none\"\n\
                       /\\ writerWaiting' = TRUE /\\ UNCHANGED <<readers, writer>>\n\
         WriterAcquire == writerWaiting /\\ readers = 0 /\\ writer = \"none\"\n\
                       /\\ writer' = \"active\" /\\ writerWaiting' = FALSE /\\ UNCHANGED readers\n\
         WriterRelease == writer = \"active\" /\\ writer' = \"none\"\n\
                       /\\ UNCHANGED <<readers, writerWaiting>>\n\
         Next == ReaderArrive \\/ ReaderLeave \\/ WriterRequest \\/ WriterAcquire \\/ WriterRelease\n\
         Spec == Init /\\ [][Next]_vars /\\ WF_vars(ReaderLeave) /\\ WF_vars(WriterAcquire)\n\
         Live == writerWaiting ~> writer = \"active\"\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(
        &cfg_path,
        "SPECIFICATION Spec\nCONSTANT MaxReaders = 2\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    let input = CheckSpecInput {
        spec_path: spec_path.to_string_lossy().into_owned(),
        max_states: 100,
        max_depth: 50,
        max_seconds: 30,
        constants: BTreeMap::new(),
        symmetry: None,
        allow_deadlock: None,
        check_liveness: Some(true),
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    };
    let out = runner::check_spec(&input);
    let _ = std::fs::remove_file(&spec_path);
    let _ = std::fs::remove_file(&cfg_path);
    let _ = std::fs::remove_dir(&dir);

    match out.outcome {
        CheckOutcome::LivenessViolation {
            property,
            prefix,
            cycle,
            ..
        } => {
            assert_eq!(property, "Live", "the violation must name the PROPERTY");
            assert!(!prefix.is_empty() || !cycle.is_empty());
        }
        other => panic!(
            "expected liveness_violation for starvation cycle, got {:?}",
            other
        ),
    }
}

#[test]
fn check_spec_does_not_report_leads_to_violation_when_subscc_unreachable() {
    let dir = std::env::temp_dir().join("tla_mcp_leads_to_fixed");
    std::fs::create_dir_all(&dir).unwrap();
    let spec_path = dir.join("RwFixed.tla");
    let cfg_path = dir.join("RwFixed.cfg");
    std::fs::write(
        &spec_path,
        "---- MODULE RwFixed ----\n\
         EXTENDS Naturals\n\
         CONSTANT MaxReaders\n\
         VARIABLES readers, writer, writerWaiting\n\
         vars == << readers, writer, writerWaiting >>\n\
         Init == readers = 0 /\\ writer = \"none\" /\\ writerWaiting = FALSE\n\
         ReaderArrive  == writer = \"none\" /\\ ~writerWaiting /\\ readers + 1 <= MaxReaders\n\
                       /\\ readers' = readers + 1 /\\ UNCHANGED <<writer, writerWaiting>>\n\
         ReaderLeave   == readers > 0 /\\ readers' = readers - 1\n\
                       /\\ UNCHANGED <<writer, writerWaiting>>\n\
         WriterRequest == ~writerWaiting /\\ writer = \"none\"\n\
                       /\\ writerWaiting' = TRUE /\\ UNCHANGED <<readers, writer>>\n\
         WriterAcquire == writerWaiting /\\ readers = 0 /\\ writer = \"none\"\n\
                       /\\ writer' = \"active\" /\\ writerWaiting' = FALSE /\\ UNCHANGED readers\n\
         WriterRelease == writer = \"active\" /\\ writer' = \"none\"\n\
                       /\\ UNCHANGED <<readers, writerWaiting>>\n\
         Next == ReaderArrive \\/ ReaderLeave \\/ WriterRequest \\/ WriterAcquire \\/ WriterRelease\n\
         Spec == Init /\\ [][Next]_vars /\\ WF_vars(ReaderLeave) /\\ WF_vars(WriterAcquire)\n\
         Live == writerWaiting ~> writer = \"active\"\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(
        &cfg_path,
        "SPECIFICATION Spec\nCONSTANT MaxReaders = 2\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    let input = CheckSpecInput {
        spec_path: spec_path.to_string_lossy().into_owned(),
        max_states: 100,
        max_depth: 50,
        max_seconds: 30,
        constants: BTreeMap::new(),
        symmetry: None,
        allow_deadlock: None,
        check_liveness: Some(true),
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    };
    let out = runner::check_spec(&input);
    let _ = std::fs::remove_file(&spec_path);
    let _ = std::fs::remove_file(&cfg_path);
    let _ = std::fs::remove_dir(&dir);

    match out.outcome {
        CheckOutcome::Ok { .. } => {}
        other => panic!(
            "fixed rwlock spec should satisfy leads-to (no !Q sub-cycle reachable from P-state via !Q transitions); got {:?}",
            other
        ),
    }
}

#[test]
fn check_spec_enforces_wf_vars_for_unfair_cycle_inside_larger_scc() {
    let dir = std::env::temp_dir().join("tla_mcp_wf_embedded_cycle");
    std::fs::create_dir_all(&dir).unwrap();
    let spec_path = dir.join("Hold.tla");
    let cfg_path = dir.join("Hold.cfg");
    std::fs::write(
        &spec_path,
        "---- MODULE Hold ----\n\
         EXTENDS Naturals\n\
         VARIABLES x, y\n\
         vars == << x, y >>\n\
         Init == x = \"free\" /\\ y = 0\n\
         Hold   == x = \"free\" /\\ x' = \"held\" /\\ y' = y\n\
         Tick   == x = \"held\" /\\ y' = (y + 1) % 2 /\\ x' = \"held\"\n\
         Expire == x = \"held\" /\\ x' = \"free\" /\\ y' = 0\n\
         Next == Hold \\/ Tick \\/ Expire\n\
         Spec == Init /\\ [][Next]_vars /\\ WF_vars(Expire)\n\
         Live == (x = \"held\") ~> (x = \"free\")\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(&cfg_path, "SPECIFICATION Spec\nPROPERTY Live\n").unwrap();

    let input = CheckSpecInput {
        spec_path: spec_path.to_string_lossy().into_owned(),
        max_states: 100,
        max_depth: 50,
        max_seconds: 30,
        constants: BTreeMap::new(),
        symmetry: None,
        allow_deadlock: None,
        check_liveness: Some(true),
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    };
    let out = runner::check_spec(&input);
    let _ = std::fs::remove_file(&spec_path);
    let _ = std::fs::remove_file(&cfg_path);
    let _ = std::fs::remove_dir(&dir);

    match out.outcome {
        CheckOutcome::Ok { .. } => {}
        other => panic!(
            "WF_vars(Expire) forbids the held-forever cycle, so Live must hold; got {:?}",
            other
        ),
    }
}

#[test]
fn check_spec_expands_quantified_fairness_and_leads_to_property() {
    let dir = std::env::temp_dir().join("tla_mcp_quantified_temporal");
    std::fs::create_dir_all(&dir).unwrap();
    let spec_path = dir.join("Seats.tla");
    let cfg_path = dir.join("Seats.cfg");
    let module = "---- MODULE Seats ----\n\
         EXTENDS Naturals\n\
         CONSTANT Seats\n\
         VARIABLES status, tick\n\
         vars == << status, tick >>\n\
         Init == status = [s \\in Seats |-> \"free\"] /\\ tick = 0\n\
         Hold(s)   == status[s] = \"free\" /\\ status' = [status EXCEPT ![s] = \"held\"] /\\ tick' = tick\n\
         Tick      == tick' = (tick + 1) % 2 /\\ status' = status\n\
         Expire(s) == status[s] = \"held\" /\\ status' = [status EXCEPT ![s] = \"free\"] /\\ tick' = 0\n\
         Next == Tick \\/ (\\E s \\in Seats : Hold(s) \\/ Expire(s))\n\
         FAIR_SPEC\n\
         Released(s) == status[s] = \"free\"\n\
         SeatReleases == \\A s \\in Seats : (status[s] = \"held\") ~> Released(s)\n\
         ====\n";

    let run = |fair: bool| {
        let spec_line = if fair {
            "Spec == Init /\\ [][Next]_vars /\\ (\\A s \\in Seats : WF_vars(Expire(s)))"
        } else {
            "Spec == Init /\\ [][Next]_vars"
        };
        std::fs::write(&spec_path, module.replace("FAIR_SPEC", spec_line)).unwrap();
        std::fs::write(
            &cfg_path,
            "CONSTANT Seats = {s1, s2}\nSPECIFICATION Spec\nPROPERTY SeatReleases\n",
        )
        .unwrap();
        let input = CheckSpecInput {
            spec_path: spec_path.to_string_lossy().into_owned(),
            max_states: 200,
            max_depth: 50,
            max_seconds: 30,
            constants: BTreeMap::new(),
            symmetry: None,
            allow_deadlock: None,
            check_liveness: Some(true),
            symbolic_integers: None,
            count_satisfying: vec![],
            continue_on_violation: false,
            state_constraint: None,
            liveness_engine: None,
            config_path: None,
        };
        runner::check_spec(&input).outcome
    };

    let with_fairness = run(true);
    let without_fairness = run(false);
    let _ = std::fs::remove_file(&spec_path);
    let _ = std::fs::remove_file(&cfg_path);
    let _ = std::fs::remove_dir(&dir);

    match with_fairness {
        CheckOutcome::Ok {
            properties_checked, ..
        } => assert_eq!(properties_checked, vec!["SeatReleases".to_string()]),
        other => panic!(
            "quantified WF_vars(Expire(s)) must make the per-seat leads-to hold; got {:?}",
            other
        ),
    }
    match without_fairness {
        CheckOutcome::LivenessViolation { property, .. } => {
            assert_eq!(
                property, "SeatReleases",
                "every per-seat instance must carry the PROPERTY's name"
            );
        }
        other => panic!(
            "without fairness a seat can stay held forever, so SeatReleases must be violated; got {:?}",
            other
        ),
    }
}

#[test]
fn check_spec_routes_cfg_temporal_property_to_liveness_checker() {
    let dir = std::env::temp_dir().join("tla_mcp_cfg_temporal_property");
    std::fs::create_dir_all(&dir).unwrap();
    let spec_path = dir.join("LivenessRepro.tla");
    let cfg_path = dir.join("LivenessRepro.cfg");

    let module = "---- MODULE LivenessRepro ----\n\
         EXTENDS Naturals\n\
         VARIABLE x\n\
         vars == <<x>>\n\
         Init == x = 0\n\
         Step == x = 0 /\\ x' = 1\n\
         Next == Step \\/ UNCHANGED x\n\
         FAIR_SPEC\n\
         TypeOK == x \\in 0..1\n\
         Eventually1 == <>(x = 1)\n\
         ====\n";

    let run = |fair: bool| {
        let spec_line = if fair {
            "Spec == Init /\\ [][Next]_vars /\\ WF_vars(Step)"
        } else {
            "Spec == Init /\\ [][Next]_vars"
        };
        std::fs::write(&spec_path, module.replace("FAIR_SPEC", spec_line)).unwrap();
        std::fs::write(
            &cfg_path,
            "SPECIFICATION Spec\nINVARIANTS\n    TypeOK\nPROPERTY\n    Eventually1\n",
        )
        .unwrap();
        let input = CheckSpecInput {
            spec_path: spec_path.to_string_lossy().into_owned(),
            max_states: 100,
            max_depth: 20,
            max_seconds: 15,
            constants: BTreeMap::new(),
            symmetry: None,
            allow_deadlock: None,
            check_liveness: Some(true),
            symbolic_integers: None,
            count_satisfying: vec![],
            continue_on_violation: false,
            state_constraint: None,
            liveness_engine: None,
            config_path: None,
        };
        runner::check_spec(&input).outcome
    };

    let with_fairness = run(true);
    let without_fairness = run(false);
    let _ = std::fs::remove_file(&spec_path);
    let _ = std::fs::remove_file(&cfg_path);
    let _ = std::fs::remove_dir(&dir);

    match with_fairness {
        CheckOutcome::Ok {
            properties_checked, ..
        } => assert_eq!(properties_checked, vec!["Eventually1".to_string()]),
        other => panic!(
            "WF_vars(Step) forces x to reach 1, so <>(x=1) must hold; got {:?}",
            other
        ),
    }
    match without_fairness {
        CheckOutcome::LivenessViolation { property, .. } => {
            assert_eq!(
                property, "Eventually1",
                "the violation must name the PROPERTY"
            );
        }
        other => panic!(
            "without fairness x can stall at 0 forever, so <>(x=1) must be violated; got {:?}",
            other
        ),
    }
}

#[test]
fn check_spec_reports_fair_sub_cycle_when_an_unfair_sub_cycle_shares_the_scc() {
    let dir = std::env::temp_dir().join("tla_mcp_two_violating_sub_cycles");
    std::fs::create_dir_all(&dir).unwrap();
    let spec_path = dir.join("TwoCycle.tla");
    let cfg_path = dir.join("TwoCycle.cfg");
    std::fs::write(
        &spec_path,
        "---- MODULE TwoCycle ----\n\
         VARIABLES loc\n\
         vars == << loc >>\n\
         Init == loc = \"hub\"\n\
         EnterA == loc = \"hub\" /\\ loc' = \"a1\"\n\
         EnterB == loc = \"hub\" /\\ loc' = \"b1\"\n\
         StepA  == (loc = \"a1\" /\\ loc' = \"a2\") \\/ (loc = \"a2\" /\\ loc' = \"a1\")\n\
         StepB  == (loc = \"b1\" /\\ loc' = \"b2\") \\/ (loc = \"b2\" /\\ loc' = \"b1\")\n\
         Escape == (loc = \"b1\" \\/ loc = \"b2\") /\\ loc' = \"hub\"\n\
         LeaveA == loc = \"a2\" /\\ loc' = \"hub\"\n\
         Next == EnterA \\/ EnterB \\/ StepA \\/ StepB \\/ Escape \\/ LeaveA\n\
         Spec == Init /\\ [][Next]_vars /\\ WF_vars(Escape)\n\
         P == (loc = \"a1\") \\/ (loc = \"b1\")\n\
         Q == loc = \"hub\"\n\
         Live == P ~> Q\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(&cfg_path, "SPECIFICATION Spec\nPROPERTY Live\n").unwrap();

    let input = CheckSpecInput {
        spec_path: spec_path.to_string_lossy().into_owned(),
        max_states: 100,
        max_depth: 50,
        max_seconds: 30,
        constants: BTreeMap::new(),
        symmetry: None,
        allow_deadlock: None,
        check_liveness: Some(true),
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    };
    let out = runner::check_spec(&input);
    let _ = std::fs::remove_file(&spec_path);
    let _ = std::fs::remove_file(&cfg_path);
    let _ = std::fs::remove_dir(&dir);

    match out.outcome {
        CheckOutcome::LivenessViolation { .. } => {}
        other => panic!(
            "the a1<->a2 cycle is a fair behavior where P holds but Q is never reached, so Live must be violated even though the unfair b cycle shares the SCC; got {:?}",
            other
        ),
    }
}

#[test]
fn validate_spec_surfaces_resolved_constants() {
    let input = ValidateSpecInput {
        spec_path: pass_spec("base_counter"),
        constants: [("start_val".to_string(), "42".to_string())]
            .into_iter()
            .collect(),
        config_path: None,
        liveness_engine: None,
    };
    let out = runner::validate_spec(&input);
    assert!(matches!(out.status, ValidationStatus::Ok));
    let summary = out.spec.expect("summary present");
    assert_eq!(summary.constants.len(), 1);
    let binding = &summary.constants[0];
    assert_eq!(binding.name, "start_val");
    let value = binding.value.as_ref().expect("value resolved");
    assert_eq!(value.display, "42");
    assert_eq!(value.json, json!(42));
}

#[test]
fn validate_spec_lists_unbound_constants_with_no_value() {
    let input = ValidateSpecInput {
        spec_path: pass_spec("base_counter"),
        constants: BTreeMap::new(),
        config_path: None,
        liveness_engine: None,
    };
    let out = runner::validate_spec(&input);
    let summary = out.spec.expect("summary present");
    assert_eq!(summary.constants.len(), 1);
    assert_eq!(summary.constants[0].name, "start_val");
    assert!(
        summary.constants[0].value.is_none(),
        "unbound constant should have value: None"
    );
}

#[test]
fn check_spec_reports_max_seconds_when_time_budget_exhausted() {
    let dir = std::env::temp_dir().join("tla_mcp_max_seconds");
    std::fs::create_dir_all(&dir).unwrap();
    let spec_path = dir.join("Big.tla");
    std::fs::write(
        &spec_path,
        "---- MODULE Big ----\n\
         EXTENDS Naturals\n\
         CONSTANT N\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == x' = (x + 1) % N\n\
         ====\n",
    )
    .unwrap();

    let input = CheckSpecInput {
        spec_path: spec_path.to_string_lossy().into_owned(),
        max_states: 1_000_000,
        max_depth: 1_000_000,
        max_seconds: 0,
        constants: [("N".to_string(), "100".to_string())].into_iter().collect(),
        symmetry: None,
        allow_deadlock: Some(true),
        check_liveness: None,
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    };
    let out = runner::check_spec(&input);
    let _ = std::fs::remove_file(&spec_path);
    let _ = std::fs::remove_dir(&dir);

    match out.outcome {
        CheckOutcome::LimitReached { limit, stats } => {
            assert!(
                matches!(limit, LimitKind::MaxSeconds),
                "expected MaxSeconds limit, got {:?}",
                limit
            );
            assert!(
                stats.elapsed_secs >= 0.0,
                "stats should include elapsed time"
            );
        }
        other => panic!(
            "max_seconds=0 must always fire on the first BFS iteration; got {:?}",
            other
        ),
    }
}

#[test]
fn check_spec_reports_max_seconds_when_liveness_phase_runs_with_zero_budget() {
    let dir = std::env::temp_dir().join("tla_mcp_max_seconds_liveness");
    std::fs::create_dir_all(&dir).unwrap();
    let spec_path = dir.join("LivenessBudget.tla");
    let cfg_path = dir.join("LivenessBudget.cfg");
    std::fs::write(
        &spec_path,
        "---- MODULE LivenessBudget ----\n\
         EXTENDS Naturals\n\
         VARIABLE x\n\
         vars == << x >>\n\
         Init == x = 0\n\
         Step == x' = (x + 1) % 3\n\
         Next == Step\n\
         Spec == Init /\\ [][Next]_vars /\\ WF_vars(Step)\n\
         EventuallyDone == <>(x = 2)\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(
        &cfg_path,
        "SPECIFICATION Spec\nPROPERTY EventuallyDone\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    let input = CheckSpecInput {
        spec_path: spec_path.to_string_lossy().into_owned(),
        max_states: 1_000_000,
        max_depth: 1_000_000,
        max_seconds: 0,
        constants: BTreeMap::new(),
        symmetry: None,
        allow_deadlock: None,
        check_liveness: Some(true),
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    };
    let out = runner::check_spec(&input);
    let _ = std::fs::remove_file(&spec_path);
    let _ = std::fs::remove_file(&cfg_path);
    let _ = std::fs::remove_dir(&dir);

    match out.outcome {
        CheckOutcome::LimitReached { limit, .. } => {
            assert!(
                matches!(limit, LimitKind::MaxSeconds),
                "expected MaxSeconds, got {:?}",
                limit
            );
        }
        other => panic!(
            "max_seconds=0 with check_liveness must return LimitReached regardless of which phase fires the check; got {:?}",
            other
        ),
    }
}

#[test]
fn check_spec_leads_to_violation_cycle_contains_state_where_p_holds() {
    let dir = std::env::temp_dir().join("tla_mcp_leads_to_cycle_p");
    std::fs::create_dir_all(&dir).unwrap();
    let spec_path = dir.join("RwStarve2.tla");
    let cfg_path = dir.join("RwStarve2.cfg");
    std::fs::write(
        &spec_path,
        "---- MODULE RwStarve2 ----\n\
         EXTENDS Naturals\n\
         CONSTANT MaxReaders\n\
         VARIABLES readers, writer, writerWaiting\n\
         vars == << readers, writer, writerWaiting >>\n\
         Init == readers = 0 /\\ writer = \"none\" /\\ writerWaiting = FALSE\n\
         ReaderArrive  == writer = \"none\" /\\ readers + 1 <= MaxReaders\n\
                       /\\ readers' = readers + 1 /\\ UNCHANGED <<writer, writerWaiting>>\n\
         ReaderLeave   == readers > 0 /\\ readers' = readers - 1\n\
                       /\\ UNCHANGED <<writer, writerWaiting>>\n\
         WriterRequest == ~writerWaiting /\\ writer = \"none\"\n\
                       /\\ writerWaiting' = TRUE /\\ UNCHANGED <<readers, writer>>\n\
         WriterAcquire == writerWaiting /\\ readers = 0 /\\ writer = \"none\"\n\
                       /\\ writer' = \"active\" /\\ writerWaiting' = FALSE /\\ UNCHANGED readers\n\
         WriterRelease == writer = \"active\" /\\ writer' = \"none\"\n\
                       /\\ UNCHANGED <<readers, writerWaiting>>\n\
         Next == ReaderArrive \\/ ReaderLeave \\/ WriterRequest \\/ WriterAcquire \\/ WriterRelease\n\
         Spec == Init /\\ [][Next]_vars /\\ WF_vars(ReaderLeave) /\\ WF_vars(WriterAcquire)\n\
         Live == writerWaiting ~> writer = \"active\"\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(
        &cfg_path,
        "SPECIFICATION Spec\nCONSTANT MaxReaders = 2\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    let input = CheckSpecInput {
        spec_path: spec_path.to_string_lossy().into_owned(),
        max_states: 100,
        max_depth: 50,
        max_seconds: 30,
        constants: BTreeMap::new(),
        symmetry: None,
        allow_deadlock: None,
        check_liveness: Some(true),
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    };
    let out = runner::check_spec(&input);
    let _ = std::fs::remove_file(&spec_path);
    let _ = std::fs::remove_file(&cfg_path);
    let _ = std::fs::remove_dir(&dir);

    match out.outcome {
        CheckOutcome::LivenessViolation { cycle, prefix, .. } => {
            let cycle_has_p = cycle.iter().any(|s| {
                s.vars
                    .get("writerWaiting")
                    .map(|v| v.json == json!(true))
                    .unwrap_or(false)
            });
            assert!(
                cycle_has_p,
                "leads-to violation cycle must contain at least one P-state (writerWaiting=TRUE) — reported cycle was {:?}",
                cycle
            );
            assert!(
                !prefix.is_empty(),
                "prefix should describe how the cycle is reached"
            );
        }
        other => panic!("expected liveness_violation, got {:?}", other),
    }
}

#[test]
fn check_spec_cli_constants_override_cfg_constants() {
    let dir = std::env::temp_dir().join("tla_mcp_cli_overrides_cfg");
    std::fs::create_dir_all(&dir).unwrap();
    let spec_path = dir.join("BoundedCounter.tla");
    let cfg_path = dir.join("BoundedCounter.cfg");
    std::fs::write(
        &spec_path,
        "---- MODULE BoundedCounter ----\n\
         EXTENDS Naturals\n\
         CONSTANT Cap\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == x' = x + 1 /\\ x' < Cap\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(&cfg_path, "CONSTANT Cap = 5\nCHECK_DEADLOCK FALSE\n").unwrap();

    let input = CheckSpecInput {
        spec_path: spec_path.to_string_lossy().into_owned(),
        max_states: 1000,
        max_depth: 100,
        max_seconds: 30,
        constants: [("Cap".to_string(), "10".to_string())]
            .into_iter()
            .collect(),
        symmetry: None,
        allow_deadlock: None,
        check_liveness: None,
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    };
    let out = runner::check_spec(&input);
    let _ = std::fs::remove_file(&spec_path);
    let _ = std::fs::remove_file(&cfg_path);
    let _ = std::fs::remove_dir(&dir);

    match out.outcome {
        CheckOutcome::Ok { stats, .. } => {
            assert_eq!(
                stats.states_explored, 10,
                "CLI Cap=10 should win over cfg Cap=5; got {} states (cfg-bound would be 5)",
                stats.states_explored
            );
        }
        other => panic!("expected ok with CLI-overridden bound, got {:?}", other),
    }
}

const DEMO_MANIFEST: &str = "test_cases/demo/Counter.demo.json";

fn unique_temp_dir(tag: &str) -> PathBuf {
    let mut p = std::env::temp_dir();
    p.push(format!("tla_demo_{}_{}", tag, std::process::id()));
    let _ = std::fs::remove_dir_all(&p);
    std::fs::create_dir_all(&p).expect("create temp dir");
    p
}

#[test]
fn validate_demo_passes_and_includes_traces() {
    let out = runner::validate_demo(&ValidateDemoInput {
        manifest_path: DEMO_MANIFEST.to_string(),
    });
    assert!(
        matches!(out.status, DemoStatus::Passed),
        "expected Passed, got {:?} ({:?})",
        out.status,
        out.error
    );
    assert_eq!(out.beats.len(), 2);
    assert_eq!(out.title.as_deref(), Some("Counter overflow demo"));

    let compare_beat = out
        .beats
        .iter()
        .find(|b| b.runs.len() == 2)
        .expect("a compare beat with two variant runs");
    assert!(compare_beat.passed);
    assert!(out.beats[0].runs[0].trace.len() >= 2);
    assert!(out.beats[0].runs[0].assertions.iter().all(|a| a.passed));
}

/// `validate_demo` evaluates the ASSUMEs with `TLCGet("config").deadlock` read
/// from each variant's cfg, as TLC does: under `CHECK_DEADLOCK FALSE` the
/// ASSUME `TLCGet("config").deadlock = FALSE` holds, and without it the ASSUME
/// is reported by where it is written.
#[test]
fn validate_demo_reads_check_deadlock_in_tlcget_config() {
    let out = runner::validate_demo(&ValidateDemoInput {
        manifest_path: "test_cases/should_pass/assume_effects/assume_config_deadlock.demo.json"
            .to_string(),
    });
    let failure = |index: usize| {
        out.beats[index]
            .runs
            .first()
            .and_then(|run| run.failure.clone())
    };
    assert!(out.beats[0].passed, "{:?}", failure(0));
    assert_eq!(
        failure(1).as_deref(),
        Some(
            "prepare spec failed: the ASSUME at line 4, col 8 of module assume_config_deadlock evaluated to FALSE"
        ),
    );
}

#[test]
fn validate_demo_reports_error_for_missing_manifest() {
    let out = runner::validate_demo(&ValidateDemoInput {
        manifest_path: "does_not_exist.demo.json".to_string(),
    });
    assert!(matches!(out.status, DemoStatus::Error));
    assert!(out.error.is_some());
}

#[test]
fn append_beat_validate_only_does_not_write() {
    let out = runner::append_beat(&AppendBeatInput {
        manifest_path: DEMO_MANIFEST.to_string(),
        title: "preview only".to_string(),
        variant: Some("low".to_string()),
        compare: Vec::new(),
        scenario: vec!["action: Inc".to_string()],
        note: None,
        expect: vec!["final: x = 1".to_string()],
        expect_per_variant: BTreeMap::new(),
        validate_only: true,
    });
    assert!(!out.written);
    assert!(matches!(out.status, DemoStatus::Passed));
}

#[test]
fn append_beat_writes_and_reloads() {
    let dir = unique_temp_dir("append");
    std::fs::copy("test_cases/demo/Counter.tla", dir.join("Counter.tla")).unwrap();
    std::fs::copy(DEMO_MANIFEST, dir.join("Counter.demo.json")).unwrap();
    let manifest_path = dir.join("Counter.demo.json").to_string_lossy().to_string();

    let out = runner::append_beat(&AppendBeatInput {
        manifest_path: manifest_path.clone(),
        title: "Reset returns to zero".to_string(),
        variant: Some("low".to_string()),
        compare: Vec::new(),
        scenario: vec!["action: Inc".to_string(), "action: Reset".to_string()],
        note: Some("reset clears the counter".to_string()),
        expect: vec!["final: x = 0".to_string()],
        expect_per_variant: BTreeMap::new(),
        validate_only: false,
    });
    assert!(matches!(out.status, DemoStatus::Passed), "{:?}", out.error);
    assert!(out.written);

    let reloaded = runner::validate_demo(&ValidateDemoInput {
        manifest_path: manifest_path.clone(),
    });
    assert_eq!(reloaded.beats.len(), 3);
    assert!(matches!(reloaded.status, DemoStatus::Passed));

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn append_beat_rejects_unknown_variant() {
    let dir = unique_temp_dir("badvariant");
    std::fs::copy("test_cases/demo/Counter.tla", dir.join("Counter.tla")).unwrap();
    std::fs::copy(DEMO_MANIFEST, dir.join("Counter.demo.json")).unwrap();
    let manifest_path = dir.join("Counter.demo.json").to_string_lossy().to_string();

    let out = runner::append_beat(&AppendBeatInput {
        manifest_path: manifest_path.clone(),
        title: "bad".to_string(),
        variant: Some("nope".to_string()),
        compare: Vec::new(),
        scenario: vec!["action: Inc".to_string()],
        note: None,
        expect: Vec::new(),
        expect_per_variant: BTreeMap::new(),
        validate_only: false,
    });
    assert!(matches!(out.status, DemoStatus::Error));
    assert!(!out.written);

    let reloaded = runner::validate_demo(&ValidateDemoInput { manifest_path });
    assert_eq!(reloaded.beats.len(), 2, "broken beat must not be persisted");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn append_beat_does_not_write_when_assertion_fails() {
    let dir = unique_temp_dir("failassert");
    std::fs::copy("test_cases/demo/Counter.tla", dir.join("Counter.tla")).unwrap();
    std::fs::copy(DEMO_MANIFEST, dir.join("Counter.demo.json")).unwrap();
    let manifest_path = dir.join("Counter.demo.json").to_string_lossy().to_string();

    let out = runner::append_beat(&AppendBeatInput {
        manifest_path: manifest_path.clone(),
        title: "runs but expectation is wrong".to_string(),
        variant: Some("low".to_string()),
        compare: Vec::new(),
        scenario: vec!["action: Inc".to_string()],
        note: None,
        expect: vec!["final: x = 99".to_string()],
        expect_per_variant: BTreeMap::new(),
        validate_only: false,
    });
    assert!(matches!(out.status, DemoStatus::Failed));
    assert!(
        !out.written,
        "a beat with a failing assertion must not be persisted"
    );
    let beat = out.beat.expect("summary returned for diagnosis");
    assert!(beat.runs[0].assertions.iter().any(|a| !a.passed));

    let reloaded = runner::validate_demo(&ValidateDemoInput { manifest_path });
    assert_eq!(
        reloaded.beats.len(),
        2,
        "failing beat must not be persisted"
    );

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn export_demo_doc_writes_markdown() {
    let dir = unique_temp_dir("doc");
    let out_path = dir.join("walkthrough.md").to_string_lossy().to_string();

    let out = runner::export_demo_doc(&ExportDemoDocInput {
        manifest_path: DEMO_MANIFEST.to_string(),
        out_path: out_path.clone(),
    });
    assert!(matches!(out.status, DemoStatus::Passed), "{:?}", out.error);
    assert_eq!(out.written_path.as_deref(), Some(out_path.as_str()));

    let contents = std::fs::read_to_string(&out_path).unwrap();
    assert!(contents.contains("Counter overflow demo"));
    assert!(contents.contains("action: Inc"));
    assert!(contents.contains('✓'));

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn validate_demo_loads_toml_manifest() {
    let dir = unique_temp_dir("toml_load");
    std::fs::copy("test_cases/demo/Counter.tla", dir.join("Counter.tla")).unwrap();
    let manifest_path = dir.join("Counter.demo.toml");
    std::fs::write(
        &manifest_path,
        r#"
title = "toml demo"
[variants.low]
spec = "Counter.tla"
constants = { Max = "2" }
[[beats]]
title = "one increment"
variant = "low"
scenario = ["action: Inc"]
expect = ["final: x = 1", "all: x <= Max"]
"#,
    )
    .unwrap();

    let out = runner::validate_demo(&ValidateDemoInput {
        manifest_path: manifest_path.to_string_lossy().to_string(),
    });
    assert!(matches!(out.status, DemoStatus::Passed), "{:?}", out.error);
    assert_eq!(out.beats.len(), 1);

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn append_beat_preserves_toml_format() {
    let dir = unique_temp_dir("toml_append");
    std::fs::copy("test_cases/demo/Counter.tla", dir.join("Counter.tla")).unwrap();
    let manifest_path = dir.join("Counter.demo.toml");
    std::fs::write(
        &manifest_path,
        r#"
title = "toml demo"
[variants.low]
spec = "Counter.tla"
constants = { Max = "2" }
[[beats]]
title = "one increment"
variant = "low"
scenario = ["action: Inc"]
expect = ["final: x = 1"]
"#,
    )
    .unwrap();
    let mp = manifest_path.to_string_lossy().to_string();

    let out = runner::append_beat(&AppendBeatInput {
        manifest_path: mp.clone(),
        title: "reset to zero".to_string(),
        variant: Some("low".to_string()),
        compare: Vec::new(),
        scenario: vec!["action: Inc".to_string(), "action: Reset".to_string()],
        note: None,
        expect: vec!["final: x = 0".to_string()],
        expect_per_variant: BTreeMap::new(),
        validate_only: false,
    });
    assert!(matches!(out.status, DemoStatus::Passed), "{:?}", out.error);
    assert!(out.written);

    let written = std::fs::read_to_string(&manifest_path).unwrap();
    assert!(
        written.contains("[[beats]]"),
        "file must stay TOML, got:\n{}",
        written
    );
    assert!(
        !written.trim_start().starts_with('{'),
        "file must not become JSON"
    );

    let reloaded = runner::validate_demo(&ValidateDemoInput { manifest_path: mp });
    assert_eq!(reloaded.beats.len(), 2);
    assert!(matches!(reloaded.status, DemoStatus::Passed));

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn export_demo_html_writes_self_contained_file() {
    let dir = unique_temp_dir("html_export");
    let out_path = dir.join("walk.html").to_string_lossy().to_string();

    let out = runner::export_demo_html(&ExportDemoHtmlInput {
        manifest_path: "test_cases/demo/Counter.demo.json".to_string(),
        out_path: out_path.clone(),
        explorable: false,
    });
    assert!(matches!(out.status, DemoStatus::Passed), "{:?}", out.error);
    assert_eq!(out.written_path.as_deref(), Some(out_path.as_str()));

    let contents = std::fs::read_to_string(&out_path).unwrap();
    assert!(contents.contains("Counter overflow demo"));
    assert!(contents.contains("const DATA ="));
    assert!(!contents.contains("https://"), "must stay self-contained");

    let _ = std::fs::remove_dir_all(&dir);
}

#[cfg(feature = "embed-wasm")]
#[test]
fn export_demo_html_explorable_embeds_engine() {
    let dir = unique_temp_dir("html_explorable");
    let out_path = dir.join("explorer.html").to_string_lossy().to_string();

    let out = runner::export_demo_html(&ExportDemoHtmlInput {
        manifest_path: "test_cases/demo/Counter.demo.json".to_string(),
        out_path: out_path.clone(),
        explorable: true,
    });
    assert!(matches!(out.status, DemoStatus::Passed), "{:?}", out.error);

    let contents = std::fs::read_to_string(&out_path).unwrap();
    assert!(
        contents.contains("export function explore_init"),
        "engine bindings must be inlined"
    );
    assert!(
        !contents.contains("const WASM_B64 = \"\""),
        "embedded wasm must be non-empty"
    );
    assert!(!contents.contains("https://"), "must stay self-contained");

    let _ = std::fs::remove_dir_all(&dir);
}

#[cfg(not(feature = "embed-wasm"))]
#[test]
fn export_demo_html_explorable_requires_embed_wasm() {
    let dir = unique_temp_dir("html_explorable_noembed");
    let out_path = dir.join("explorer.html").to_string_lossy().to_string();

    let out = runner::export_demo_html(&ExportDemoHtmlInput {
        manifest_path: "test_cases/demo/Counter.demo.json".to_string(),
        out_path,
        explorable: true,
    });
    assert!(matches!(out.status, DemoStatus::Error));
    let msg = format!("{:?}", out.error);
    assert!(
        msg.contains("embed-wasm"),
        "error should name the feature: {msg}"
    );

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn validate_spec_classifies_properties_for_the_requested_liveness_engine() {
    let dir = std::env::temp_dir().join("tla_mcp_validate_engine");
    std::fs::create_dir_all(&dir).unwrap();
    let spec_path = dir.join("Either.tla");
    std::fs::write(
        &spec_path,
        "---- MODULE Either ----\n\
         EXTENDS Naturals\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == x < 2 /\\ x' = x + 1\n\
         Spec == Init /\\ [][Next]_x\n\
         Either == [](x < 5) \\/ [](x > 7)\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("Either.cfg"),
        "SPECIFICATION Spec\nPROPERTY Either\n",
    )
    .unwrap();
    let input = |engine| ValidateSpecInput {
        spec_path: spec_path.to_string_lossy().into_owned(),
        constants: BTreeMap::new(),
        config_path: None,
        liveness_engine: engine,
    };
    let tableau = runner::validate_spec(&input(Some(LivenessEngineInput::Tableau)));
    let default = runner::validate_spec(&input(None));
    let legacy = runner::validate_spec(&input(Some(LivenessEngineInput::Legacy)));
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        matches!(tableau.status, ValidationStatus::Ok),
        "the tableau engine checks a disjunction of [] formulas"
    );
    assert!(
        matches!(default.status, ValidationStatus::Ok),
        "the tableau engine is the default"
    );
    assert!(
        matches!(legacy.status, ValidationStatus::Error),
        "the legacy engine rejects it"
    );
}

#[test]
fn validate_spec_warns_about_a_definition_of_an_extended_module_that_did_not_parse() {
    let out = runner::validate_spec(&ValidateSpecInput {
        spec_path: "test_cases/should_error/validate_unparsed/U.tla".to_string(),
        constants: Default::default(),
        config_path: None,
        liveness_engine: None,
    });
    let warnings = out.warnings;
    assert!(
        warnings.iter().any(|w| w
            .message
            .contains("`Unused` is defined, but its definition did not parse")
            && w.message.contains("ulib.tla:6:15")),
        "got: {warnings:?}"
    );
}

fn instanced_module_warnings(spec: &str) -> Vec<String> {
    runner::validate_spec(&ValidateSpecInput {
        spec_path: format!("test_cases/should_error/validate_instanced_modules/{spec}"),
        constants: Default::default(),
        config_path: None,
        liveness_engine: None,
    })
    .warnings
    .into_iter()
    .map(|warning| warning.message)
    .collect()
}

#[test]
fn validate_spec_warns_about_a_module_reached_only_through_a_named_instance() {
    let warnings = instanced_module_warnings("Named.tla");
    assert_eq!(
        warnings
            .iter()
            .filter(|message| message.contains(
                "`Bad` is defined, but its definition did not parse: test_cases/should_error/validate_instanced_modules/inner.tla:3:12"
            ))
            .count(),
        1,
        "got: {warnings:?}"
    );
}

#[test]
fn validate_spec_warns_about_an_extended_definition_the_root_redefines() {
    let warnings = instanced_module_warnings("Redefined.tla");
    assert_eq!(
        warnings
            .iter()
            .filter(|message| message.contains(
                "`Unused` is defined, but its definition did not parse: test_cases/should_error/validate_instanced_modules/ulib.tla:4:15"
            ))
            .count(),
        1,
        "got: {warnings:?}"
    );
}

const CFG_ERROR_SPEC: &str = "test_cases/should_error/cfg_error_warnings/cfg_error_warnings.tla";

fn names_every_unparsed_definition(warnings: &[tla_checker::mcp::schema::ParseWarning]) -> bool {
    ["Init", "InvBad", "Live"].iter().all(|name| {
        warnings.iter().any(|w| {
            w.message.contains(&format!(
                "`{name}` is defined, but its definition did not parse"
            )) || w
                .message
                .contains(&format!("failed to parse operator '{name}'"))
        })
    })
}

#[test]
fn validate_spec_keeps_the_parse_warnings_when_the_cfg_fails() {
    let out = runner::validate_spec(&ValidateSpecInput {
        spec_path: CFG_ERROR_SPEC.to_string(),
        constants: BTreeMap::new(),
        config_path: None,
        liveness_engine: None,
    });
    assert!(matches!(out.status, ValidationStatus::Error));
    let error = out
        .error
        .as_ref()
        .map(|e| e.message.clone())
        .unwrap_or_default();
    assert!(error.contains("cfg apply error"), "{error}");
    assert!(
        names_every_unparsed_definition(&out.warnings),
        "got: {:?}",
        out.warnings
    );
}

#[test]
fn list_invariants_keeps_the_parse_warnings_when_the_cfg_fails() {
    let out = runner::list_invariants(&ListInvariantsInput {
        spec_path: CFG_ERROR_SPEC.to_string(),
        constants: BTreeMap::new(),
        config_path: None,
        liveness_engine: None,
    });
    assert!(matches!(out.status, ValidationStatus::Error));
    assert!(
        names_every_unparsed_definition(&out.warnings),
        "got: {:?}",
        out.warnings
    );
}

#[test]
fn check_spec_keeps_the_parse_warnings_when_the_cfg_fails() {
    let out = runner::check_spec(&CheckSpecInput {
        spec_path: CFG_ERROR_SPEC.to_string(),
        max_states: 100,
        max_depth: 50,
        max_seconds: 30,
        constants: BTreeMap::new(),
        symmetry: None,
        allow_deadlock: None,
        check_liveness: None,
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    });
    assert!(
        matches!(out.outcome, CheckOutcome::Error { .. }),
        "got: {:?}",
        out.outcome
    );
    assert!(
        names_every_unparsed_definition(&out.warnings),
        "got: {:?}",
        out.warnings
    );
}

#[test]
fn check_spec_keeps_the_parse_warnings_when_the_state_constraint_fails() {
    let path = std::env::temp_dir().join("tla_mcp_constraint_warn_spec.tla");
    std::fs::write(
        &path,
        "---- MODULE ConstraintWarn ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nBad == x +++ ))\n====\n",
    )
    .unwrap();
    let out = runner::check_spec(&CheckSpecInput {
        spec_path: path.to_string_lossy().into_owned(),
        max_states: 100,
        max_depth: 50,
        max_seconds: 30,
        constants: BTreeMap::new(),
        symmetry: None,
        allow_deadlock: Some(true),
        check_liveness: None,
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: Some("x +++ ))".to_string()),
        liveness_engine: None,
        config_path: None,
    });
    let _ = std::fs::remove_file(&path);
    assert!(
        matches!(out.outcome, CheckOutcome::Error { .. }),
        "got: {:?}",
        out.outcome
    );
    assert!(
        out.warnings
            .iter()
            .any(|w| w.message.contains("failed to parse operator 'Bad'")),
        "got: {:?}",
        out.warnings
    );
}

#[test]
fn validate_spec_gives_a_span_to_warnings_at_end_of_input_and_on_temporal_parts() {
    let path = std::env::temp_dir().join("tla_mcp_warning_spans.tla");
    std::fs::write(
        &path,
        "---- MODULE WarnSpans ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nSpec == Init /\\ [][Next]_x /\\ <<Next>>_x\nBad == 1 +\n====\n",
    )
    .unwrap();
    let out = runner::validate_spec(&ValidateSpecInput {
        spec_path: path.to_string_lossy().into_owned(),
        constants: BTreeMap::new(),
        config_path: None,
        liveness_engine: None,
    });
    let _ = std::fs::remove_file(&path);
    let line_of = |needle: &str| {
        out.warnings
            .iter()
            .find(|w| w.message.contains(needle))
            .and_then(|w| w.span.as_ref())
            .map(|span| span.start_line)
    };
    assert_eq!(line_of("end of input"), Some(7), "{:?}", out.warnings);
    assert_eq!(line_of("dropping"), Some(5), "{:?}", out.warnings);
}

#[test]
fn replay_scenario_evaluates_assumes_first() {
    let replay = |name: &str, scenario: &str| {
        runner::replay_scenario(&ReplayScenarioInput {
            spec_path: format!("test_cases/scenario_assume/{name}.tla"),
            scenario: scenario.to_string(),
            constants: BTreeMap::new(),
            config_path: None,
            liveness_engine: None,
        })
    };
    let refused = replay("scenario_assume_false", "step: x' = 1\n");
    assert!(
        matches!(refused.status, ScenarioStatus::Error),
        "a false ASSUME must stop the replay, got {:?}",
        refused.status
    );
    let replayed = replay("scenario_assume_tlcset", "step: x' = 9\n");
    assert!(
        matches!(replayed.status, ScenarioStatus::Ok),
        "the ASSUME's TLCSet must have run, got {:?}",
        replayed.status
    );
    assert_eq!(replayed.trace[1].state.vars.get("x").unwrap().display, "9");
}

#[test]
fn replay_scenario_does_not_read_tlcset_values_of_an_earlier_replay() {
    let replay = |spec_path: &str, scenario: &str| {
        runner::replay_scenario(&ReplayScenarioInput {
            spec_path: spec_path.to_string(),
            scenario: scenario.to_string(),
            constants: Default::default(),
            config_path: None,
            liveness_engine: None,
        })
    };
    let setter = replay("test_cases/should_pass/tlcset_index.tla", "step: x' = 0\n");
    assert!(
        matches!(setter.status, ScenarioStatus::Ok),
        "the setter's replay must succeed, got {:?}",
        setter.status
    );
    let reader = replay(
        "test_cases/should_error/tlcget_unset_in_next.tla",
        "step: x' = 1\n",
    );
    assert!(
        matches!(reader.status, ScenarioStatus::Error),
        "index 42 is unset in this spec, got {:?}",
        reader.status
    );
}

#[test]
fn validate_demo_keeps_tlcset_values_stored_by_an_assume() {
    let out = runner::validate_demo(&ValidateDemoInput {
        manifest_path: "test_cases/demo/AssumeTlcSet.demo.json".to_string(),
    });
    assert!(
        matches!(out.status, DemoStatus::Passed),
        "TLCGet(2) holds the 9 the ASSUME stored, got {:?} ({:?})",
        out.status,
        out.error
    );
}

/// An `ENABLED` in a `state_constraint` binds the primes of an operator argument
/// it passes, as in TLC, although the spec has no `ENABLED`: `Q(x')` is never
/// enabled, so the constraint holds in every state and all 4 are explored (#276).
#[test]
fn check_spec_state_constraint_enabled_substitutes_a_primed_argument() {
    let input = CheckSpecInput {
        spec_path: pass_spec("enabled_primed_argument/enabled_primed_argument_constraint"),
        max_states: 1000,
        max_depth: 100,
        max_seconds: 30,
        constants: BTreeMap::new(),
        symmetry: None,
        allow_deadlock: None,
        check_liveness: None,
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: Some(
            "ENABLED (x' = x + 1 /\\ LET Q(a) == ENABLED (a = x + 1 /\\ x' = 0) IN ~Q(x'))"
                .to_string(),
        ),
        liveness_engine: None,
        config_path: None,
    };
    match runner::check_spec(&input).outcome {
        CheckOutcome::Ok { stats, .. } => assert_eq!(stats.states_explored, 4),
        other => panic!("expected ok, got {other:?}"),
    }
}

fn check_postcondition(constants: BTreeMap<String, String>, max_states: u64) -> CheckOutcome {
    runner::check_spec(&CheckSpecInput {
        spec_path: "test_cases/postcondition/Post.tla".to_string(),
        max_states,
        max_depth: 50,
        max_seconds: 30,
        constants,
        symmetry: None,
        allow_deadlock: None,
        check_liveness: None,
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    })
    .outcome
}

#[test]
fn check_spec_reports_a_failed_postcondition() {
    match check_postcondition(BTreeMap::new(), 100) {
        CheckOutcome::PostconditionViolation {
            postcondition,
            error,
            stats,
            ..
        } => {
            assert_eq!(postcondition, "AllFound");
            assert!(error.is_none());
            assert_eq!(stats.states_explored, 4);
        }
        other => panic!("expected a postcondition violation, got {other:?}"),
    }
    let four = BTreeMap::from([("Limit".to_string(), "4".to_string())]);
    assert!(matches!(
        check_postcondition(four, 100),
        CheckOutcome::Ok { .. }
    ));
    assert!(matches!(
        check_postcondition(BTreeMap::new(), 2),
        CheckOutcome::LimitReached { .. }
    ));
}

/// A value for `Nat` in `constants` leaves the natural numbers of an instanced module that
/// imports them when the spec itself does not.
#[test]
fn check_spec_with_a_value_for_the_natural_numbers_leaves_those_of_an_instanced_module() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("mcp_nat_of_an_instance");
    std::fs::create_dir_all(&dir).unwrap();
    for (module, text) in [
        (
            "Numbers",
            "EXTENDS Naturals\nIsNatural(n) == n \\in Nat /\\ 7 \\in Nat",
        ),
        (
            "Root",
            "VARIABLE x\nI == INSTANCE Numbers\nInit == x = 0\nNext == UNCHANGED x\n\
             InvNatural == I!IsNatural(3)",
        ),
    ] {
        let text = format!("---- MODULE {module} ----\n{text}\n====\n");
        std::fs::write(dir.join(format!("{module}.tla")), text).unwrap();
    }
    let out = runner::check_spec(&CheckSpecInput {
        spec_path: dir.join("Root.tla").to_string_lossy().into_owned(),
        constants: [("Nat".to_string(), "{7}".to_string())]
            .into_iter()
            .collect(),
        max_states: 100,
        max_depth: 50,
        max_seconds: 30,
        symmetry: None,
        allow_deadlock: Some(true),
        check_liveness: None,
        symbolic_integers: None,
        count_satisfying: vec![],
        continue_on_violation: false,
        state_constraint: None,
        liveness_engine: None,
        config_path: None,
    });
    assert!(
        matches!(out.outcome, CheckOutcome::Ok { .. }),
        "{}",
        serde_json::to_string(&out).unwrap()
    );
}
