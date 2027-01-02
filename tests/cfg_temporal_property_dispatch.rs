use tla_checker::ast::{Env, Expr, SafetyProperty};
use tla_checker::checker::{CheckResult, CheckerConfig, LivenessEngine, PrepareSpecError};
use tla_checker::config::{
    apply_config, legacy_temporal_warning, parse_cfg, read_module_specifications,
};
use tla_checker::parser::parse;

/// The configuration of the checks written for the legacy liveness engine, which
/// classifies a `PROPERTY` by rewriting it and rejects what it cannot check.
fn legacy_config() -> CheckerConfig {
    CheckerConfig {
        liveness_engine: LivenessEngine::Legacy,
        ..CheckerConfig::default()
    }
}

fn apply(spec_src: &str, cfg_src: &str) -> (tla_checker::ast::Spec, Vec<String>) {
    let mut spec = parse(spec_src).expect("spec parses");
    let cfg = parse_cfg(cfg_src).expect("cfg parses");
    let mut domains = Env::new();
    let mut checker_config = legacy_config();
    let warnings = apply_config(
        &cfg,
        &mut spec,
        &mut domains,
        &mut checker_config,
        &[],
        &[],
        false,
    )
    .expect("apply_config ok");
    (spec, warnings)
}

#[test]
fn cfg_property_named_ending_in_spec_is_not_double_extracted() {
    let spec_src = "---- MODULE M ----\n\
        EXTENDS Naturals\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Next == x' = x\n\
        EventuallySpec == <>(x = 1)\n\
        ====\n";
    let cfg_src = "INIT Init\nNEXT Next\nPROPERTY EventuallySpec\n";
    let (spec, _) = apply(spec_src, cfg_src);
    assert_eq!(
        spec.liveness_properties.len(),
        1,
        "a *Spec-named property is pre-extracted by the parser; the cfg path must not extract it again"
    );
}

#[test]
fn cfg_property_with_normal_name_is_extracted_once() {
    let spec_src = "---- MODULE M ----\n\
        EXTENDS Naturals\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Next == x' = x\n\
        Eventually1 == <>(x = 1)\n\
        ====\n";
    let cfg_src = "INIT Init\nNEXT Next\nPROPERTY Eventually1\n";
    let (spec, _) = apply(spec_src, cfg_src);
    assert_eq!(spec.liveness_properties.len(), 1);
}

#[test]
fn cfg_existential_eventually_property_is_captured() {
    let spec_src = "---- MODULE M ----\n\
        EXTENDS Naturals\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Next == x' = x\n\
        S == 0..2\n\
        ExistsEventually == \\E i \\in S : <>(x = i)\n\
        ====\n";
    let cfg_src = "INIT Init\nNEXT Next\nPROPERTY ExistsEventually\n";
    let (spec, _) = apply(spec_src, cfg_src);
    assert_eq!(spec.liveness_properties.len(), 1);
    assert!(
        matches!(
            &spec.liveness_properties[0].formula,
            Expr::Eventually(inner) if matches!(inner.as_ref(), Expr::Exists(_, _, _))
        ),
        "\\E i : <>Q(i) reduces to <>(\\E i : Q(i)); a \\E state predicate must land in liveness under <>"
    );
}

#[test]
fn cfg_unsupported_existential_temporal_property_is_a_config_error() {
    let spec_src = "---- MODULE M ----\n\
        EXTENDS Naturals\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Next == x' = x\n\
        S == 0..2\n\
        ExistsLeads == \\E i \\in S : (x = 0) ~> (x = i)\n\
        ====\n";
    let cfg_src = "INIT Init\nNEXT Next\nPROPERTY ExistsLeads\n";
    let mut spec = parse(spec_src).expect("spec parses");
    let cfg = parse_cfg(cfg_src).expect("cfg parses");
    let result = apply_config(
        &cfg,
        &mut spec,
        &mut Env::new(),
        &mut legacy_config(),
        &[],
        &[],
        false,
    );
    let err = result.expect_err(
        "a property that cannot be checked must be rejected, not dropped and reported as satisfied",
    );
    assert!(
        err.contains("ExistsLeads") && err.contains("\\E"),
        "the error must name the property and the unsupported shape, got {err}"
    );
}

#[test]
fn cfg_stable_eventually_property_is_captured_not_dropped() {
    let spec_src = "---- MODULE M ----\n\
        EXTENDS Naturals\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Next == x' = x\n\
        StableEventually == <>[](x = 1)\n\
        ====\n";
    let cfg_src = "INIT Init\nNEXT Next\nPROPERTY StableEventually\n";
    let (spec, warnings) = apply(spec_src, cfg_src);
    assert_eq!(
        spec.liveness_properties.len(),
        1,
        "<>[]P must be captured for checking, not silently dropped"
    );
    assert!(
        matches!(
            &spec.liveness_properties[0].formula,
            Expr::Eventually(inner) if matches!(inner.as_ref(), Expr::Always(_))
        ),
        "<>[]P must retain its Eventually(Always(..)) shape so the checker dispatches stable-eventually"
    );
    assert!(
        !warnings.iter().any(|w| w.contains("dropping")),
        "<>[]P must no longer warn about dropping its inner expression, got {warnings:?}"
    );
}

#[test]
fn cfg_universal_temporal_property_is_captured() {
    let spec_src = "---- MODULE M ----\n\
        EXTENDS Naturals\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Next == x' = x\n\
        S == 0..2\n\
        ForallEventually == \\A i \\in S : <>(x = i)\n\
        ====\n";
    let cfg_src = "INIT Init\nNEXT Next\nPROPERTY ForallEventually\n";
    let (spec, _) = apply(spec_src, cfg_src);
    assert_eq!(spec.liveness_properties.len(), 1);
    assert!(
        matches!(&spec.liveness_properties[0].formula, Expr::Forall(_, _, _)),
        "\\A i : <>Q(i) is kept whole and instantiated per element by the checker"
    );
    assert_eq!(
        spec.liveness_properties[0].name.as_ref(),
        "ForallEventually"
    );
}

fn run_existential_e2e(fair: bool) -> CheckResult {
    let dir = std::env::temp_dir().join("tla_cfg_exists_e2e");
    std::fs::create_dir_all(&dir).unwrap();
    let spec_path = dir.join("ExistsE2E.tla");
    let cfg_path = dir.join("ExistsE2E.cfg");
    let spec_line = if fair {
        "Spec == Init /\\ [][Next]_vars /\\ WF_vars(Step)"
    } else {
        "Spec == Init /\\ [][Next]_vars"
    };
    let module = format!(
        "---- MODULE ExistsE2E ----\n\
         EXTENDS Naturals\n\
         VARIABLE x\n\
         vars == <<x>>\n\
         Init == x = 0\n\
         Step == x = 0 /\\ x' = 1\n\
         Next == Step \\/ UNCHANGED x\n\
         {spec_line}\n\
         TypeOK == x \\in 0..2\n\
         ExistsEventually == \\E i \\in {{1, 2}} : <>(x = i)\n\
         ====\n"
    );
    std::fs::write(&spec_path, module).unwrap();
    std::fs::write(
        &cfg_path,
        "SPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTY ExistsEventually\n",
    )
    .unwrap();

    let prepared = tla_checker::load::prepare_from_path(&spec_path, None, &[]).unwrap();
    let mut cc = prepared.checker_config;
    cc.check_liveness = true;
    let result = tla_checker::checker::check(&prepared.spec, &prepared.domains, &cc);
    let _ = std::fs::remove_file(&spec_path);
    let _ = std::fs::remove_file(&cfg_path);
    let _ = std::fs::remove_dir(&dir);
    result
}

#[test]
fn cfg_existential_eventually_is_checked_end_to_end() {
    match run_existential_e2e(true) {
        CheckResult::Ok(_) => {}
        other => panic!("WF forces x->1 so \\E i in {{1,2}} : <>(x=i) holds; got {other:?}"),
    }
    match run_existential_e2e(false) {
        CheckResult::LivenessViolation(_, _) => {}
        other => panic!(
            "without fairness x stalls at 0 so \\E i in {{1,2}} : <>(x=i) is violated; got {other:?}"
        ),
    }
}

#[test]
fn init_next_cfg_warns_when_it_discards_parsed_fairness() {
    let spec_src = "---- MODULE M ----\n\
        EXTENDS Naturals\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Step == x < 1 /\\ x' = x + 1\n\
        Nxt == Step \\/ UNCHANGED x\n\
        FairSpec == Init /\\ [][Nxt]_x /\\ WF_x(Step)\n\
        Reach == <>(x = 1)\n\
        ====\n";
    let (spec, warnings) = apply(spec_src, "INIT Init\nNEXT Nxt\nPROPERTY Reach\n");
    assert!(
        spec.fairness.is_empty(),
        "INIT/NEXT defines a behavior with no fairness, as in TLC"
    );
    assert!(
        warnings
            .iter()
            .any(|w| w.contains("not applied") && w.contains("SPECIFICATION")),
        "discarding the module's fairness must be announced, got {warnings:?}"
    );
}

const CLASSIFY_MODULE: &str = "---- MODULE M ----\n\
    EXTENDS Naturals\n\
    VARIABLE x\n\
    Init == x = 0\n\
    Step == x < 2 /\\ x' = x + 1\n\
    Next == Step \\/ UNCHANGED x\n\
    Spec == Init /\\ [][Next]_x /\\ WF_x(Step)\n\
    Mixed == x = 0 /\\ [](x < 5) /\\ [][x' >= x]_x /\\ <>(x = 2)\n\
    QInv == \\A i \\in {7, 8} : [](x # i)\n\
    ====\n";

#[test]
fn cfg_property_conjuncts_are_classified_like_tlc() {
    let (spec, _) = apply(CLASSIFY_MODULE, "SPECIFICATION Spec\nPROPERTY Mixed\n");
    let init: Vec<_> = spec
        .safety_properties
        .iter()
        .filter(|p| matches!(p, SafetyProperty::Init { .. }))
        .collect();
    let action: Vec<_> = spec
        .safety_properties
        .iter()
        .filter(
            |p| matches!(p, SafetyProperty::Action { formula: Expr::BoxAction(_, subscript), .. } if matches!(subscript.as_ref(), Expr::Var(v) if v.as_ref() == "x")),
        )
        .collect();
    assert_eq!(
        init.len(),
        1,
        "a state-level conjunct is checked on the initial states"
    );
    assert_eq!(action.len(), 1, "[][A]_x is an action property");
    assert!(
        spec.safety_properties
            .iter()
            .all(|p| p.name().as_ref() == "Mixed")
    );
    assert_eq!(
        spec.invariant_names.last().cloned().flatten().as_deref(),
        Some("Mixed"),
        "[](x < 5) is an implied invariant named after the property"
    );
    assert_eq!(spec.liveness_properties.len(), 1);
    assert_eq!(spec.liveness_properties[0].name.as_ref(), "Mixed");
    assert!(matches!(
        spec.liveness_properties[0].formula,
        Expr::Eventually(_)
    ));
}

#[test]
fn cfg_quantified_box_property_is_an_invariant() {
    let (spec, _) = apply(CLASSIFY_MODULE, "SPECIFICATION Spec\nPROPERTY QInv\n");
    assert!(spec.liveness_properties.is_empty());
    assert!(matches!(
        spec.invariants.last(),
        Some(Expr::Forall(_, _, _))
    ));
    assert_eq!(
        spec.invariant_names.last().cloned().flatten().as_deref(),
        Some("QInv")
    );
}

#[test]
fn specification_temporal_conjuncts_are_assumptions_not_properties() {
    let spec_src = "---- MODULE M ----\n\
        EXTENDS Naturals\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Step == x < 2 /\\ x' = x + 1\n\
        Next == Step \\/ UNCHANGED x\n\
        SpecA == Init /\\ [][Next]_x /\\ WF_x(Step) /\\ <>(x = 2)\n\
        Reach == <>(x = 1)\n\
        ====\n";
    let (spec, warnings) = apply(spec_src, "SPECIFICATION SpecA\nPROPERTY Reach\n");
    assert_eq!(
        spec.fairness.len(),
        1,
        "WF_x(Step) stays a fairness assumption"
    );
    assert_eq!(
        spec.liveness_properties
            .iter()
            .map(|p| p.name.as_ref())
            .collect::<Vec<_>>(),
        vec!["Reach"],
        "<>(x = 2) in SpecA is an assumption, never a property to check"
    );
    assert!(
        warnings
            .iter()
            .any(|w| w.contains("SpecA") && w.contains("assumptions")),
        "an unenforced assumption must be announced, got {warnings:?}"
    );
}

#[test]
fn legacy_spec_temporal_formula_is_checked_with_a_deprecation_warning() {
    let spec_src = "---- MODULE M ----\n\
        EXTENDS Naturals\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Step == x < 2 /\\ x' = x + 1\n\
        Next == Step \\/ UNCHANGED x\n\
        Spec == Init /\\ [][Next]_x /\\ WF_x(Step) /\\ <>(x = 2)\n\
        ====\n";
    let spec = parse(spec_src).expect("spec parses");
    assert_eq!(spec.liveness_properties.len(), 1);
    assert!(spec.liveness_properties[0].from_specification);
    assert_eq!(spec.liveness_properties[0].name.as_ref(), "Spec");
    let warning = legacy_temporal_warning(&spec, true).expect("legacy mode is announced");
    assert!(warning.contains("Spec") && warning.contains("deprecated"));
    assert!(
        legacy_temporal_warning(&spec, false).is_none(),
        "without liveness checking the extracted formulas are unused"
    );
}

#[test]
fn legacy_spec_named_safety_property_is_still_checked() {
    let spec_src = "---- MODULE M ----\n\
        EXTENDS Naturals\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Next == x < 3 /\\ x' = x + 1\n\
        BoundSpec == [](x < 2)\n\
        ====\n";
    let (spec, _) = apply(spec_src, "PROPERTY BoundSpec\n");
    assert_eq!(
        spec.invariant_names.last().cloned().flatten().as_deref(),
        Some("BoundSpec"),
        "the parser extracts nothing from a *Spec safety property, so the cfg must classify it"
    );
}

#[test]
fn legacy_spec_named_liveness_property_is_extracted_once() {
    let spec_src = "---- MODULE M ----\n\
        EXTENDS Naturals\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Next == x < 3 /\\ x' = x + 1\n\
        ReachSpec == [](x < 5) /\\ <>(x = 3)\n\
        ====\n";
    let (spec, _) = apply(spec_src, "PROPERTY ReachSpec\n");
    assert_eq!(spec.liveness_properties.len(), 1);
    assert!(!spec.liveness_properties[0].from_specification);
    assert_eq!(
        spec.invariant_names.last().cloned().flatten().as_deref(),
        Some("ReachSpec")
    );
}

fn check_with_cfg(
    name: &str,
    module: &str,
    cfg: &str,
    configure: fn(&mut CheckerConfig),
) -> CheckResult {
    let dir = std::env::temp_dir().join(format!("tla_cfg_dispatch_{name}"));
    std::fs::create_dir_all(&dir).unwrap();
    let spec_path = dir.join(format!("{name}.tla"));
    std::fs::write(&spec_path, module).unwrap();
    std::fs::write(dir.join(format!("{name}.cfg")), cfg).unwrap();
    let prepared = tla_checker::load::prepare_from_path(&spec_path, None, &[]).unwrap();
    let mut cc = prepared.checker_config;
    configure(&mut cc);
    let result = tla_checker::checker::check(&prepared.spec, &prepared.domains, &cc);
    let _ = std::fs::remove_dir_all(&dir);
    result
}

const CONSTRAINED_MODULE: &str = "---- MODULE CONSTRAINED ----\n\
    EXTENDS Naturals\n\
    VARIABLE x\n\
    Init == x = 0\n\
    Next == x < 3 /\\ x' = x + 1\n\
    Spec == Init /\\ [][Next]_x\n\
    Small == x < 2\n\
    Below2 == x < 2\n\
    Prop == [](x < 2)\n\
    ====\n";

#[test]
fn invariant_is_checked_on_a_state_outside_the_constraint() {
    let module = CONSTRAINED_MODULE.replace("CONSTRAINED", "ConInv");
    let result = check_with_cfg(
        "ConInv",
        &module,
        "SPECIFICATION Spec\nCONSTRAINT Small\nINVARIANT Below2\nCHECK_DEADLOCK FALSE\n",
        |_| {},
    );
    match result {
        CheckResult::InvariantViolation(cex, _) => {
            assert_eq!(
                cex.trace.len(),
                3,
                "0 -> 1 -> 2, where x = 2 is outside the constraint"
            )
        }
        other => panic!(
            "TLC checks invariants on states outside the CONSTRAINT and reports x = 2; got {other:?}"
        ),
    }
}

#[test]
fn continue_does_not_list_a_violated_property_as_checked() {
    let module = CONSTRAINED_MODULE.replace("CONSTRAINED", "ConCont");
    let result = check_with_cfg(
        "ConCont",
        &module,
        "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
        |cc| cc.continue_on_violation = true,
    );
    match result {
        CheckResult::Ok(stats) => {
            assert!(stats.violation_count > 0);
            assert!(
                stats.properties_checked.is_empty(),
                "a property with recorded violations is not reported as checked, got {:?}",
                stats.properties_checked
            );
        }
        other => panic!("--continue collects the [](x < 2) violations; got {other:?}"),
    }
}

#[test]
fn legacy_spec_named_property_rejects_what_it_cannot_check() {
    let spec_src = "---- MODULE M ----\n\
        EXTENDS Naturals\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Next == x < 3 /\\ x' = x + 1\n\
        LSpec == <>(x = 3) /\\ (x = 0 => <>(x = 9))\n\
        ====\n";
    let mut spec = parse(spec_src).expect("spec parses");
    let result = apply_config(
        &parse_cfg("PROPERTY LSpec\n").unwrap(),
        &mut spec,
        &mut Env::new(),
        &mut legacy_config(),
        &[],
        &[],
        false,
    );
    let err =
        result.expect_err("an unsupported conjunct must not be dropped and reported as checked");
    assert!(err.contains("LSpec"), "got {err}");
}

#[test]
fn a_spec_listed_as_a_property_is_not_assumed() {
    let spec_src = "---- MODULE M ----\n\
        EXTENDS Naturals\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Step == x < 2 /\\ x' = x + 1\n\
        Next == Step \\/ UNCHANGED x\n\
        Spec == Init /\\ [][Next]_x /\\ WF_x(Step) /\\ <>(x = 2)\n\
        ====\n";
    let (spec, _) = apply_with_engine(spec_src, "PROPERTY Spec\n", LivenessEngine::Tableau);
    assert!(spec.fairness.is_empty());
    assert!(spec.temporal_assumptions.is_empty());
    assert_eq!(spec.liveness_properties.len(), 2);
    assert!(
        spec.liveness_properties
            .iter()
            .all(|property| !property.from_specification)
    );
}

const REPEATED_MODULE: &str = "---- MODULE Repeated ----\n\
    EXTENDS Naturals\n\
    VARIABLE x\n\
    Init == x = 0\n\
    Next == x < 8 /\\ x' = x + 1\n\
    Spec == Init /\\ [][Next]_x\n\
    P == [][x' # 3 /\\ x' # 7]_x /\\ [](x # 6) /\\ [](x # 9)\n\
    InvSmall == x < 20\n\
    ====\n";

#[test]
fn continue_records_every_action_property_violation() {
    let result = check_with_cfg(
        "Repeated",
        REPEATED_MODULE,
        "SPECIFICATION Spec\nPROPERTY P\nCHECK_DEADLOCK FALSE\n",
        |cc| cc.continue_on_violation = true,
    );
    match result {
        CheckResult::Ok(stats) => {
            assert_eq!(
                stats.violations_by_property,
                vec![(std::sync::Arc::from("P"), 2)],
                "TLC -continue reports both steps into x = 3 and x = 7"
            );
            assert_eq!(stats.violation_count, 3, "plus the [](x # 6) invariant");
            assert_eq!(stats.property_violation_traces.len(), 2);
        }
        other => panic!("--continue collects violations instead of stopping; got {other:?}"),
    }
}

#[test]
fn box_conjuncts_of_a_property_become_one_invariant() {
    let (spec, _) = apply(
        REPEATED_MODULE,
        "SPECIFICATION Spec\nINVARIANT InvSmall\nPROPERTY P\n",
    );
    let names: Vec<_> = spec
        .invariant_names
        .iter()
        .flatten()
        .map(|n| n.as_ref())
        .collect();
    assert_eq!(names, vec!["InvSmall", "P"]);
}

#[test]
fn name_detected_invariants_under_a_cfg_without_invariant_are_noted() {
    let (spec, warnings) = apply(REPEATED_MODULE, "SPECIFICATION Spec\n");
    assert_eq!(spec.invariants.len(), 1, "InvSmall is still checked");
    assert!(
        warnings
            .iter()
            .any(|w| w.contains("InvSmall") && w.contains("TLC would check none")),
        "got {warnings:?}"
    );
    let (_, listed) = apply(REPEATED_MODULE, "SPECIFICATION Spec\nINVARIANT InvSmall\n");
    assert!(!listed.iter().any(|w| w.contains("naming convention")));
}

#[test]
fn continue_json_reports_property_violations_when_no_invariant_failed() {
    let module = REPEATED_MODULE.replace("/\\ [](x # 6) /\\ [](x # 9)", "");
    let result = check_with_cfg(
        "RepeatedActions",
        &module.replace("MODULE Repeated", "MODULE RepeatedActions"),
        "SPECIFICATION Spec\nPROPERTY P\nINVARIANT InvSmall\nCHECK_DEADLOCK FALSE\n",
        |cc| cc.continue_on_violation = true,
    );
    let spec = tla_checker::parser::parse(&module).expect("spec parses");
    let json: serde_json::Value =
        serde_json::from_str(&tla_checker::checker::check_result_to_json(&result, &spec))
            .expect("valid JSON");
    assert_eq!(json["status"], "property_violation");
    assert_eq!(json["stats"]["violations_by_property"][0]["count"], 2);
}

#[test]
fn legacy_engine_checks_only_the_disjunctions_it_can_express() {
    let spec_src = "---- MODULE M ----\n\
        EXTENDS Naturals\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Next == x' = 1 - x\n\
        Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\n\
        StateOrLive == x = 1 \\/ <>(x = 1)\n\
        LiveOrLive == <>(x = 1) \\/ <>(x = 7)\n\
        MixedOr == []<>(x = 7) \\/ <>[](x >= 0)\n\
        ====\n";
    let mut spec = parse(spec_src).expect("spec parses");
    let err = apply_config(
        &parse_cfg("SPECIFICATION Spec\nPROPERTY StateOrLive\n").unwrap(),
        &mut spec,
        &mut Env::new(),
        &mut legacy_config(),
        &[],
        &[],
        false,
    )
    .expect_err("splitting x = 1 \\/ <>(x = 1) would report a violation TLC does not");
    assert!(
        err.contains("StateOrLive") && err.contains("disjunction"),
        "got {err}"
    );
    let (spec, _) = apply(spec_src, "SPECIFICATION Spec\nPROPERTY LiveOrLive\n");
    assert_eq!(
        spec.liveness_properties.len(),
        1,
        "<>P \\/ <>Q is checked whole, as <>(P \\/ Q)"
    );
    assert!(matches!(
        spec.liveness_properties[0].formula,
        Expr::Eventually(ref inner) if matches!(**inner, Expr::Or(_, _))
    ));
    let mut spec = parse(spec_src).expect("spec parses");
    let err = apply_config(
        &parse_cfg("SPECIFICATION Spec\nPROPERTY MixedOr\n").unwrap(),
        &mut spec,
        &mut Env::new(),
        &mut legacy_config(),
        &[],
        &[],
        false,
    )
    .expect_err("checking each disjunct of []<>P \\/ <>[]Q reports a violation TLC does not");
    assert!(
        err.contains("MixedOr") && err.contains("disjunction") && err.contains("tableau"),
        "got {err}"
    );
}

fn apply_with_engine(
    spec_src: &str,
    cfg_src: &str,
    engine: LivenessEngine,
) -> (tla_checker::ast::Spec, Vec<String>) {
    let mut spec = parse(spec_src).expect("spec parses");
    let mut checker_config = CheckerConfig {
        liveness_engine: engine,
        ..CheckerConfig::default()
    };
    let warnings = apply_config(
        &parse_cfg(cfg_src).expect("cfg parses"),
        &mut spec,
        &mut Env::new(),
        &mut checker_config,
        &[],
        &[],
        false,
    )
    .expect("apply_config ok");
    (spec, warnings)
}

const SYNTACTIC_MODULE: &str = "---- MODULE M ----\n\
    EXTENDS Naturals\n\
    VARIABLE x\n\
    Init == x = 0\n\
    Step == x < 2 /\\ x' = x + 1\n\
    Next == Step \\/ UNCHANGED x\n\
    SpecA == Init /\\ [][Next]_x /\\ WF_x(Step) /\\ <>(x = 2)\n\
    NotEv == ~<>(x = 5)\n\
    StateOrLive == x = 1 \\/ <>(x = 1)\n\
    Mixed == x = 0 /\\ [](x < 5) /\\ [][x' >= x]_x /\\ <>(x = 2)\n\
    ====\n";

#[test]
fn tableau_engine_classifies_properties_on_their_syntax() {
    use LivenessEngine::Tableau;
    let (spec, _) = apply_with_engine(
        SYNTACTIC_MODULE,
        "SPECIFICATION SpecA\nPROPERTY NotEv\n",
        Tableau,
    );
    assert!(
        spec.invariant_names
            .iter()
            .flatten()
            .all(|n| n.as_ref() != "NotEv")
    );
    assert_eq!(
        spec.liveness_properties.len(),
        1,
        "~<>P stays temporal, as in TLC"
    );
    assert!(matches!(spec.liveness_properties[0].formula, Expr::Not(_)));

    let (spec, _) = apply_with_engine(
        SYNTACTIC_MODULE,
        "SPECIFICATION SpecA\nPROPERTY StateOrLive\n",
        Tableau,
    );
    assert!(
        matches!(spec.liveness_properties[0].formula, Expr::Or(_, _)),
        "a disjunction with a temporal disjunct goes to the tableau whole"
    );

    let (spec, _) = apply_with_engine(
        SYNTACTIC_MODULE,
        "SPECIFICATION SpecA\nPROPERTY Mixed\n",
        Tableau,
    );
    assert_eq!(
        spec.safety_properties.len(),
        2,
        "the state predicate and [][A]_x"
    );
    assert_eq!(
        spec.invariant_names.last().cloned().flatten().as_deref(),
        Some("Mixed")
    );
    assert!(matches!(
        spec.liveness_properties[0].formula,
        Expr::Eventually(_)
    ));
}

#[test]
fn tableau_engine_keeps_specification_assumptions_without_a_warning() {
    use LivenessEngine::{Legacy, Tableau};
    let cfg = "SPECIFICATION SpecA\nPROPERTY NotEv\n";
    let (spec, warnings) = apply_with_engine(SYNTACTIC_MODULE, cfg, Tableau);
    assert_eq!(
        spec.temporal_assumptions.len(),
        1,
        "<>(x = 2) is an assumption"
    );
    assert_eq!(spec.fairness.len(), 1);
    assert!(
        !warnings.iter().any(|w| w.contains("assumptions")),
        "the tableau engine enforces the assumption: {warnings:?}"
    );
    let (_, legacy_warnings) = apply_with_engine(SYNTACTIC_MODULE, cfg, Legacy);
    assert!(legacy_warnings.iter().any(|w| w.contains("assumptions")));
}

fn check_with_engine(name: &str, module: &str, cfg: Option<&str>) -> CheckResult {
    check_with(LivenessEngine::Tableau, name, module, cfg)
}

fn check_with(engine: LivenessEngine, name: &str, module: &str, cfg: Option<&str>) -> CheckResult {
    check_modules(engine, &[(name, module)], cfg)
}

/// The check of the first of `modules`, each a name and its text.
fn check_modules(
    engine: LivenessEngine,
    modules: &[(&str, &str)],
    cfg: Option<&str>,
) -> CheckResult {
    let root = modules[0].0;
    let dir = std::env::temp_dir().join(format!("tla_cfg_engine_{root}_{engine:?}"));
    std::fs::create_dir_all(&dir).unwrap();
    for (name, text) in modules {
        std::fs::write(dir.join(format!("{name}.tla")), text).unwrap();
    }
    if let Some(cfg) = cfg {
        std::fs::write(dir.join(format!("{root}.cfg")), cfg).unwrap();
    }
    let prepared = tla_checker::load::prepare_from_path_with_engine(
        &dir.join(format!("{root}.tla")),
        None,
        &[],
        engine,
    )
    .unwrap();
    let mut spec = prepared.spec;
    let mut cc = prepared.checker_config;
    cc.check_liveness = true;
    cc.allow_deadlock = true;
    let unread = read_module_specifications(&mut spec, &cc);
    assert!(unread.is_empty(), "{unread:?}");
    let result = tla_checker::checker::check(&spec, &prepared.domains, &cc);
    let _ = std::fs::remove_dir_all(&dir);
    result
}

#[test]
fn tableau_engine_accepts_builtin_operators_in_atoms() {
    let module = "---- MODULE Masks ----\n\
        EXTENDS Naturals, Bits\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Step == x < 3 /\\ x' = x + 1\n\
        Next == Step \\/ UNCHANGED x\n\
        Spec == Init /\\ [][Next]_x /\\ WF_x(Step)\n\
        Ev == <>(BitAnd(x, 2) = 2)\n\
        ====\n";
    match check_with_engine(
        "Masks",
        module,
        Some("SPECIFICATION Spec\nPROPERTY Ev\nCHECK_DEADLOCK FALSE\n"),
    ) {
        CheckResult::Ok(_) => {}
        other => panic!("BitAnd is an ordinary state function; got {other:?}"),
    }
}

#[test]
fn tableau_engine_drops_fairness_from_legacy_spec_formulas() {
    let module = "---- MODULE Procs ----\n\
        EXTENDS Naturals\n\
        VARIABLE x\n\
        P == {1, 2}\n\
        vars == <<x>>\n\
        Init == x = [p \\in P |-> 0]\n\
        A(p) == x[p] < 2 /\\ x' = [x EXCEPT ![p] = x[p] + 1]\n\
        Next == \\E p \\in P : A(p)\n\
        Spec == Init /\\ [][Next]_vars /\\ \\A p \\in P : (WF_vars(A(p)) /\\ <>(x[p] = 2))\n\
        ====\n";
    match check_with_engine("Procs", module, None) {
        CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 9),
        other => panic!("each process is driven to 2 by its own WF; got {other:?}"),
    }
}

#[test]
fn cfg_angle_action_in_next_is_not_dropped() {
    let spec_src = "---- MODULE M ----\n\
        EXTENDS Naturals\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Next == <<x < 2 /\\ x' = x + 1>>_x\n\
        Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\n\
        Live == <>(x = 2)\n\
        ====\n";
    let cfg_src = "SPECIFICATION Spec\nPROPERTY Live\n";
    let (_, warnings) = apply(spec_src, cfg_src);
    assert!(
        !warnings.iter().any(|w| w.contains("dropping")),
        "<<A>>_v inside [Next]_v is an action, not a dropped temporal operator, got {warnings:?}"
    );
}

fn without_a_cfg(engine: LivenessEngine, name: &str, conjuncts: &str) -> CheckResult {
    let module = format!(
        "---- MODULE {name} ----\n\
        EXTENDS Naturals\n\
        VARIABLE p\n\
        Init == p = 0\n\
        Next == p < 4 /\\ p' = p + 1\n\
        Dead == p = 9 /\\ p' = 10\n\
        Fair(u) == WF_u(Next)\n\
        Spec == Init /\\ [][Next]_p /\\ {conjuncts}\n\
        ====\n"
    );
    check_with(engine, name, &module, None)
}

/// Without a cfg, a conjunct is checked as a whole: the only fair behavior counts to
/// 4 and stays there, which decides each of them.
#[test]
fn a_temporal_conjunct_without_a_cfg_is_checked_whole() {
    let holds = [
        r"([]<>(p = 7) \/ <>[](p >= 4))",
        r"(<>(p = 7) \/ <>(p = 4))",
        "[]<>[](p = 4)",
    ];
    let fails = [
        r"([]<>(p = 7) \/ <>[](p = 3))",
        "[]<><<Next>>_p",
        "([]<>(p = 4) => []<>(p = 7))",
        "~<>(p = 4)",
        "(IF p = 0 THEN <>(p = 7) ELSE <>(p = 4))",
        r"(\E i \in {7, 8} : <>[](p = i))",
        r"[](p < 9 /\ <>(p = 1))",
    ];
    for (index, conjunct) in holds.iter().chain(&fails).enumerate() {
        let conjuncts = format!(r"WF_p(Next) /\ {conjunct}");
        let name = format!("Whole{index}");
        let result = without_a_cfg(LivenessEngine::Tableau, &name, &conjuncts);
        let as_expected = match &result {
            CheckResult::Ok(_) => holds.contains(conjunct),
            CheckResult::LivenessViolation(..) => fails.contains(conjunct),
            _ => false,
        };
        assert!(as_expected, "{conjunct}: {result:?}");
    }
}

#[test]
fn the_legacy_engine_checks_or_refuses_a_disjunction_without_a_cfg() {
    let legacy =
        |name: &str, conjuncts: &str| without_a_cfg(LivenessEngine::Legacy, name, conjuncts);
    match legacy("LegacyMerged", r"WF_p(Next) /\ (<>(p = 7) \/ <>(p = 4))") {
        CheckResult::Ok(_) => {}
        other => panic!("p reaches 4; got {other:?}"),
    }
    match legacy(
        "LegacyRefused",
        r"WF_p(Next) /\ ([]<>(p = 7) \/ <>[](p >= 4))",
    ) {
        CheckResult::Ok(_) | CheckResult::LivenessViolation(..) => {
            panic!("the legacy engine has no form for this disjunction")
        }
        other => assert!(
            format!("{other:?}").contains("legacy liveness engine"),
            "{other:?}"
        ),
    }
}

/// Without a cfg, fairness is read through operators and `LET`, and a disjunction of
/// fairness conditions is an assumption one disjunct satisfies.
#[test]
fn fairness_without_a_cfg_is_read_as_with_one() {
    let check =
        |name: &str, conjuncts: &str| without_a_cfg(LivenessEngine::Tableau, name, conjuncts);
    for (name, fairness) in [
        ("FairOperator", "Fair(p)"),
        ("FairLet", "(LET F == WF_p(Next) IN F)"),
        ("FairEither", r"(WF_p(Next) \/ SF_p(Next))"),
    ] {
        match check(name, &format!(r"{fairness} /\ <>(p = 4)")) {
            CheckResult::Ok(_) => {}
            other => panic!("{fairness} makes p reach 4; got {other:?}"),
        }
    }
    match check("FairOrDead", r"(WF_p(Next) \/ WF_p(Dead)) /\ <>(p = 4)") {
        CheckResult::LivenessViolation(..) => {}
        other => panic!("Dead is never enabled, so its fairness allows stuttering; got {other:?}"),
    }
}

/// Two processes that each move once: `x` counts the moves of 1 and `y` those of 2.
/// `Both(k)` calls itself twice.
fn recursive_module(name: &str, specification: &str) -> String {
    format!(
        "---- MODULE {name} ----\n\
        EXTENDS Naturals\n\
        VARIABLES x, y\n\
        v == <<x, y>>\n\
        Init == x = 0 /\\ y = 0\n\
        Step(p) == IF p = 1 THEN x = 0 /\\ x' = 1 /\\ y' = y ELSE y = 0 /\\ y' = 1 /\\ x' = x\n\
        Next == \\E p \\in 1..2 : Step(p)\n\
        RECURSIVE Once(_)\n\
        Once(k) == IF k = 0 THEN WF_v(Next) ELSE Once(k - 1)\n\
        RECURSIVE Both(_)\n\
        Both(k) == IF k = 0 THEN WF_v(Next) ELSE Both(k - 1) /\\ Both(k - 1)\n\
        RECURSIVE Each(_)\n\
        Each(k) == IF k = 0 THEN TRUE ELSE WF_v(Step(k)) /\\ Each(k - 1)\n\
        AllOf(S) == \\A p \\in S : WF_v(Step(p))\n\
        Good == Init /\\ [][Next]_v /\\ WF_v(Next)\n\
        Spec == Init /\\ [][Next]_v /\\ {specification}\n\
        Done == <>(x = 1 /\\ y = 1)\n\
        ====\n"
    )
}

fn check_recursive(
    engine: LivenessEngine,
    name: &str,
    specification: &str,
    cfg: &str,
) -> CheckResult {
    check_with(
        engine,
        name,
        &recursive_module(name, specification),
        Some(cfg),
    )
}

const ENGINES: [LivenessEngine; 2] = [LivenessEngine::Tableau, LivenessEngine::Legacy];

#[test]
fn a_specification_the_cfg_does_not_use_is_not_expanded() {
    for (name, cfg) in [
        ("UnusedInitNext", "INIT Init\nNEXT Next\n"),
        ("UnusedSpec", "SPECIFICATION Good\nPROPERTY Done\n"),
    ] {
        match check_recursive(LivenessEngine::Tableau, name, "Both(1000)", cfg) {
            CheckResult::Ok(stats) => assert_eq!(stats.states_explored, 4),
            other => panic!("{name}: {other:?}"),
        }
    }
}

/// The expansion follows the branch the constants select, so an operator that calls
/// itself twice is as large as its recursion and not as large as the depth limit
/// allows.
#[test]
fn a_recursive_fairness_operator_is_expanded_as_far_as_its_constants_say() {
    let cfg = "SPECIFICATION Spec\nPROPERTY Done\n";
    for engine in ENGINES {
        for (index, holds) in [
            "Once(40)",
            "Both(5)",
            "Each(2)",
            "[]Both(2)",
            r"(\A k \in 0..2 : Both(k))",
        ]
        .into_iter()
        .enumerate()
        {
            match check_recursive(engine, &format!("Recursive{engine:?}{index}"), holds, cfg) {
                CheckResult::Ok(_) => {}
                other => panic!("{holds} drives both processes, {engine:?}: {other:?}"),
            }
        }
        match check_recursive(engine, &format!("RecursiveOne{engine:?}"), "Each(1)", cfg) {
            CheckResult::LivenessViolation(..) => {}
            other => panic!("Each(1) leaves y behind, {engine:?}: {other:?}"),
        }
    }
}

#[test]
fn a_recursive_property_is_expanded_as_far_as_its_constants_say() {
    let module = |name: &str, depth: usize| {
        recursive_module(name, "WF_v(Next)").replace(
            "Done == <>(x = 1 /\\ y = 1)\n",
            &format!(
                "RECURSIVE Reach(_)\n\
                Reach(k) == IF k = 0 THEN <>(x = 1) ELSE Reach(k - 1) /\\ Reach(k - 1)\n\
                Done == Reach({depth})\n"
            ),
        )
    };
    let check = |name: &str, depth: usize| {
        let cfg = Some("SPECIFICATION Spec\nPROPERTY Done\n");
        check_with_engine(name, &module(name, depth), cfg)
    };
    match check("RecursiveProperty", 4) {
        CheckResult::Ok(_) => {}
        other => panic!("every fair behavior reaches x = 1: {other:?}"),
    }
    let name = "RecursivePropertyLegacy";
    let cfg = "INIT Init\nNEXT Next\nPROPERTY Done\n";
    let mut spec = parse(&module(name, 4)).unwrap();
    let rejected = apply_config(
        &parse_cfg(cfg).unwrap(),
        &mut spec,
        &mut Env::new(),
        &mut legacy_config(),
        &[],
        &[],
        false,
    )
    .unwrap_err();
    assert!(
        rejected.contains("the legacy liveness engine expands both branches"),
        "{rejected}"
    );
}

/// The condition of a recursive fairness operator can call an operator of an extended module
/// (#698).
#[test]
fn a_recursive_fairness_operator_calls_an_operator_of_an_extended_module() {
    let library = "---- MODULE Zeros ----\nEXTENDS Naturals\nZero(k) == k = 0\n====\n";
    for engine in ENGINES {
        for (name, base, holds) in [
            ("ExtendedCondition", "WF_x(Next)", true),
            ("ExtendedConditionUnfair", "TRUE", false),
        ] {
            let root = format!(
                "---- MODULE {name} ----\n\
                EXTENDS Naturals, Zeros\n\
                VARIABLE x\n\
                Init == x = 0\n\
                Next == x < 3 /\\ x' = x + 1\n\
                RECURSIVE Fair(_)\n\
                Fair(k) == IF Zero(k) THEN {base} ELSE Fair(k - 1)\n\
                Spec == Init /\\ [][Next]_x /\\ Fair(2)\n\
                Done == <>(x = 3)\n\
                ====\n"
            );
            let modules = [(name, root.as_str()), ("Zeros", library)];
            let cfg = Some("SPECIFICATION Spec\nPROPERTY Done\n");
            match check_modules(engine, &modules, cfg) {
                CheckResult::Ok(_) if holds => {}
                CheckResult::LivenessViolation(..) if !holds => {}
                other => panic!("{base}, {engine:?}: {other:?}"),
            }
        }
    }
}

#[test]
fn a_recursive_operator_of_an_instance_is_expanded() {
    let library = "---- MODULE Counting ----\n\
        EXTENDS Naturals\n\
        CONSTANT Goal\n\
        VARIABLE n\n\
        Step == n < 4 /\\ n' = n + 1\n\
        RECURSIVE Fair(_)\n\
        Fair(k) == IF k = 0 THEN WF_n(Step) ELSE Fair(k - 1) /\\ Fair(k - 1)\n\
        RECURSIVE Reaches(_)\n\
        Reaches(k) == IF k = 0 THEN <>(n = Goal) ELSE Reaches(k - 1) \\/ Reaches(k - 1)\n\
        ====\n";
    let instances = [
        ("L == INSTANCE Counting WITH n <- p, Goal <- 4", "L", true),
        ("L == INSTANCE Counting WITH n <- p, Goal <- 7", "L", false),
        ("L(Goal) == INSTANCE Counting WITH n <- p", "L(4)", true),
        ("L(Goal) == INSTANCE Counting WITH n <- p", "L(7)", false),
    ];
    for (index, (declaration, instance, holds)) in instances.into_iter().enumerate() {
        let name = format!("InstanceRecursion{index}");
        let root = format!(
            "---- MODULE {name} ----\n\
            EXTENDS Naturals\n\
            VARIABLE p\n\
            {declaration}\n\
            Init == p = 0\n\
            Next == p < 4 /\\ p' = p + 1\n\
            Spec == Init /\\ [][Next]_p /\\ {instance}!Fair(3)\n\
            Live == {instance}!Reaches(3)\n\
            ====\n"
        );
        let modules = [(name.as_str(), root.as_str()), ("Counting", library)];
        let cfg = Some("SPECIFICATION Spec\nPROPERTY Live\n");
        match check_modules(LivenessEngine::Tableau, &modules, cfg) {
            CheckResult::Ok(_) if holds => {}
            CheckResult::LivenessViolation(..) if !holds => {}
            other => panic!("{declaration}: {other:?}"),
        }
    }
}

/// The branch a constant `IF` selects keeps its meaning: a state predicate is about
/// the initial state.
#[test]
fn a_state_predicate_a_constant_if_selects_is_about_the_initial_state() {
    for (index, (predicate, holds)) in [("x = 0", true), ("x = 1", false)].into_iter().enumerate() {
        let name = format!("SelectedPredicate{index}");
        let module = recursive_module(&name, "WF_v(Next)").replace(
            "Done == <>(x = 1 /\\ y = 1)\n",
            &format!("Done == IF 1 = 2 THEN <>(x = 1) ELSE {predicate}\n"),
        );
        let cfg = Some("SPECIFICATION Spec\nPROPERTY Done\n");
        match check_with_engine(&name, &module, cfg) {
            CheckResult::Ok(_) if holds => {}
            CheckResult::LivenessViolation(..) if !holds => {}
            other => panic!("{predicate}: {other:?}"),
        }
    }
}

#[test]
fn an_expansion_past_its_limits_is_an_error() {
    let cfg = "SPECIFICATION Spec\nPROPERTY Done\n";
    for (name, specification, expected) in [
        (
            "TooDeep",
            "Once(1000)",
            "`Once` is still not fully expanded after 256 nested calls",
        ),
        (
            "TooLarge",
            "Both(60)",
            "the temporal formula is too large once its operators are expanded",
        ),
    ] {
        for engine in ENGINES {
            let result = check_recursive(engine, &format!("{name}{engine:?}"), specification, cfg);
            let message = format!("{result:?}");
            assert!(message.contains(expected), "{engine:?}: {message}");
        }
    }
}

/// `[]WF_v(A)` is `WF_v(A)`, also when a quantifier or an operator stands between
/// the two.
#[test]
fn boxed_quantified_fairness_is_applied() {
    let cfg = "SPECIFICATION Spec\nPROPERTY Done\n";
    for engine in ENGINES {
        for (index, holds) in [
            r"[](\A p \in 1..2 : WF_v(Step(p)))",
            r"[](\A q \in {1} : \A p \in 1..2 : WF_v(Step(p)))",
            "[]AllOf(1..2)",
            r"[](\A p \in 1..2 : []WF_v(Step(p)))",
            r"[]((\A p \in {1} : WF_v(Step(p))) /\ WF_v(Step(2)))",
            r"[](\A p \in 1..2 : WF_v(Step(p)) /\ []<>(x < 2))",
            r"[](IF 1 = 1 THEN \A p \in 1..2 : WF_v(Step(p)) ELSE TRUE)",
        ]
        .into_iter()
        .enumerate()
        {
            match check_recursive(engine, &format!("Boxed{engine:?}{index}"), holds, cfg) {
                CheckResult::Ok(_) => {}
                other => panic!("{holds} drives both processes, {engine:?}: {other:?}"),
            }
        }
        let one = r"[](\A p \in {1} : WF_v(Step(p)))";
        match check_recursive(engine, &format!("BoxedOne{engine:?}"), one, cfg) {
            CheckResult::LivenessViolation(..) => {}
            other => panic!("{one} leaves y behind, {engine:?}: {other:?}"),
        }
    }
}

/// Without a cfg the operators a `*Spec` definition names are read as with one,
/// whichever module defines them.
#[test]
fn a_temporal_operator_of_another_module_is_read_without_a_cfg() {
    let library = "---- MODULE Library ----\n\
        EXTENDS Naturals\n\
        VARIABLE p\n\
        Step == p < 4 /\\ p' = p + 1\n\
        Fair == WF_p(Step)\n\
        Reaches(k) == <>(p = k)\n\
        ====\n";
    let importing = [
        ("Extended", "EXTENDS Library\n", "", ""),
        (
            "Instanced",
            "EXTENDS Naturals\nVARIABLE p\n",
            "L == INSTANCE Library\n",
            "L!",
        ),
    ];
    for (name, header, instance, prefix) in importing {
        for (goal, holds) in [(4, true), (7, false)] {
            let module = format!("{name}{goal}");
            let source = format!(
                "---- MODULE {module} ----\n{header}{instance}\
                Init == p = 0\n\
                Next == {prefix}Step\n\
                Spec == Init /\\ [][Next]_p /\\ {prefix}Fair /\\ {prefix}Reaches({goal})\n\
                ====\n"
            );
            let modules = [(module.as_str(), source.as_str()), ("Library", library)];
            for engine in ENGINES {
                match check_modules(engine, &modules, None) {
                    CheckResult::Ok(_) if holds => {}
                    CheckResult::LivenessViolation(..) if !holds => {}
                    other => panic!("{module}, {engine:?}: {other:?}"),
                }
            }
        }
    }
}

const COUNTER: &str = "---- MODULE Counter ----\n\
    EXTENDS Naturals\n\
    VARIABLE h\n\
    Init == h = 0\n\
    Next == h < 2 /\\ h' = h + 1\n\
    First == h = 0 /\\ h' = 1\n\
    Spec == Init /\\ [][Next]_h /\\ WF_h(Next)\n\
    Fair == WF_h(First)\n\
    ====\n";

/// The check of a module that counts to 2, with `definitions` added and
/// [`COUNTER`] beside it, by a cfg that defines no behavior, and the warnings of the run.
fn check_without_a_behavior(
    engine: LivenessEngine,
    name: &str,
    definitions: &str,
    cfg: &str,
) -> (CheckResult, String) {
    let dir = std::env::temp_dir().join(format!("tla_module_behavior_{name}_{engine:?}"));
    std::fs::create_dir_all(&dir).unwrap();
    let root = format!(
        "---- MODULE {name} ----\n\
        EXTENDS Naturals\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Next == x < 2 /\\ x' = x + 1\n\
        Dead == x = 9 /\\ x' = 10\n\
        Done == <>(x = 2)\n\
        {definitions}\n\
        ====\n"
    );
    std::fs::write(dir.join(format!("{name}.tla")), root).unwrap();
    std::fs::write(dir.join("Counter.tla"), COUNTER).unwrap();
    std::fs::write(
        dir.join(format!("{name}.cfg")),
        format!("{cfg}CHECK_DEADLOCK FALSE\n"),
    )
    .unwrap();
    let prepared = tla_checker::load::prepare_from_path_with_engine(
        &dir.join(format!("{name}.tla")),
        None,
        &[],
        engine,
    )
    .unwrap();
    let mut spec = prepared.spec;
    let mut cc = prepared.checker_config;
    cc.check_liveness = true;
    let mut warnings: Vec<String> = prepared.warnings.into_iter().map(|w| w.value).collect();
    warnings.extend(read_module_specifications(&mut spec, &cc));
    let result = tla_checker::checker::check(&spec, &prepared.domains, &cc);
    let _ = std::fs::remove_dir_all(&dir);
    (result, warnings.join("\n"))
}

const LEFT_OUT: &str = "are neither assumed nor checked";

/// A run has one behavior: with a `Spec`, the fairness of another definition is not
/// assumed, and its conjuncts are not checked.
#[test]
fn without_a_cfg_behavior_only_spec_is_read() {
    let refinements = [
        ("A == INSTANCE Counter WITH h <- x", "A!Spec"),
        (
            "A == INSTANCE Counter WITH h <- (IF x = 0 THEN 0 ELSE 2)",
            "A!Spec",
        ),
        ("", "Init /\\ [][Next]_x /\\ WF_x(Next)"),
        ("", "Init /\\ [][Next]_x /\\ WF_x(Next) /\\ <>(x = 7)"),
    ];
    for engine in ENGINES {
        for (index, (instance, refined)) in refinements.into_iter().enumerate() {
            let definitions =
                format!("{instance}\nSpec == Init /\\ [][Next]_x\nRefinedSpec == {refined}");
            let name = format!("OneBehavior{index}");
            let (result, warnings) =
                check_without_a_behavior(engine, &name, &definitions, "PROPERTY Done\n");
            match &result {
                CheckResult::LivenessViolation(violation, _) if violation.property == "Done" => {}
                other => panic!("{refined}, {engine:?}: nothing in Spec is fair; got {other:?}"),
            }
            assert!(
                warnings.contains("RefinedSpec") && warnings.contains(LEFT_OUT),
                "{refined}: {warnings}"
            );
        }
    }
}

#[test]
fn without_a_cfg_behavior_nor_spec_the_only_candidate_is_read() {
    let fair = "FairSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nTypeSpec == x \\in Nat";
    let two = format!("{fair}\nPlainSpec == Init /\\ [][Next]_x");
    for engine in ENGINES {
        let (result, warnings) =
            check_without_a_behavior(engine, "OnlyCandidate", fair, "PROPERTY Done\n");
        assert!(matches!(result, CheckResult::Ok(_)), "{result:?}");
        assert!(!warnings.contains(LEFT_OUT), "{warnings}");
        let (result, warnings) =
            check_without_a_behavior(engine, "TwoCandidates", &two, "PROPERTY Done\n");
        assert!(
            matches!(result, CheckResult::LivenessViolation(..)),
            "which one is the behavior is not known: {result:?}"
        );
        assert!(
            warnings.contains("formulas of FairSpec are")
                && warnings.contains("none is named Spec"),
            "{warnings}"
        );
    }
}

/// A definition that adds nothing to `Spec` is not reported as left out.
#[test]
fn a_definition_within_spec_is_not_reported() {
    let definitions = "FairSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nSpec == FairSpec";
    let (result, warnings) = check_without_a_behavior(
        LivenessEngine::Tableau,
        "WithinSpec",
        definitions,
        "PROPERTY Done\n",
    );
    assert!(matches!(result, CheckResult::Ok(_)), "{result:?}");
    assert!(!warnings.contains(LEFT_OUT), "{warnings}");
}

/// A `*Spec` definition the cfg lists under `PROPERTY` and that is not the behavior is
/// checked whole, its fairness included.
#[test]
fn a_specification_listed_as_a_property_is_checked_whole() {
    let refined = "RefinedSpec == Init /\\ [][Next]_x /\\ WF_x(Next)";
    for (name, fairness, holds) in [
        ("RefinesUnfair", "TRUE", false),
        ("RefinesFair", "WF_x(Next)", true),
    ] {
        let definitions = format!("Spec == Init /\\ [][Next]_x /\\ {fairness}\n{refined}");
        let (result, warnings) = check_without_a_behavior(
            LivenessEngine::Tableau,
            name,
            &definitions,
            "PROPERTY RefinedSpec\n",
        );
        match &result {
            CheckResult::Ok(_) if holds => {}
            CheckResult::LivenessViolation(violation, _)
                if !holds && violation.property == "RefinedSpec" => {}
            other => panic!("{name}: {other:?}"),
        }
        assert!(!warnings.contains(LEFT_OUT), "{warnings}");
    }
}

/// `\A` and `[]` distribute over `/\`, so an assumption under them does not take the
/// conjunct next to it along.
#[test]
fn a_conjunct_beside_an_assumption_under_a_quantifier_is_checked() {
    let either = r"(WF_x(Next) \/ WF_x(Dead))";
    for engine in ENGINES {
        for (index, conjunct) in [
            format!(r"\A p \in {{1, 7}} : {either} /\ <>(x = p)"),
            format!(r"[](\A p \in {{7}} : {either} /\ <>(x = p))"),
            format!(r"[]({either} /\ <>(x = 7))"),
        ]
        .into_iter()
        .enumerate()
        {
            let definitions = format!("Spec == Init /\\ [][Next]_x /\\ {conjunct}");
            let name = format!("BesideAssumption{index}");
            let (result, _) = check_without_a_behavior(engine, &name, &definitions, "");
            assert!(
                matches!(result, CheckResult::LivenessViolation(..)),
                "{conjunct}, {engine:?}: x never reaches 7; got {result:?}"
            );
        }
    }
}

/// The fairness of an instance that maps a variable to an expression is an assumption
/// like any other, not a property.
#[test]
fn the_fairness_of_a_mapping_instance_is_assumed_without_a_cfg() {
    let check = |name: &str, fairness: &str| {
        let definitions = format!(
            "M == INSTANCE Counter WITH h <- (IF x = 0 THEN 0 ELSE 1)\n\
            Spec == Init /\\ [][Next]_x /\\ {fairness} /\\ <>(x = 1)"
        );
        check_without_a_behavior(LivenessEngine::Tableau, name, &definitions, "").0
    };
    let fair = check("MappedFair", "M!Fair");
    assert!(matches!(fair, CheckResult::Ok(_)), "{fair:?}");
    let unfair = check("MappedUnfair", "TRUE");
    assert!(
        matches!(unfair, CheckResult::LivenessViolation(..)),
        "{unfair:?}"
    );
}

/// The legacy engine applies the fairness a recursion or a constant `IF` selects, so it
/// does not warn that it leaves it out.
#[test]
fn the_legacy_engine_warns_only_of_assumptions_it_leaves_out() {
    let recursive = "RECURSIVE Fair(_)\n\
        Fair(k) == IF k = 0 THEN WF_x(Next) ELSE Fair(k - 1)\n\
        RECURSIVE Reach(_)\n\
        Reach(k) == IF k = 0 THEN <>(x = 1) ELSE Reach(k - 1)";
    for (index, (conjunct, applied)) in [
        ("Fair(2)", true),
        ("(IF 1 = 1 THEN SF_x(Next) ELSE TRUE)", true),
        (r"(\A k \in 0..1 : Fair(k))", true),
        ("Fair(x)", false),
        ("Reach(2)", false),
        ("(IF x = 0 THEN WF_x(Next) ELSE TRUE)", false),
        (r"(WF_x(Next) \/ WF_x(Dead))", false),
    ]
    .into_iter()
    .enumerate()
    {
        let source = format!(
            "---- MODULE M ----\n\
            EXTENDS Naturals\n\
            VARIABLE x\n\
            Init == x = 0\n\
            Next == x < 2 /\\ x' = x + 1\n\
            Dead == x = 9 /\\ x' = 10\n\
            {recursive}\n\
            Spec == Init /\\ [][Next]_x /\\ {conjunct}\n\
            Done == <>(x = 2)\n\
            ====\n"
        );
        let cfg = "SPECIFICATION Spec\nPROPERTY Done\n";
        let (_, warnings) = apply_with_engine(&source, cfg, LivenessEngine::Legacy);
        assert_eq!(
            !warnings.iter().any(|w| w.contains("assumptions")),
            applied,
            "{index}, {conjunct}: {warnings:?}"
        );
    }
}

/// A definition the cfg checks is not assumed, nor is one that only names a formula of
/// an instance: both would make the run prove the fairness it takes for granted.
#[test]
fn a_formula_that_is_checked_or_of_an_instance_is_not_the_behavior() {
    let refined = "A == INSTANCE Counter WITH h <- x\nRefinedSpec == A!Spec";
    let renamed = "A == INSTANCE Counter WITH h <- x\nOther == A!Spec\nRefinedSpec == Other";
    let written = "RefinedSpec == Init /\\ [][Next]_x /\\ WF_x(Next)";
    let through = "Fair(u) == WF_u(Next)\nRefinedSpec == Init /\\ [][Next]_x /\\ Fair(x)";
    let named = "Spec == Init /\\ [][Next]_x /\\ WF_x(Next)";
    for (name, definitions, property, warned) in [
        ("ChecksInstance", refined, "RefinedSpec", false),
        ("ChecksRenamed", renamed, "RefinedSpec", false),
        ("ChecksWritten", written, "RefinedSpec", false),
        ("ChecksOperator", through, "RefinedSpec", false),
        ("ChecksSpec", named, "Spec", false),
        ("NamesInstance", refined, "Done", true),
        ("NamesRenamed", renamed, "Done", true),
    ] {
        let (result, warnings) = check_without_a_behavior(
            LivenessEngine::Tableau,
            name,
            definitions,
            &format!("PROPERTY {property}\n"),
        );
        assert!(
            matches!(&result, CheckResult::LivenessViolation(violation, _)
                if violation.property == property),
            "{name}: {result:?}"
        );
        assert_eq!(
            warnings.contains("only names an operator of an instance"),
            warned,
            "{name}: {warnings}"
        );
    }
}

#[test]
fn spec_is_the_behavior_also_when_it_names_an_operator_of_an_instance() {
    let definitions = "A == INSTANCE Counter WITH h <- x\nSpec == A!Spec";
    let (result, warnings) = check_without_a_behavior(
        LivenessEngine::Tableau,
        "SpecOfInstance",
        definitions,
        "PROPERTY Done\n",
    );
    assert!(matches!(result, CheckResult::Ok(_)), "{result:?}");
    assert!(!warnings.contains(LEFT_OUT), "{warnings}");
}

#[test]
fn candidates_with_the_same_temporal_conjuncts_are_one_behavior() {
    let definitions = "FirstSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nSecondSpec == FirstSpec";
    for engine in ENGINES {
        let (result, warnings) =
            check_without_a_behavior(engine, "SameBehavior", definitions, "PROPERTY Done\n");
        assert!(matches!(result, CheckResult::Ok(_)), "{result:?}");
        assert!(!warnings.contains(LEFT_OUT), "{warnings}");
    }
}

#[test]
fn a_recursive_temporal_operator_of_a_let_is_expanded() {
    let recursive = |base: &str| {
        format!("(LET RECURSIVE R(_) R(k) == IF k = 0 THEN {base} ELSE R(k - 1) IN R(2))")
    };
    let never = "<>(x = 5)";
    for engine in ENGINES {
        let fair = recursive("WF_v(Next)");
        let cfg = "SPECIFICATION Spec\nPROPERTY Done\nCHECK_DEADLOCK FALSE\n";
        let result = check_recursive(engine, "LetFairness", &fair, cfg);
        assert!(matches!(result, CheckResult::Ok(_)), "{result:?}");
    }
    for (name, base, holds) in [
        ("LetReached", "<>(x = 1 /\\ y = 1)", true),
        ("LetNever", never, false),
    ] {
        let module = recursive_module(name, "WF_v(Next)")
            .replace("Done ==", &format!("Prop == {}\nDone ==", recursive(base)));
        let cfg = "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n";
        let result = check_with_engine(name, &module, Some(cfg));
        match &result {
            CheckResult::Ok(_) if holds => {}
            CheckResult::LivenessViolation(..) if !holds => {}
            other => panic!("{name}: {other:?}"),
        }
    }
}

/// A `CASE` with temporal branches has no temporal form here, as in TLC. Under both
/// engines it is an error, never fairness that is left out in silence.
#[test]
fn a_case_with_temporal_branches_in_the_specification_is_an_error() {
    let recursive = "(LET RECURSIVE R(_) \
        R(k) == CASE k = 0 -> WF_v(Next) [] OTHER -> R(k - 1) IN R(2))";
    let cfg = "SPECIFICATION Spec\nPROPERTY Done\nCHECK_DEADLOCK FALSE\n";
    for engine in ENGINES {
        for (name, conjunct) in [
            ("CaseRecursive", recursive),
            ("CaseFair", "(CASE 1 = 1 -> WF_v(Next) [] OTHER -> TRUE)"),
            (
                "CaseReach",
                "(CASE 1 = 1 -> <>(x = 1) [] OTHER -> <>(y = 1))",
            ),
        ] {
            let result = check_recursive(engine, name, conjunct, cfg);
            assert!(
                matches!(
                    result,
                    CheckResult::PrepareError(PrepareSpecError::LivenessProperty(_))
                ),
                "{name}, {engine:?}: {result:?}"
            );
        }
    }
}

/// The recursion of a `LET` operator that goes through a quantifier, another operator, a
/// `LET` of its own or an operator whose `LET` uses the same name. The verdicts are TLC's
/// for the formula each expands to.
#[test]
fn a_recursive_let_operator_is_expanded_however_it_reaches_itself() {
    let forall =
        r"(LET RECURSIVE R(_) R(k) == IF k = 0 THEN @ ELSE \A j \in 0..(k - 1) : R(j) IN R(2))";
    let exists =
        r"(LET RECURSIVE R(_) R(k) == IF k = 0 THEN @ ELSE \E j \in 0..(k - 1) : R(j) IN R(2))";
    let mutual = |from: usize| {
        format!(
            "(LET RECURSIVE R(_), Q(_) R(k) == IF k = 0 THEN @ ELSE Q(k - 1) \
             Q(k) == IF k = 0 THEN [](x < 9) ELSE R(k - 1) IN R({from}))"
        )
    };
    let nested = "(LET RECURSIVE R(_) \
        R(k) == LET S(i) == IF i = 0 THEN @ ELSE \\A j \\in 0..(i - 1) : R(j) IN S(k) IN R(2))";
    let captured = "(LET RECURSIVE R(_) \
        R(k) == IF k = 0 THEN @ ELSE Wrap(R(k - 1), 1) IN R(2))";
    let hidden = "(LET RECURSIVE R(_) \
        R(k) == IF k = 0 THEN @ ELSE R(k - 1) S(i) == R(i) IN Wrap(S(2), 1))";
    let condition = "(LET Zero(i) == i = 0 RECURSIVE R(_) \
        R(k) == IF Zero(k) THEN @ ELSE R(k - 1) IN R(2))";
    let wrap = "Wrap(p, n) == LET RECURSIVE R(_) R(k) == IF k = 0 THEN p ELSE R(k - 1) \
        Q(k) == R(k) IN Q(n)";
    let forms = [
        ("LetForall", forall.to_string(), true),
        ("LetExists", exists.to_string(), true),
        ("LetMutualEven", mutual(4), true),
        ("LetMutualOdd", mutual(3), false),
        ("LetNested", nested.to_string(), true),
        ("LetCaptured", captured.to_string(), true),
        ("LetHidden", hidden.to_string(), true),
        ("LetCondition", condition.to_string(), true),
    ];
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n";
    for (name, form, reaches_base) in forms {
        for (role, fairness, property, holds) in [
            (
                "Assumed",
                form.replace('@', "WF_v(Next)"),
                "<>(x = 1 /\\ y = 1)".to_string(),
                reaches_base,
            ),
            (
                "Checked",
                "WF_v(Next)".to_string(),
                form.replace('@', "<>(x = 5)"),
                !reaches_base,
            ),
        ] {
            let name = format!("{name}{role}");
            let module = recursive_module(&name, &fairness)
                .replace("v == <<x, y>>\n", &format!("v == <<x, y>>\n{wrap}\n"))
                .replace("Done ==", &format!("Prop == {property}\nDone =="));
            let result = check_with_engine(&name, &module, Some(cfg));
            match &result {
                CheckResult::Ok(_) if holds => {}
                CheckResult::LivenessViolation(..) if !holds => {}
                other => panic!("{name}: {other:?}"),
            }
        }
    }
}

/// A module where `x` counts to 3 and `t` toggles, so a property about `x` needs the
/// fairness of `Go`, with an extended module and an instance.
fn check_counter(
    engine: LivenessEngine,
    name: &str,
    definitions: &str,
    fairness: &str,
    property: &str,
) -> CheckResult {
    let module = format!(
        "---- MODULE {name} ----\n\
        EXTENDS Naturals, {name}Lib\n\
        VARIABLES x, t\n\
        v == <<x, t>>\n\
        Init == x = 0 /\\ t = 0\n\
        Go == x < 3 /\\ x' = x + 1 /\\ t' = t\n\
        Tog == t' = 1 - t /\\ x' = x\n\
        Next == Go \\/ Tog\n\
        I(k) == INSTANCE {name}Sets WITH w <- x\n\
        {definitions}\n\
        Spec == Init /\\ [][Next]_v /\\ ({fairness})\n\
        Prop == {property}\n\
        ====\n"
    );
    let library = format!(
        "---- MODULE {name}Lib ----\n\
        EXTENDS Naturals\n\
        Up(x) == 1..x\n\
        Low == {{t \\in 1..3 : t < 3}}\n\
        Local == LET x == 2 IN 1..x\n\
        Shift(t) == {{x + 1 : x \\in 0..t}}\n\
        Table == [x \\in 1..2 |-> x]\n\
        ====\n"
    );
    let sets = format!(
        "---- MODULE {name}Sets ----\n\
        EXTENDS Naturals\n\
        CONSTANT k\n\
        VARIABLE w\n\
        Nodes(x) == {{t \\in 1..5 : t <= x + k}}\n\
        Below == 0..w\n\
        Ev(a) == <>(w = a + k)\n\
        ====\n"
    );
    check_modules(
        engine,
        &[
            (name, &module),
            (&format!("{name}Lib"), &library),
            (&format!("{name}Sets"), &sets),
        ],
        Some("SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n"),
    )
}

fn assert_verdict(name: &str, engine: LivenessEngine, result: &CheckResult, holds: bool) {
    match result {
        CheckResult::Ok(_) if holds => {}
        CheckResult::LivenessViolation(..) if !holds => {}
        other => panic!("{name}, {engine:?}: {other:?}"),
    }
}

/// The body of a `LET` operator refers to the names visible where it is written, also
/// when the operator it is passed to binds the same name.
#[test]
fn a_let_operator_keeps_its_names_under_a_binder_of_another_operator() {
    let definitions = r"St(k, i) == x = 0 /\ k = 1 /\ i = 1 /\ Go
AllT(P(_)) == \A i \in 0..2 : P(i)
AllP(p) == \A i \in 1..2 : <>(p /\ x >= 0 * i)
Inner(n) == \A i \in {n} : LET S(k) == WF_v(St(k, i)) IN AllT(S)";
    let fair = "WF_v(Go)";
    let assumed =
        |element: usize| format!(r"\A i \in {{{element}}} : LET S(k) == WF_v(St(k, i)) IN AllT(S)");
    let nested = |outer: usize, inner: usize| format!(r"\A i \in {{{outer}}} : Inner({inner})");
    let checked =
        |element: usize| format!(r"\A i \in {{{element}}} : LET S(k) == x = k + i IN AllP(S(1))");
    for engine in ENGINES {
        for (name, fairness, property, holds) in [
            ("KeptAssumedOne", assumed(1), "<>(x = 1)".to_string(), true),
            ("KeptAssumedTwo", assumed(2), "<>(x = 1)".to_string(), false),
            ("KeptNestedOne", nested(2, 1), "<>(x = 1)".to_string(), true),
            (
                "KeptNestedTwo",
                nested(1, 2),
                "<>(x = 1)".to_string(),
                false,
            ),
            ("KeptCheckedTwo", fair.to_string(), checked(2), true),
            ("KeptCheckedThree", fair.to_string(), checked(3), false),
        ] {
            let result = check_counter(engine, name, definitions, &fairness, &property);
            assert_verdict(name, engine, &result, holds);
        }
    }
    let reused = r"Each(F(_)) == \A k \in 1..3 : []<>(x >= k)
Over(F(_)) == \A k \in 1..4 : []<>(x >= k)
Low(F(_), n) == \A i \in 0..n : <>F(i)
Call(i(_), n) == Low(LAMBDA k : i(k), n)
Pair(p, k) == <>(p /\ x >= k)
Swap(k(_), n) == \A i \in {n} : Pair(k(0), i)";
    for (name, property, holds) in [
        (
            "BinderHolds",
            "LET k(p) == <>(x = p) IN Each(LAMBDA p : x >= p) /\\ k(1)",
            true,
        ),
        (
            "BinderFails",
            "LET k(p) == <>(x = p) IN Over(LAMBDA p : x >= p) /\\ k(1)",
            false,
        ),
        ("CalleeHolds", "Call(LAMBDA p : x = p, 3)", true),
        ("CalleeFails", "Call(LAMBDA p : x = p, 4)", false),
        ("ArgumentHolds", "Swap(LAMBDA p : x >= p, 3)", true),
        ("ArgumentFails", "Swap(LAMBDA p : x >= p, 4)", false),
    ] {
        for engine in ENGINES {
            let result = check_counter(engine, name, reused, fair, property);
            assert_verdict(name, engine, &result, holds);
        }
    }
    let each = r"All(P(_)) == \A i \in 1..2 : []<>P(i)";
    for (name, element, holds) in [("KeptEachOne", 1, true), ("KeptEachTwo", 2, false)] {
        let property =
            format!(r"\E i \in {{{element}}} : LET S(k) == x = 3 /\ k + i <= 3 IN All(S)");
        let engine = LivenessEngine::Tableau;
        let result = check_counter(engine, name, each, fair, &property);
        assert_verdict(name, engine, &result, holds);
    }
}

/// A set is constant when its value is, whatever the parameters and bound names of the
/// operators it calls are called.
#[test]
fn a_quantifier_ranges_over_a_set_whose_operators_reuse_variable_names() {
    let sets = [
        ("Parameter", "Up(2)"),
        ("Bound", "Low"),
        ("LocalValue", "Local"),
        ("Mapped", "Shift(1)"),
        ("Function", "DOMAIN Table"),
        ("Instance", "I(1)!Nodes(1)"),
    ];
    for engine in ENGINES {
        for (name, set) in sets {
            for (role, fairness, property, holds) in [
                ("Assumed", r"WF_v(Go /\ i = i)", "<>(x = 3)", true),
                ("Unfair", r"WF_v(Go /\ i = 3)", "<>(x = 3)", false),
                ("Checked", "WF_v(Go)", r"<>(x = 3 /\ i <= 2)", true),
                ("Refuted", "WF_v(Go)", "<>(x = i + 2)", false),
            ] {
                let name = format!("{name}{role}");
                let over = |formula: &str| format!(r"\A i \in {set} : {formula}");
                let (fairness, property) = if fairness.contains('i') {
                    (over(fairness), property.to_string())
                } else {
                    (fairness.to_string(), over(property))
                };
                let result = check_counter(engine, &name, "", &fairness, &property);
                assert_verdict(&name, engine, &result, holds);
            }
        }
    }
}

/// A set that reads a state variable through an operator or an instance is an error, as an
/// assumption and as a property.
#[test]
fn a_quantifier_over_a_set_that_reads_the_state_is_an_error() {
    let definitions = r"Near(n) == n..x";
    for (name, set) in [
        ("StateVariable", "0..x"),
        ("StateArgument", "Up(x)"),
        ("StateOperator", "Near(0)"),
        ("StateInstance", "I(1)!Below"),
        ("StateInstanceArgument", "I(1)!Nodes(x)"),
        ("StateInstanceParameter", "I(x)!Nodes(1)"),
    ] {
        for engine in ENGINES {
            let fairness = format!(r"\A i \in {set} : WF_v(Go /\ i = i)");
            let result = check_counter(engine, name, definitions, &fairness, "<>(x = 3)");
            match &result {
                CheckResult::PrepareError(PrepareSpecError::LivenessProperty(message)) => assert!(
                    message.contains("must be constant, and it depends on the state variable `x`"),
                    "{name}, {engine:?}: {message}"
                ),
                other => panic!("{name}, {engine:?}: {other:?}"),
            }
        }
        if set.contains('!') {
            continue;
        }
        let module = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\n{definitions}\n\
            Up(n) == 1..n\nInit == x = 0\nNext == x' = 1 - x\n\
            Prop == \\A i \\in {set} : <>(x = i)\n====\n"
        );
        let mut spec = parse(&module).unwrap();
        let cfg = parse_cfg("INIT Init\nNEXT Next\nPROPERTY Prop\n").unwrap();
        let (mut domains, mut config) = (Env::new(), CheckerConfig::default());
        let error =
            apply_config(&cfg, &mut spec, &mut domains, &mut config, &[], &[], false).unwrap_err();
        assert!(
            format!("{error:?}").contains("does not depend on the state"),
            "{name}: {error:?}"
        );
    }
}

/// Two recursive `LET` operators with one name are two operators.
#[test]
fn recursive_let_operators_with_one_name_are_told_apart() {
    let definitions = |base: &str| {
        format!(
            "M1(m) == LET RECURSIVE R(_) R(j) == IF j = 0 THEN {base} ELSE R(j - 1) IN R(m)\n\
             M2(n) == LET RECURSIVE R(_) R(k) == IF k = 0 THEN M1(n) ELSE R(k - 1) IN R(n)"
        )
    };
    for engine in ENGINES {
        let assumed = definitions("WF_v(Go)");
        let result = check_counter(engine, "SameNameAssumed", &assumed, "M2(1)", "<>(x = 3)");
        assert_verdict("SameNameAssumed", engine, &result, true);
        let result = check_counter(
            engine,
            "SameNameParameter",
            r"Fair(m) == \A k \in {m} : WF_v(Go /\ k = m)",
            "LET RECURSIVE m(_) m(p) == IF p = 0 THEN Fair(0) ELSE m(p - 1) IN m(1)",
            "<>(x = 3)",
        );
        assert_verdict("SameNameParameter", engine, &result, true);
        let result = check_counter(
            engine,
            "SameNameInstance",
            "Count(i) == LET RECURSIVE k(_) \
                 k(m) == IF m = 0 THEN WF_v(Go /\\ i = i) ELSE k(m - 1) IN k(1)\n\
                 Each(k) == \\A m \\in I(k)!Nodes(0) : Count(1)\n\
                 Same(m) == Each(m)",
            "Same(1)",
            "<>(x = 3)",
        );
        assert_verdict("SameNameInstance", engine, &result, true);
    }
    let engine = LivenessEngine::Tableau;
    for (name, base, holds) in [
        ("SameNameHolds", "<>(x = 3)", true),
        ("SameNameFails", "<>(x = 4)", false),
    ] {
        let result = check_counter(engine, name, &definitions(base), "WF_v(Go)", "M2(1)");
        assert_verdict(name, engine, &result, holds);
    }
}

/// An assumption that cannot be applied stops a run that checks a liveness property, with
/// an error that names it, and not one that checks only safety properties, as in TLC.
#[test]
fn an_assumption_is_translated_only_when_a_liveness_property_is_checked() {
    let constant = "must be constant, and it depends on the state variable `x`";
    for engine in ENGINES {
        for (name, conjunct, shown, reason) in [
            (
                "StateDomain",
                r"(\A i \in 0..x : <>(x = 1))",
                r"\A i \in 0..x: <>(x = 1)",
                constant,
            ),
            (
                "StateFairness",
                r"(\A i \in 0..x : WF_v(Next) \/ <>(x = 1))",
                r"\A i \in 0..x: ",
                constant,
            ),
            (
                "RunDependent",
                "[](TLCGet(\"level\") < 100)",
                "[](TLCGet(\"level\") < 100)",
                "depends on the run",
            ),
        ] {
            let module = recursive_module(name, &format!("WF_v(Next) /\\ {conjunct}"))
                .replace("EXTENDS Naturals", "EXTENDS Naturals, TLC")
                .replace("Done ==", "Safe == [](x < 5)\nDone ==");
            let cfg = |property: &str| {
                format!("SPECIFICATION Spec\nPROPERTY {property}\nCHECK_DEADLOCK FALSE\n")
            };
            let result = check_with(engine, name, &module, Some(&cfg("Safe")));
            assert!(matches!(result, CheckResult::Ok(_)), "{name}: {result:?}");
            match check_with(engine, name, &module, Some(&cfg("Done"))) {
                CheckResult::PrepareError(PrepareSpecError::LivenessProperty(message)) => {
                    assert!(
                        message.contains(shown) && message.contains(reason),
                        "{name}, {engine:?}: {message}"
                    );
                }
                other => panic!("{name}, {engine:?}: {other:?}"),
            }
        }
    }
}

/// A `LAMBDA` parameter keeps its value in the arguments of an instance's operator under
/// the binders of the operators it is passed to, and a function argument in a temporal
/// formula reads the name of its parameter outside the call.
#[test]
fn an_argument_of_a_temporal_operator_keeps_its_names_under_other_binders() {
    let definitions = r"Two(P(_)) == LET h(k) == P(1) IN h(0)
Pair(z, P(_)) == \A a \in {z} : P(a) /\ (LET b(k) == P(a) IN b(0))
Sum(f) == <>(f[1] + f[2] = x)
Outer(f) == Sum([i \in 1..2 |-> f[i] + 1])
Reaches(k) == LET f[n \in 0..k] == IF n = 0 THEN 1 ELSE f[n - 1] + 1 IN
              LET G(n) == <>(x = f[n]) IN G(k)";
    for engine in ENGINES {
        for (name, property, holds) in [
            (
                "NestedLambda",
                r"Two(LAMBDA c : Two(LAMBDA d : I(0)!Ev(d)))",
                true,
            ),
            (
                "NestedLambdaBound",
                r"Pair(1, LAMBDA a : Pair(a, LAMBDA b : I(b)!Ev(a)))",
                true,
            ),
            ("FunctionArgument", r"Outer([i \in 1..2 |-> 0])", true),
            ("FunctionArgumentFails", r"Outer([i \in 1..2 |-> 1])", false),
            ("RecursiveFunction", "Reaches(2)", true),
            ("RecursiveFunctionFails", "Reaches(3)", false),
        ] {
            let result = check_counter(engine, name, definitions, "WF_v(Go)", property);
            assert_verdict(name, engine, &result, holds);
        }
    }
}
