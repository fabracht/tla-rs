//! Counts of the work of a run, by which tests tell that something is done once for the run and
//! not for each state.

use std::cell::Cell;
use std::sync::atomic::{AtomicUsize, Ordering};

/// What is counted.
#[derive(Clone, Copy)]
pub(crate) enum Work {
    /// An expression is evaluated.
    Evaluation,
    /// A node of an expression is copied with names replaced in it.
    Substitution,
    /// All definitions are copied to add those of an instance.
    Scope,
}

thread_local! {
    static DONE: [Cell<usize>; 3] = const { [const { Cell::new(0) }; 3] };
}

pub(crate) fn count(work: Work) {
    DONE.with(|done| {
        let done = &done[work as usize];
        done.set(done.get() + 1);
    });
}

/// How much of `work` a check of the module `Spec` of `source` with `N` does, and the states it
/// finds.
fn done_by(source: &str, n: i64, work: Work) -> (usize, usize) {
    use crate::ast::Value;
    use crate::checker::{CheckResult, check};
    static CHECKS: AtomicUsize = AtomicUsize::new(0);
    let (process, check_number) = (std::process::id(), CHECKS.fetch_add(1, Ordering::Relaxed));
    let folder = std::env::temp_dir().join(format!("tla_work_{process}_{check_number}"));
    std::fs::create_dir_all(&folder).unwrap();
    let path = folder.join("Spec.tla");
    std::fs::write(&path, source).unwrap();
    let constants = [("N".into(), Value::Int(n))];
    let mut prepared = crate::load::prepare_from_path(&path, None, &constants).unwrap();
    prepared.checker_config.allow_deadlock = true;
    prepared.checker_config.max_depth = None;
    let done = || DONE.with(|done| done[work as usize].get());
    let before = done();
    let result = check(&prepared.spec, &prepared.domains, &prepared.checker_config);
    let _ = std::fs::remove_dir_all(&folder);
    match result {
        CheckResult::Ok(stats) => (done() - before, stats.states_explored),
        other => panic!("{other:?}"),
    }
}

/// The parameters of operators and the names of a `LET` are replaced in an action once for the
/// run, not at each step (#677).
#[test]
fn a_step_does_not_copy_its_action() {
    let source = r"---- MODULE Spec ----
EXTENDS Integers
CONSTANT N
VARIABLES x, y
Move(k, v) == LET w == v + k IN /\ x' = w /\ \A i \in 1..3 : i < 9 /\ y' = (w + k) % 3
Next == x < N /\ \E k \in 1..2 : Move(k, x)
Init == x = 0 /\ y = 0
====";
    let (few, few_states) = done_by(source, 20, Work::Substitution);
    let (many, many_states) = done_by(source, 400, Work::Substitution);
    assert!(many_states > 15 * few_states, "{few_states} {many_states}");
    assert!(
        many < 2 * few,
        "{few} for {few_states}, {many} for {many_states}"
    );
}

/// The definitions in scope in an operator of an instance are put together once for the run (#82).
#[test]
fn a_step_of_an_instance_does_not_copy_the_definitions() {
    let source = r"---- MODULE Spec ----
EXTENDS Integers
CONSTANT N
VARIABLE x
---- MODULE Inner ----
EXTENDS Integers
VARIABLE v
Step(k) == v' = v + k
====
I == INSTANCE Inner WITH v <- x
Init == x = 0
Next == x < N /\ I!Step(1)
====";
    let (few, few_states) = done_by(source, 20, Work::Scope);
    let (many, many_states) = done_by(source, 400, Work::Scope);
    assert!(many_states > 15 * few_states, "{few_states} {many_states}");
    assert!(few > 0);
    assert_eq!(few, many);
}

/// Whether `a` is in a union that is the same for the run is found once for each value of `a`, not
/// for each state (#704).
#[test]
fn a_membership_is_found_once_for_each_value() {
    let source = r"---- MODULE Spec ----
EXTENDS Integers
CONSTANT N
VARIABLES a, b, c
D == {n \in 0..60 : n % 2 = 0} \cup 0..60
Init == a \in 0..N /\ b \in 0..N /\ c \in 0..N
Next == UNCHANGED <<a, b, c>>
Inv == a \in D /\ b \in D /\ c \in D
====";
    let (evaluations, states) = done_by(source, 14, Work::Evaluation);
    assert_eq!(states, 15 * 15 * 15);
    assert!(evaluations < 6 * states, "{evaluations} for {states}");
}

/// A `\A` whose set holds sets that are not listed has the elements of each state, and a
/// comparison with those of another state is no error.
#[test]
fn a_set_of_unlisted_sets_is_not_taken_for_that_of_another_state() {
    let source = r"---- MODULE Spec ----
EXTENDS Integers
CONSTANT N
VARIABLE x
Init == x = 0
Next == \A S \in {{n \in Nat : n > x}} : x' = IF N \in S THEN x + 1 ELSE x
====";
    assert_eq!(done_by(source, 2, Work::Scope).1, 3);
}

/// An empty set of a `\A` does not take the place of the first one with elements.
#[test]
fn the_elements_of_a_set_that_was_empty_are_put_in_place_once() {
    let source = r"---- MODULE Spec ----
EXTENDS Integers
CONSTANT N
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == /\ x < N
        /\ x' = x + 1
        /\ \A i \in (IF x = 0 THEN {} ELSE 1..5) : i < 9 /\ y' = y
        /\ y' = y
====";
    let (few, _) = done_by(source, 20, Work::Substitution);
    let (many, _) = done_by(source, 400, Work::Substitution);
    assert!(few > 0 && many < 2 * few, "{few} {many}");
}
