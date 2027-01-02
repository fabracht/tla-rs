//! What the walker and the evaluator work out about the parts of an action, an invariant or a
//! property, kept for one model-checking run.
//!
//! Walking `Next` replaces the parameters of each operator it calls by the arguments, the
//! names of each `LET` by their definitions, and asks of every part whether it primes a
//! variable. None of this depends on the state, so it is worked out once for each part and
//! the definitions in scope there. The copies of the body of a `\A`, one for each element of its
//! set, are those of the first set that is not empty, and the walker asks whether it has that one.
//!
//! Parts are identified by address, as in [`super::constant_expressions`]: those the run
//! starts with, which it borrows, and those made for it, which are kept here until it ends.
//! No other expression can have the address of one, and an expression that is made anew for a
//! state is not known here. What is made is limited to [`KEPT_NODES`], the copies of the bodies of
//! `\A` and those of properties to [`COPIED_NODES`] each; beyond them the walker works as it does without this.

use std::cell::{Cell, OnceCell, RefCell};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::hash::BuildHasherDefault;
use std::rc::Rc;
use std::sync::Arc;

use super::Definitions;
use super::ast_utils::{expr_references, visit_subexpressions};
use super::constant_expressions::{AddressHasher, address, know_expressions, members_with};
use crate::ast::{Expr, Value};

/// How many nodes the expressions made for a run may have together, a definition in a scope
/// counted as one.
const KEPT_NODES: usize = 1 << 20;

/// How many more nodes the copies of properties, one for each element they are quantified over,
/// may have together with what is made from them, and how many those of the bodies of `\A` in an
/// action, each member of its set counted as one. They have their own limits so that they leave
/// the room of `Next` to it.
const COPIED_NODES: usize = KEPT_NODES / 4;

/// How many parts the elements of the set of a `\A` may have for each node of the copies of its
/// body. Comparing more of them, to learn that a set is the one the copies are for, costs more
/// than making the copies again.
const PARTS_PER_NODE: usize = 4;

/// Where an expression that lives as long as the run comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Origin {
    /// The spec has it as it is.
    Written,
    /// The walker made it from a part of the spec.
    Walked,
    /// It is a copy of the body of a `\A` in an action for one element, or made from one.
    Element,
    /// It is a copy of a property for one element, or made from one. There can be thousands, so
    /// the values of its constant expressions are not kept.
    Copied,
}

/// A disjunct and the action its successors are attributed to.
pub(super) struct NamedDisjunct {
    pub(super) disjunct: Expr,
    pub(super) label: Option<Arc<str>>,
    /// Whether it is a part as it is written, with no parameter replaced in it.
    pub(super) is_as_written: bool,
}

/// What stands for a part of an action where it is walked.
#[derive(Clone)]
pub(super) enum Expansion {
    Body(Rc<Expr>),
    Conjuncts(Rc<[Expr]>),
    /// The body of a `\A` for each element of the set, which is the first one it was walked with
    /// that is not empty.
    Elements(Rc<BTreeSet<Value>>, Rc<[Expr]>),
    Disjuncts(Rc<[NamedDisjunct]>),
    Scope(Rc<Definitions>),
}

/// What is known of a part of an action in the scope of some definitions.
pub(super) struct Part {
    origin: Origin,
    primes: Cell<Option<bool>>,
    has_prime: Cell<Option<bool>>,
    reaches_primed: RefCell<Vec<(Arc<str>, bool)>>,
    expansion: OnceCell<Option<Expansion>>,
    mentioned: RefCell<Vec<(Arc<str>, bool)>>,
    read_variables: OnceCell<Vec<Arc<str>>>,
}

impl Part {
    fn new(origin: Origin) -> Self {
        Self {
            origin,
            primes: Cell::default(),
            has_prime: Cell::default(),
            reaches_primed: RefCell::default(),
            expansion: OnceCell::new(),
            mentioned: RefCell::default(),
            read_variables: OnceCell::new(),
        }
    }

    /// Whether the part primes a variable, which `search` tells the first time.
    pub(super) fn primes(&self, search: impl FnOnce() -> bool) -> bool {
        let primes = self.primes.get().unwrap_or_else(search);
        self.primes.set(Some(primes));
        primes
    }

    /// Whether a prime is written in the part or in an operator of an instance that it calls,
    /// which `search` tells the first time.
    pub(super) fn has_prime(&self, search: impl FnOnce() -> bool) -> bool {
        let has_prime = self.has_prime.get().unwrap_or_else(search);
        self.has_prime.set(Some(has_prime));
        has_prime
    }

    /// Whether `name`, bound around the part, reaches what a step may prime in it, which
    /// `search` tells the first time.
    pub(super) fn reaches_primed(&self, name: &Arc<str>, search: impl FnOnce() -> bool) -> bool {
        answer_for(&self.reaches_primed, name, search)
    }

    /// The variables the part reads, which `search` finds the first time.
    pub(super) fn read_variables(&self, search: impl FnOnce() -> Vec<Arc<str>>) -> &[Arc<str>] {
        self.read_variables.get_or_init(search)
    }

    /// Whether one of `args`, the arguments of the call the part is, mentions `name`.
    pub(super) fn mentions(&self, name: &Arc<str>, args: &[Expr]) -> bool {
        answer_for(&self.mentioned, name, || {
            args.iter().any(|arg| expr_references(arg, name))
        })
    }

    /// The expansion of the part, made by `expand` the first time, or `None` when that gives
    /// none or there is no room for it.
    pub(super) fn expansion(
        &self,
        expand: impl FnOnce() -> Option<Expansion>,
    ) -> Option<Expansion> {
        let keep = |expansion: &Expansion| keep(expansion, self.origin);
        self.expansion.get_or_init(|| expand().filter(keep)).clone()
    }
}

/// The answer known for `name`, or that of `search`, which is then known.
fn answer_for(
    known: &RefCell<Vec<(Arc<str>, bool)>>,
    name: &Arc<str>,
    search: impl FnOnce() -> bool,
) -> bool {
    let answer = known
        .borrow()
        .iter()
        .find_map(|(known, answer)| (known == name).then_some(*answer));
    answer.unwrap_or_else(|| {
        let answer = search();
        known.borrow_mut().push((name.clone(), answer));
        answer
    })
}

type Addresses = HashSet<usize, BuildHasherDefault<AddressHasher>>;

/// Where each node of the run comes from, by address.
pub(super) type Nodes = HashMap<usize, Origin, BuildHasherDefault<AddressHasher>>;

struct Kept {
    nodes: Nodes,
    definitions: Addresses,
    parts: HashMap<(usize, usize), Rc<Part>, BuildHasherDefault<AddressHasher>>,
    made: Vec<Expansion>,
    /// The definitions with those of an instance, by the address of the first and the
    /// instance.
    with_instances: HashMap<(usize, Arc<str>), Rc<Definitions>, BuildHasherDefault<AddressHasher>>,
    room: usize,
    room_for_elements: usize,
    room_for_copies: usize,
}

thread_local! {
    static KEPT: RefCell<Option<Kept>> = const { RefCell::new(None) };
}

/// Keeps what is worked out for a run until dropped, then restores that of an enclosing run.
pub(super) struct Expansions {
    enclosing: Option<Kept>,
}

impl Expansions {
    /// Starts a run in which the expressions at `nodes` and `definitions` live.
    pub(super) fn start(nodes: Nodes, definitions: &Definitions) -> Self {
        let kept = Kept {
            nodes,
            definitions: std::iter::once(std::ptr::from_ref(definitions) as usize).collect(),
            parts: HashMap::default(),
            made: Vec::new(),
            with_instances: HashMap::default(),
            room: KEPT_NODES,
            room_for_elements: COPIED_NODES,
            room_for_copies: COPIED_NODES,
        };
        Self {
            enclosing: KEPT.replace(Some(kept)),
        }
    }
}

impl Drop for Expansions {
    fn drop(&mut self) {
        KEPT.set(self.enclosing.take());
    }
}

/// Ends the run in progress, whose expressions are no longer known to live.
pub(super) fn forget_expansions() {
    KEPT.set(None);
}

/// What is known of `node` in the scope of `defs`, or `None` when one of them is not known
/// to live as long as the run.
pub(super) fn part_of(node: &Expr, defs: &Definitions) -> Option<Rc<Part>> {
    KEPT.with_borrow_mut(|kept| {
        let kept = kept.as_mut()?;
        let key = (address(node), std::ptr::from_ref(defs) as usize);
        if let Some(part) = kept.parts.get(&key) {
            return Some(part.clone());
        }
        let origin = *kept.nodes.get(&key.0)?;
        if !kept.definitions.contains(&key.1) {
            return None;
        }
        let part = Rc::new(Part::new(origin));
        kept.parts.insert(key, part.clone());
        Some(part)
    })
}

/// `defs` with the definitions of the resolved instance `alias`, made by `merge` the first
/// time.
pub(super) fn with_resolved_instance(
    defs: &Definitions,
    alias: &Arc<str>,
    merge: impl FnOnce() -> Definitions,
) -> Rc<Definitions> {
    let key = (std::ptr::from_ref(defs) as usize, alias.clone());
    let known = KEPT.with_borrow(|kept| kept.as_ref()?.with_instances.get(&key).cloned());
    known.unwrap_or_else(|| {
        let merged = Rc::new(merge());
        KEPT.with_borrow_mut(|kept| {
            if let Some(kept) = kept
                && kept.definitions.contains(&key.0)
                && let Some(room) = kept.room.checked_sub(merged.len())
            {
                kept.room = room;
                kept.definitions.insert(Rc::as_ptr(&merged) as usize);
                kept.with_instances.insert(key, merged.clone());
            }
        });
        merged
    })
}

/// `expr`, made to be evaluated many times in the run in progress, which keeps it until it
/// ends and knows its parts when there is room for them.
pub(crate) fn kept_for_run(expr: Expr, origin: Origin) -> Rc<Expr> {
    let kept = Rc::new(expr);
    keep_expressions(&Expansion::Body(kept.clone()), &[(&kept, origin)], origin);
    kept
}

/// Keeps `expansion`, of a part that comes from `origin`, until the run ends and makes its
/// expressions known; whether there was room for it.
fn keep(expansion: &Expansion, origin: Origin) -> bool {
    let made = match (origin, expansion) {
        (Origin::Copied, _) => Origin::Copied,
        (Origin::Element, _) | (_, Expansion::Elements(..)) => Origin::Element,
        (Origin::Written | Origin::Walked, _) => Origin::Walked,
    };
    let expressions: Vec<(&Expr, Origin)> = match expansion {
        Expansion::Body(body) => vec![(body, made)],
        Expansion::Conjuncts(conjuncts) | Expansion::Elements(_, conjuncts) => {
            conjuncts.iter().map(|part| (part, made)).collect()
        }
        Expansion::Disjuncts(disjuncts) => disjuncts
            .iter()
            .map(|named| {
                let origin = if named.is_as_written { origin } else { made };
                (&named.disjunct, origin)
            })
            .collect(),
        Expansion::Scope(_) => Vec::new(),
    };
    keep_expressions(expansion, &expressions, made)
}

/// Keeps `expansion`, which has `expressions`, in the room of what is `made`.
fn keep_expressions(expansion: &Expansion, expressions: &[(&Expr, Origin)], made: Origin) -> bool {
    let nodes = RefCell::new(Vec::new());
    let note = |&(expr, origin): &(&Expr, Origin)| {
        visit_subexpressions(expr, &|part| {
            nodes.borrow_mut().push((address(part), origin));
            nodes.borrow().len() > KEPT_NODES
        });
    };
    expressions.iter().for_each(note);
    let nodes = nodes.into_inner();
    let size = match expansion {
        Expansion::Scope(definitions) => definitions.len(),
        Expansion::Elements(elements, _) => {
            let most = nodes.len().saturating_mul(PARTS_PER_NODE);
            let Some(members) = members_with(0, elements.iter(), most) else {
                return false;
            };
            nodes.len() + members
        }
        Expansion::Body(_) | Expansion::Conjuncts(_) | Expansion::Disjuncts(_) => nodes.len(),
    };
    let is_kept = KEPT.with_borrow_mut(|kept| {
        let Some(kept) = kept.as_mut() else {
            return false;
        };
        let room = match made {
            Origin::Copied => &mut kept.room_for_copies,
            Origin::Element => &mut kept.room_for_elements,
            Origin::Written | Origin::Walked => &mut kept.room,
        };
        let Some(left) = room.checked_sub(size + 1) else {
            return false;
        };
        *room = left;
        kept.nodes.extend(nodes);
        if let Expansion::Scope(definitions) = expansion {
            kept.definitions.insert(Rc::as_ptr(definitions) as usize);
        }
        kept.made.push(expansion.clone());
        true
    });
    if is_kept {
        let keep_values = expressions
            .iter()
            .filter(|(_, origin)| *origin != Origin::Copied);
        know_expressions(keep_values.copied());
    }
    is_kept
}

#[cfg(test)]
mod tests {
    use super::super::constant_expressions::keep_constant_expressions;
    use super::*;

    fn body(name: &str) -> Expansion {
        Expansion::Body(Rc::new(Expr::Not(Box::new(Expr::Var(name.into())))))
    }

    fn body_of(part: &Part, name: &str) -> Option<Rc<Expr>> {
        match part.expansion(|| Some(body(name))) {
            Some(Expansion::Body(body)) => Some(body),
            _ => None,
        }
    }

    #[test]
    fn an_expansion_is_made_once_and_its_parts_are_known() {
        let (next, defs) = (Expr::Var("Next".into()), Definitions::new());
        let _run = keep_constant_expressions([&next], &defs);
        let first = body_of(&part_of(&next, &defs).unwrap(), "x").unwrap();
        let second = body_of(&part_of(&next, &defs).unwrap(), "y").unwrap();
        assert!(Rc::ptr_eq(&first, &second));
        assert!(part_of(&first, &defs).is_some());
        let Expr::Not(inner) = first.as_ref() else {
            panic!("{first:?}");
        };
        assert!(part_of(inner, &defs).is_some());
    }

    #[test]
    fn a_disjunct_is_made_only_where_it_is_not_as_the_spec_has_it() {
        let (next, defs) = (Expr::Var("Next".into()), Definitions::new());
        let _run = keep_constant_expressions([&next], &defs);
        let disjuncts = |part: &Part| {
            let named = |is_as_written| NamedDisjunct {
                disjunct: Expr::Var("x".into()),
                label: None,
                is_as_written,
            };
            let expand = || Some(Expansion::Disjuncts([named(true), named(false)].into()));
            match part.expansion(expand) {
                Some(Expansion::Disjuncts(disjuncts)) => disjuncts,
                _ => panic!("no room"),
            }
        };
        let part = |expr: &Expr| part_of(expr, &defs).unwrap();
        let of_spec = disjuncts(&part(&next));
        let made = |disjuncts: &[NamedDisjunct]| {
            let parts = disjuncts.iter().map(|named| part(&named.disjunct).origin);
            parts.collect::<Vec<_>>()
        };
        assert_eq!(made(&of_spec), [Origin::Written, Origin::Walked]);
        assert_eq!(
            made(&disjuncts(&part(&of_spec[1].disjunct))),
            [Origin::Walked; 2]
        );
    }

    #[test]
    fn what_does_not_live_as_long_as_the_run_is_not_known() {
        let (next, defs) = (Expr::Var("Next".into()), Definitions::new());
        assert!(part_of(&next, &defs).is_none());
        let run = keep_constant_expressions([&next], &defs);
        assert!(part_of(&next.clone(), &defs).is_none());
        assert!(part_of(&next, &defs.clone()).is_none());
        {
            let _nested = keep_constant_expressions([], &defs);
            assert!(part_of(&next, &defs).is_none());
        }
        assert!(part_of(&next, &defs).is_some());
        drop(run);
        assert!(part_of(&next, &defs).is_none());
    }

    #[test]
    fn a_part_is_known_apart_in_each_scope() {
        let (next, defs) = (Expr::Var("Next".into()), Definitions::new());
        let _run = keep_constant_expressions([&next], &defs);
        let merged = with_resolved_instance(&defs, &"I".into(), Definitions::new);
        let again = with_resolved_instance(&defs, &"I".into(), Definitions::new);
        assert!(Rc::ptr_eq(&merged, &again));
        assert!(part_of(&next, &defs).unwrap().primes(|| true));
        assert!(!part_of(&next, &merged).unwrap().primes(|| false));
        assert!(part_of(&next, &defs).unwrap().primes(|| false));
    }

    #[test]
    fn what_is_kept_for_a_run_is_known_until_it_ends() {
        let defs = Definitions::new();
        let run = keep_constant_expressions([], &defs);
        let kept = kept_for_run(Expr::Not(Box::new(Expr::Var("x".into()))), Origin::Written);
        let Expr::Not(inner) = kept.as_ref() else {
            panic!("{kept:?}");
        };
        assert!(part_of(&kept, &defs).unwrap().has_prime(|| true));
        assert!(part_of(&kept, &defs).unwrap().has_prime(|| false));
        assert!(!part_of(inner, &defs).unwrap().has_prime(|| false));
        drop(run);
        assert!(part_of(&kept, &defs).is_none());
    }

    #[test]
    fn copies_of_a_property_leave_the_room_of_next_to_it() {
        let (next, defs) = (Expr::Var("Next".into()), Definitions::new());
        let _run = keep_constant_expressions([&next], &defs);
        let numbers = |many| Expr::TupleLit(vec![Expr::Lit(Value::Int(1)); many]);
        let too_long = kept_for_run(numbers(COPIED_NODES), Origin::Copied);
        assert!(part_of(&too_long, &defs).is_none());
        let long = kept_for_run(numbers(COPIED_NODES - 4), Origin::Copied);
        let of_copy = part_of(&long, &defs).unwrap();
        assert!(body_of(&of_copy, "x").is_none());
        let room = KEPT.with_borrow(|kept| kept.as_ref().unwrap().room);
        assert_eq!(room, KEPT_NODES);
        assert!(body_of(&part_of(&next, &defs).unwrap(), "x").is_some());
    }

    /// The elements `elements` with a copy of `many` names for each.
    fn copies(elements: impl IntoIterator<Item = Value>, many: usize) -> Expansion {
        let elements: BTreeSet<Value> = elements.into_iter().collect();
        let copy = Expr::TupleLit(vec![Expr::Var("x".into()); many]);
        let copies = vec![copy; elements.len()];
        Expansion::Elements(Rc::new(elements), copies.into())
    }

    #[test]
    fn the_copies_for_a_universal_condition_leave_the_room_of_next_to_it() {
        let (next, defs) = (Expr::Var("Next".into()), Definitions::new());
        let _run = keep_constant_expressions([&next], &defs);
        let part = part_of(&next, &defs).unwrap();
        let Some(Expansion::Elements(_, kept)) =
            part.expansion(|| Some(copies((0..100).map(Value::Int), 9)))
        else {
            panic!("no room");
        };
        let of_copy = part_of(&kept[0], &defs).unwrap();
        assert!(body_of(&of_copy, "x").is_some());
        let rooms = KEPT.with_borrow(|kept| {
            let kept = kept.as_ref().unwrap();
            (kept.room, kept.room_for_elements)
        });
        assert_eq!(rooms, (KEPT_NODES, COPIED_NODES - 1101 - 3));
    }

    #[test]
    fn copies_for_elements_that_are_long_to_compare_are_not_kept() {
        let (next, other) = (Expr::Var("Next".into()), Expr::Var("Other".into()));
        let defs = Definitions::new();
        let _run = keep_constant_expressions([&next, &other], &defs);
        let keeps = |expr: &Expr, size: i64| {
            let member = Value::set((0..size).map(Value::Int).collect());
            let part = part_of(expr, &defs).unwrap();
            part.expansion(|| Some(copies([member], 9))).is_some()
        };
        assert!(keeps(&next, 39));
        assert!(!keeps(&other, 40));
    }

    #[test]
    fn what_there_is_no_room_for_is_not_kept() {
        let (next, defs) = (Expr::Var("Next".into()), Definitions::new());
        let _run = keep_constant_expressions([&next], &defs);
        KEPT.with_borrow_mut(|kept| kept.as_mut().unwrap().room = 2);
        assert!(body_of(&part_of(&next, &defs).unwrap(), "x").is_none());
    }
}
