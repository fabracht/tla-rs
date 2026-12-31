//! Conditions a run asks of many states, such as its invariants, which mostly have the values
//! they were asked with before.
//!
//! A condition is kept as a tree: a conjunction is halved, an implication has its two sides, and
//! a `\A` its set and its body. Each part remembers its value for what it reads, which is an
//! entry `f[i]` where that is all it reads of `f`: in `\A i \in P : pc[i] = "w" => num[i] > 0` a
//! step of one process leaves what the body reads for the others as it was. A part that has other
//! values each time it is asked, as the whole condition mostly does, stops remembering, and its
//! parts are asked.

use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::sync::Arc;

use crate::ast::{Env, Expr, Value};
use crate::eval::{
    Definitions, Origin, calls_itself, depends_on_path, eval, evaluation_is_observable,
    expr_references, for_each_part, held_value, know_expressions, let_instance_reads, members_with,
    references_state,
};
use crate::shared_values::{KnownValues, combined_hash};
use crate::substitution::{is_free_of_let_instances, substitute_expr};

/// How many values are remembered for one part.
const REMEMBERED_BY_PART: usize = 1 << 16;

/// How many members the values remembered for all the parts of one [`Conditions`] have together
/// with what they were found for, which can be of a state that is kept nowhere else.
const REMEMBERED_MEMBERS: usize = 1 << 21;

/// How many times a part is asked before it has to know the value half of the times.
const TRIED: usize = 1 << 12;

/// How many parts a condition is split into, after which each is kept whole.
const PARTS: usize = 1 << 10;

/// The most a part may read to be remembered.
const MOST_READ: usize = 16;

/// What a run knows of its conditions.
pub(crate) struct Conditions<'a> {
    vars: &'a [Arc<str>],
    defs: &'a Definitions,
    room: Cell<usize>,
}

pub(crate) struct Condition {
    shape: Shape,
    /// The names, variables and entries its value depends on, `None` when they are too many.
    reads: Option<Vec<Expr>>,
    known: RefCell<Known>,
}

enum Shape {
    /// Evaluated as it is. Its address identifies it for the values of constants.
    Whole(Rc<Expr>),
    All(Box<Condition>, Box<Condition>),
    Implies(Box<Condition>, Box<Condition>),
    Forall(Arc<str>, Box<Condition>, Box<Condition>),
    /// The second, where the first, which it uses, has a value.
    Given(Box<Condition>, Box<Condition>),
}

/// The values of a condition for the values of what it reads.
#[derive(Default)]
struct Known {
    values: KnownValues,
    members: usize,
    asked: usize,
    found: usize,
    /// The most room that was left when a value did not fit, so that others are not counted
    /// in the same room, which takes as long as the room is large.
    refused: Option<usize>,
}

impl Known {
    fn is_worth_asking(&self) -> bool {
        self.asked < TRIED || self.found * 2 >= self.asked
    }
}

enum Found {
    Value(Value),
    Hash(u64),
}

impl Condition {
    fn new(shape: Shape, reads: Vec<Expr>) -> Self {
        Self {
            shape,
            reads: (reads.len() <= MOST_READ).then_some(reads),
            known: RefCell::default(),
        }
    }
}

impl<'a> Conditions<'a> {
    pub(crate) fn new(vars: &'a [Arc<str>], defs: &'a Definitions) -> Self {
        Self {
            vars,
            defs,
            room: Cell::new(REMEMBERED_MEMBERS),
        }
    }

    /// The condition `expr`, or `None` when its evaluation can be observed or depends on more
    /// than the state.
    pub(crate) fn condition(&self, expr: &Expr) -> Option<Condition> {
        (!evaluation_is_observable(expr, self.defs) && !depends_on_path(expr, self.defs))
            .then(|| self.split(expr, &mut Vec::new(), &mut { PARTS }))
    }

    fn split(&self, expr: &Expr, bound: &mut Vec<Arc<str>>, room: &mut usize) -> Condition {
        *room = room.saturating_sub(1);
        if *room == 0 {
            return self.whole(expr, bound);
        }
        match expr {
            Expr::And(..) => {
                let mut conjuncts = Vec::new();
                conjuncts_of(expr, &mut conjuncts);
                self.all(&conjuncts, bound, room)
            }
            Expr::Implies(left, right) => {
                let guard = self.split(left, bound, room);
                let rest = self.split(right, bound, room);
                let shape = Shape::Implies(Box::new(guard), Box::new(rest));
                self.part(expr, shape, bound)
            }
            Expr::Forall(name, domain, body) if !bound.contains(name) => {
                let domain = self.whole(domain, bound);
                bound.push(name.clone());
                let body = self.split(body, bound, room);
                bound.pop();
                let shape = Shape::Forall(name.clone(), Box::new(domain), Box::new(body));
                self.part(expr, shape, bound)
            }
            Expr::Var(name) if !bound.contains(name) && !self.vars.contains(name) => {
                match self.defs.get(name) {
                    Some((params, body)) if params.is_empty() => self.split(body, bound, room),
                    _ => self.whole(expr, bound),
                }
            }
            Expr::Let(name, binding, body)
                if self.is_plain(binding, bound)
                    && is_free_of_let_instances(
                        std::slice::from_ref(name),
                        body,
                        std::slice::from_ref(binding),
                    ) =>
            {
                let body = substitute_expr(body, &[(name.clone(), (**binding).clone())]);
                let body = self.split(&body, bound, room);
                match self.is_entry(binding, bound, &[]) {
                    true => {
                        let binding = self.whole(binding, bound);
                        self.part(expr, Shape::Given(Box::new(binding), Box::new(body)), bound)
                    }
                    false => body,
                }
            }
            Expr::FnCall(name, args) => match self.applied(name, args) {
                Some(body) => self.split(&body, bound, room),
                None => self.whole(expr, bound),
            },
            _ => self.whole(expr, bound),
        }
    }

    /// The conjunction of `conjuncts`, of which there is one at least.
    fn all(&self, conjuncts: &[&Expr], bound: &mut Vec<Arc<str>>, room: &mut usize) -> Condition {
        if let [conjunct] = conjuncts {
            return self.split(conjunct, bound, room);
        }
        let reads = self.reads_of(conjuncts, bound);
        let (first, second) = conjuncts.split_at(conjuncts.len() / 2);
        let first = self.all(first, bound, room);
        let second = self.all(second, bound, room);
        Condition::new(Shape::All(Box::new(first), Box::new(second)), reads)
    }

    /// The body of the operator `name` with `args` in place of its parameters. Only names and
    /// literals are, so that nothing is evaluated more often than by the call.
    fn applied(&self, name: &Arc<str>, args: &[Expr]) -> Option<Expr> {
        let (params, body) = self.defs.get(name)?;
        let are_plain = args.iter().all(|arg| match arg {
            Expr::Lit(_) => true,
            Expr::Var(name) => !self.defs.contains_key(name),
            _ => false,
        });
        if !are_plain
            || params.len() != args.len()
            || calls_itself(name, body, self.defs)
            || !is_free_of_let_instances(params, body, args)
        {
            return None;
        }
        let arguments: Vec<_> = params.iter().cloned().zip(args.iter().cloned()).collect();
        Some(substitute_expr(body, &arguments))
    }

    /// Whether `expr` can take the place of a name without being evaluated at any cost.
    fn is_plain(&self, expr: &Expr, bound: &[Arc<str>]) -> bool {
        match expr {
            Expr::Lit(_) => true,
            Expr::Var(name) if bound.contains(name) => true,
            _ => self.is_entry(expr, bound, &[]),
        }
    }

    fn whole(&self, expr: &Expr, bound: &[Arc<str>]) -> Condition {
        let kept = Rc::new(expr.clone());
        know_expressions([(kept.as_ref(), Origin::Written)]);
        self.part(expr, Shape::Whole(kept), bound)
    }

    fn part(&self, expr: &Expr, shape: Shape, bound: &[Arc<str>]) -> Condition {
        Condition::new(shape, self.reads_of(&[expr], bound))
    }

    /// What the values of `exprs` depend on, where the names `bound` are bound around them.
    fn reads_of(&self, exprs: &[&Expr], bound: &[Arc<str>]) -> Vec<Expr> {
        let mut reads = Vec::new();
        for expr in exprs {
            self.find_reads(expr, bound, &mut Vec::new(), &mut reads);
        }
        without_entries_of_whole(reads)
    }

    /// Adds what the value of `expr` depends on to `reads`: names of `bound`, variables and
    /// entries of these. `inner` are the names bound in `expr` itself.
    fn find_reads(
        &self,
        expr: &Expr,
        bound: &[Arc<str>],
        inner: &mut Vec<Arc<str>>,
        reads: &mut Vec<Expr>,
    ) {
        match expr {
            Expr::FnApp(..) | Expr::RecordAccess(..) if self.is_entry(expr, bound, inner) => {
                add(reads, expr);
            }
            Expr::Var(name) if inner.contains(name) => {}
            Expr::Var(name) if bound.contains(name) || self.vars.contains(name) => {
                add(reads, expr);
            }
            Expr::And(..)
            | Expr::Or(..)
            | Expr::Not(_)
            | Expr::Implies(..)
            | Expr::Equiv(..)
            | Expr::Eq(..)
            | Expr::Neq(..)
            | Expr::In(..)
            | Expr::NotIn(..)
            | Expr::Add(..)
            | Expr::Sub(..)
            | Expr::Mul(..)
            | Expr::Lt(..)
            | Expr::Le(..)
            | Expr::Gt(..)
            | Expr::Ge(..)
            | Expr::SetEnum(_)
            | Expr::SetRange(..)
            | Expr::Union(..)
            | Expr::Intersect(..)
            | Expr::SetMinus(..)
            | Expr::Subset(..)
            | Expr::Cardinality(_)
            | Expr::FnApp(..)
            | Expr::RecordAccess(..)
            | Expr::TupleLit(_)
            | Expr::If(..)
            | Expr::Lit(_) => {
                for_each_part(expr, &mut |part| self.find_reads(part, bound, inner, reads));
            }
            Expr::Forall(name, domain, body)
            | Expr::Exists(name, domain, body)
            | Expr::SetFilter(name, domain, body) => {
                self.find_reads(domain, bound, inner, reads);
                inner.push(name.clone());
                self.find_reads(body, bound, inner, reads);
                inner.pop();
            }
            _ => self.find_whole_reads(expr, bound, inner, reads),
        }
    }

    /// [`Self::find_reads`] of an expression that is not looked into: each variable it can read.
    fn find_whole_reads(
        &self,
        expr: &Expr,
        bound: &[Arc<str>],
        inner: &[Arc<str>],
        reads: &mut Vec<Expr>,
    ) {
        for var in self.vars {
            if references_state(expr, std::slice::from_ref(var), self.defs) {
                add(reads, &Expr::Var(var.clone()));
            }
        }
        for name in bound.iter().filter(|name| !inner.contains(name)) {
            if expr_references(expr, name) || let_instance_reads(expr, name) {
                add(reads, &Expr::Var(name.clone()));
            }
        }
    }

    /// Whether `expr` is an entry of a variable, such as `f[i]` or `f[g[i]].r`, that
    /// [`held_value`] can find.
    fn is_entry(&self, expr: &Expr, bound: &[Arc<str>], inner: &[Arc<str>]) -> bool {
        match expr {
            Expr::Var(name) => !inner.contains(name) && self.vars.contains(name),
            Expr::RecordAccess(record, _) => self.is_entry(record, bound, inner),
            Expr::FnApp(function, argument) => {
                let is_known = match argument.as_ref() {
                    Expr::Lit(_) => true,
                    Expr::Var(name) if bound.contains(name) => !inner.contains(name),
                    argument => self.is_entry(argument, bound, inner),
                };
                is_known && self.is_entry(function, bound, inner)
            }
            _ => false,
        }
    }

    /// The value of `condition` in the state `env` binds, or `None` when it has none, or one that
    /// evaluating it as a whole has to tell.
    pub(crate) fn value(&self, condition: &Condition, env: &mut Env) -> Option<Value> {
        let Some(reads) = &condition.reads else {
            return self.value_of_parts(condition, env);
        };
        let is_worth_asking = condition.known.borrow().is_worth_asking();
        if !is_worth_asking {
            let mut known = condition.known.borrow_mut();
            self.room.set(self.room.get() + known.members);
            known.members = 0;
            known.values = KnownValues::default();
            drop(known);
            return self.value_of_parts(condition, env);
        }
        let Some(hash) = self.look_up(condition, reads, env) else {
            return self.value_of_parts(condition, env);
        };
        let hash = match hash {
            Found::Value(value) => return Some(value),
            Found::Hash(hash) => hash,
        };
        let value = self.value_of_parts(condition, env)?;
        let mut known = condition.known.borrow_mut();
        let room = self.room.get();
        let has_room = known.refused.is_none_or(|refused| room > refused);
        if known.values.len() < REMEMBERED_BY_PART && has_room {
            let read: Option<Vec<Value>> = reads
                .iter()
                .map(|read| held_value(read, env).cloned())
                .collect();
            let sized = read.map(|read| {
                let members = members_with(1, read.iter().chain([&value]), room);
                (read, members)
            });
            if let Some((_, None)) = sized {
                known.refused = Some(room);
            }
            if let Some((read, Some(members))) = sized {
                known
                    .values
                    .insert(hash, read.into_iter().collect(), value.clone());
                known.members += members;
                self.room.set(room - members);
            }
        }
        Some(value)
    }

    /// The value known for what `condition` `reads` in `env`, or else the hash to keep it by, and
    /// `None` when one of `reads` is not found.
    fn look_up(&self, condition: &Condition, reads: &[Expr], env: &Env) -> Option<Found> {
        let mut values = [&Value::Bool(false); MOST_READ];
        for (value, read) in values.iter_mut().zip(reads) {
            *value = held_value(read, env)?;
        }
        let values = &values[..reads.len()];
        let hash = combined_hash(values);
        let mut known = condition.known.borrow_mut();
        known.asked += 1;
        let found = known.values.get(hash, values).cloned();
        known.found += usize::from(found.is_some());
        Some(found.map_or(Found::Hash(hash), Found::Value))
    }

    fn value_of_parts(&self, condition: &Condition, env: &mut Env) -> Option<Value> {
        match &condition.shape {
            Shape::Whole(expr) => eval(expr, env, self.defs).ok(),
            Shape::All(first, second) => match self.value(first, env)? {
                Value::Bool(true) => self.truth(second, env),
                Value::Bool(false) => Some(Value::Bool(false)),
                _ => None,
            },
            Shape::Implies(guard, rest) => match self.value(guard, env)? {
                Value::Bool(true) => self.truth(rest, env),
                Value::Bool(false) => Some(Value::Bool(true)),
                _ => None,
            },
            Shape::Given(used, rest) => {
                self.value(used, env)?;
                self.value(rest, env)
            }
            Shape::Forall(name, domain, body) => {
                let Value::Set(domain) = self.value(domain, env)? else {
                    return None;
                };
                let shadowed = env.remove(name);
                let mut holds = Some(true);
                for element in domain.iter() {
                    env.insert(name.clone(), element.clone());
                    holds = match self.value(body, env) {
                        Some(Value::Bool(holds)) => Some(holds),
                        _ => None,
                    };
                    if holds != Some(true) {
                        break;
                    }
                }
                env.remove(name);
                if let Some(value) = shadowed {
                    env.insert(name.clone(), value);
                }
                holds.map(Value::Bool)
            }
        }
    }

    /// The value of `condition` if it is a boolean.
    fn truth(&self, condition: &Condition, env: &mut Env) -> Option<Value> {
        let value = self.value(condition, env);
        value.filter(|value| matches!(value, Value::Bool(_)))
    }
}

/// `reads` without the entries of a variable that is read as a whole. What tells which entry it
/// is, such as the `i` of `f[i]`, is read in its place.
fn without_entries_of_whole(reads: Vec<Expr>) -> Vec<Expr> {
    let is_whole = |read: &Expr| matches!(read, Expr::Var(_));
    let (mut kept, mut entries): (Vec<Expr>, Vec<Expr>) = reads.into_iter().partition(is_whole);
    while let Some(place) = entries.iter().position(|entry| kept.contains(root(entry))) {
        let mut indices = Vec::new();
        indices_of(&entries.swap_remove(place), &mut indices);
        for index in &indices {
            match is_whole(index) {
                true => add(&mut kept, index),
                false => add(&mut entries, index),
            }
        }
    }
    kept.append(&mut entries);
    kept
}

/// Adds the names and entries that the arguments in `entry` are to `indices`.
fn indices_of(entry: &Expr, indices: &mut Vec<Expr>) {
    match entry {
        Expr::RecordAccess(record, _) => indices_of(record, indices),
        Expr::FnApp(function, argument) => {
            if !matches!(argument.as_ref(), Expr::Lit(_)) {
                add(indices, argument);
            }
            indices_of(function, indices);
        }
        _ => {}
    }
}

/// The variable that `entry` is one of.
fn root(entry: &Expr) -> &Expr {
    match entry {
        Expr::FnApp(container, _) | Expr::RecordAccess(container, _) => root(container),
        _ => entry,
    }
}

fn add(reads: &mut Vec<Expr>, read: &Expr) {
    if !reads.contains(read) {
        reads.push(read.clone());
    }
}

/// Adds the conjuncts of `expr` to `conjuncts`, in order.
fn conjuncts_of<'a>(expr: &'a Expr, conjuncts: &mut Vec<&'a Expr>) {
    match expr {
        Expr::And(left, right) => {
            conjuncts_of(left, conjuncts);
            conjuncts_of(right, conjuncts);
        }
        _ => conjuncts.push(expr),
    }
}
