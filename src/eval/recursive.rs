use std::cell::{Cell, OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::sync::Arc;

use crate::ast::{Env, Expr, Value};

use super::Definitions;
use super::bounded_integers::{enumerations_ever, repeat_enumeration};
use super::constant_expressions::with_constant_function;
use super::core::{STACK_GROWTH, STACK_RED_ZONE, eval};
use super::error::{EvalError, Result, value_type_name};
use super::helpers::ResolvedDomain;
use super::infinite_sets::{self, is_infinite};
use crate::checker::format_value;
use crate::lazy_value::{is_undecided_noted, without_noting};

/// A function definition `f[param \in domain] == body`, or the constructor
/// `[param \in domain |-> body]`.
pub(crate) struct FunctionDefinition<'a> {
    pub(crate) param: &'a Arc<str>,
    pub(crate) domain: &'a Expr,
    pub(crate) body: &'a Expr,
}

impl<'a> FunctionDefinition<'a> {
    pub(crate) fn of(expr: &'a Expr) -> Option<Self> {
        match expr {
            Expr::FnDef(param, domain, body) => Some(FunctionDefinition {
                param,
                domain,
                body,
            }),
            _ => None,
        }
    }
}

/// The function `name` stands for in `defs`, when it is a definition without
/// parameters whose body is a function.
pub(crate) fn function_definition<'a>(
    name: &Arc<str>,
    defs: &'a Definitions,
) -> Option<FunctionDefinition<'a>> {
    match defs.get(name) {
        Some((params, definition)) if params.is_empty() => FunctionDefinition::of(definition),
        _ => None,
    }
}

/// How many scalars a tuple or record may hold to be the argument of a point that is
/// kept between applications.
const KEPT_ARGUMENT_PARTS: usize = 8;

/// How many values, itself and those inside it, a value may have to be kept between
/// applications.
const KEPT_VALUE_PARTS: usize = 64;

/// What is known of a function definition, and kept between its applications when it is
/// a constant: its domain, the whole function once built, and its values at the points
/// that are small ([`is_small_argument`], [`is_small_value`]). A run that applies it to
/// growing sequences, or to one large set after another, keeps none of them.
#[derive(Default)]
pub(super) struct KeptFunction {
    domain: OnceCell<ResolvedDomain>,
    whole: RefCell<Option<Value>>,
    points: RefCell<BTreeMap<Value, Value>>,
}

impl KeptFunction {
    /// The value kept at `key`.
    pub(super) fn known_at(&self, key: &Value) -> Option<Value> {
        let points = self.points.borrow();
        is_small_argument(key)
            .then(|| points.get(key).cloned())
            .flatten()
    }

    /// Keeps `value` at `key` when both are small.
    pub(super) fn keep_at(&self, key: &Value, value: &Value) {
        if is_small_argument(key) && is_small_value(value) {
            self.points.borrow_mut().insert(key.clone(), value.clone());
        }
    }

    /// Forgets the points once there are more than `limit`.
    pub(super) fn keep_at_most(&self, limit: usize) {
        let mut points = self.points.borrow_mut();
        if points.len() > limit {
            points.clear();
        }
    }
}

fn is_scalar(value: &Value) -> bool {
    matches!(
        value,
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_)
    )
}

/// Whether `key` is a scalar, or a tuple or record of a few.
fn is_small_argument(key: &Value) -> bool {
    match key {
        Value::Tuple(tuple) => tuple.len() <= KEPT_ARGUMENT_PARTS && tuple.iter().all(is_scalar),
        Value::Record(record) => {
            record.len() <= KEPT_ARGUMENT_PARTS && record.values().all(is_scalar)
        }
        _ => is_scalar(key),
    }
}

fn is_small_value(value: &Value) -> bool {
    parts_within(value, KEPT_VALUE_PARTS).is_some()
}

/// What is left of `limit` after counting `value` and every value inside it, `None`
/// when there are more, or it is held by its parts,
/// which are not counted.
fn parts_within(value: &Value, limit: usize) -> Option<usize> {
    let rest = limit.checked_sub(1)?;
    let count = |rest: usize, inner: &Value| parts_within(inner, rest);
    match value {
        Value::Set(set) => set.iter().try_fold(rest, count),
        Value::Tuple(tuple) => tuple.iter().try_fold(rest, count),
        Value::Record(record) => record.values().try_fold(rest, count),
        Value::Fn(function) => function
            .iter()
            .flat_map(|(key, value)| [key, value])
            .try_fold(rest, count),
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) | Value::IntSet(_) => {
            Some(rest)
        }
        Value::InfiniteSet(_) | Value::LazySet(_) | Value::LazyFn(_) => None,
    }
}

/// A function being evaluated; `name` is the definition it is the body of, through
/// which it may call itself. Its domain is resolved once, the first time an argument
/// is checked: only the points an application reaches are evaluated, as in TLC, each
/// once. `kept` holds what may outlive the application, `values` the other points.
/// `enumerated` once its domain or one of its values was found by enumerating the
/// bounded `Nat` or `Int`.
pub(super) struct RecursiveFunction {
    name: Option<Arc<str>>,
    body: *const Expr,
    kept: Rc<KeptFunction>,
    values: RefCell<BTreeMap<Value, Value>>,
    building: Cell<bool>,
    enumerated: Cell<bool>,
}

impl RecursiveFunction {
    fn new(
        name: Option<&Arc<str>>,
        definition: &FunctionDefinition,
        kept: Rc<KeptFunction>,
    ) -> Self {
        RecursiveFunction {
            name: name.cloned(),
            body: definition.body,
            kept,
            values: RefCell::new(BTreeMap::new()),
            building: Cell::new(false),
            enumerated: Cell::new(false),
        }
    }

    /// The value computed at `key`. A set or function held by its parts is looked up
    /// by them: one that only might be equal to another is no error here.
    fn known_at(&self, key: &Value) -> Option<Value> {
        if let Some(value) = self.kept.known_at(key) {
            return Some(value);
        }
        without_noting(|| self.values.borrow().get(key).cloned())
    }

    /// Remembers `value` at `key`, unless a comparison made for it was undecided, which
    /// is an error where the value is used.
    fn remember_at(&self, key: Value, value: &Value) {
        if is_undecided_noted() {
            return;
        }
        if is_small_argument(&key) && is_small_value(value) {
            self.kept.points.borrow_mut().insert(key, value.clone());
        } else {
            without_noting(|| self.values.borrow_mut().insert(key, value.clone()));
        }
    }

    /// `evaluate`, noting whether it enumerated a bounded set.
    fn noting<T>(&self, evaluate: impl FnOnce() -> T) -> T {
        let before = enumerations_ever();
        let result = evaluate();
        if enumerations_ever() != before {
            self.enumerated.set(true);
        }
        result
    }

    /// Counts the enumerations behind the values that are about to be reused.
    fn repeat_enumerations(&self) {
        if self.enumerated.get() {
            repeat_enumeration();
        }
    }

    /// Whether `name` refers to this function in `defs`, and not to another
    /// function of the same name, as a `LET` inside its evaluation may define.
    fn is(&self, name: &Arc<str>, body: &Expr) -> bool {
        self.name.as_ref() == Some(name) && std::ptr::eq(self.body, body)
    }

    fn contains(
        &self,
        key: &Value,
        definition: &FunctionDefinition,
        env: &mut Env,
        defs: &Definitions,
    ) -> Result<bool> {
        let domain = match self.kept.domain.get() {
            Some(domain) => domain,
            None => {
                let resolved =
                    self.noting(|| ResolvedDomain::resolve(definition.domain, env, defs))?;
                self.kept.domain.get_or_init(|| resolved)
            }
        };
        domain.contains(key, definition.domain, env, defs)
    }
}

thread_local! {
    static ACTIVE_FUNCTIONS: RefCell<Vec<Rc<RecursiveFunction>>> = const { RefCell::new(Vec::new()) };
}

struct ActiveFunction;

impl ActiveFunction {
    fn enter(function: &Rc<RecursiveFunction>) -> Self {
        ACTIVE_FUNCTIONS.with_borrow_mut(|active| active.push(function.clone()));
        ActiveFunction
    }
}

impl Drop for ActiveFunction {
    fn drop(&mut self) {
        ACTIVE_FUNCTIONS.with_borrow_mut(|active| active.pop());
    }
}

struct RestoreActiveFunctions(Vec<Rc<RecursiveFunction>>);

impl Drop for RestoreActiveFunctions {
    fn drop(&mut self) {
        ACTIVE_FUNCTIONS.set(std::mem::take(&mut self.0));
    }
}

/// `evaluate` run in the next state, where a function has none of the values that its
/// active evaluation computed in this one.
pub(crate) fn without_active_functions<T>(evaluate: impl FnOnce() -> T) -> T {
    let restore = RestoreActiveFunctions(ACTIVE_FUNCTIONS.take());
    let result = evaluate();
    drop(restore);
    result
}

fn active_function(
    name: &Arc<str>,
    definition: &FunctionDefinition,
) -> Option<Rc<RecursiveFunction>> {
    ACTIVE_FUNCTIONS.with_borrow(|active| {
        active
            .iter()
            .rev()
            .find(|function| function.is(name, definition.body))
            .cloned()
    })
}

/// Evaluates `body` with the function `name` of `defs` active, so its
/// applications in `body` share one set of computed values: those of a `LET`
/// function, evaluated once per evaluation of the `LET`.
pub(crate) fn with_function<T>(name: &Arc<str>, defs: &Definitions, body: impl FnOnce() -> T) -> T {
    let Some(definition) = function_definition(name, defs) else {
        return body();
    };
    let function = Rc::new(RecursiveFunction::new(
        Some(name),
        &definition,
        Rc::default(),
    ));
    let active = ActiveFunction::enter(&function);
    let result = body();
    drop(active);
    result
}

/// The whole function `definition`, built over its domain unless that is a set that
/// is not enumerated, with the values an
/// active evaluation of it has computed.
pub(crate) fn function_value(
    name: Option<&Arc<str>>,
    definition: &FunctionDefinition,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    match name.and_then(|name| active_function(name, definition)) {
        Some(function) => build_function(&function, definition, env, defs),
        None => with_function_of(
            name,
            definition,
            env,
            defs,
            |kept| kept.whole.borrow().clone(),
            |function, env| build_function(function, definition, env, defs),
        ),
    }
}

/// `apply` run with the function `definition` active, no evaluation of it being
/// so: with what is kept of it from before in the run when `name` is a constant
/// definition ([`with_constant_function`]), and only when `known` does not find the
/// result in that already.
fn with_function_of(
    name: Option<&Arc<str>>,
    definition: &FunctionDefinition,
    env: &mut Env,
    defs: &Definitions,
    known: impl Fn(&KeptFunction) -> Option<Value>,
    apply: impl FnOnce(&RecursiveFunction, &mut Env) -> Result<Value>,
) -> Result<Value> {
    let apply = |kept: Rc<KeptFunction>, env: &mut Env| {
        if let Some(value) = known(&kept) {
            return Ok(value);
        }
        let function = Rc::new(RecursiveFunction::new(name, definition, kept));
        apply_entered(name, &function, env, apply)
    };
    let is_definition = |body: &Expr| {
        FunctionDefinition::of(body).is_some_and(|found| std::ptr::eq(found.body, definition.body))
    };
    let named = name
        .and_then(|name| defs.get(name))
        .filter(|(_, body)| is_definition(body));
    let Some((_, body)) = named else {
        return apply(Rc::default(), env);
    };
    with_constant_function(body, env, defs, apply)
}

/// `apply` run with `function` active when it has a `name` it may call itself by.
fn apply_entered(
    name: Option<&Arc<str>>,
    function: &Rc<RecursiveFunction>,
    env: &mut Env,
    apply: impl FnOnce(&RecursiveFunction, &mut Env) -> Result<Value>,
) -> Result<Value> {
    let entered = name.map(|_| ActiveFunction::enter(function));
    let result = apply(function, env);
    drop(entered);
    result
}

/// The whole function `definition` with values of its own, as for a primed
/// `f'`, which reads the next state.
pub(crate) fn function_value_anew(
    name: Option<&Arc<str>>,
    definition: &FunctionDefinition,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let function = Rc::new(RecursiveFunction::new(name, definition, Rc::default()));
    apply_entered(name, &function, env, |function, env| {
        build_function(function, definition, env, defs)
    })
}

fn build_function(
    function: &RecursiveFunction,
    definition: &FunctionDefinition,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    function.repeat_enumerations();
    if let Some(whole) = function.kept.whole.borrow().clone() {
        return Ok(whole);
    }
    if function.building.replace(true) {
        let name = function
            .name
            .as_deref()
            .map_or("a function".into(), crate::ast::written_name);
        return Err(EvalError::domain_error(format!(
            "`{name}` is used as a whole value in its own definition"
        )));
    }
    let domain = function.noting(|| eval(definition.domain, env, defs));
    let result = domain.and_then(|domain| {
        if is_infinite(&domain) {
            let FunctionDefinition { param, body, .. } = definition;
            return Ok(infinite_sets::function(param, domain, body, env, defs));
        }
        infinite_sets::listed(domain)?
            .into_iter()
            .try_fold(BTreeMap::new(), |mut values, key| {
                let value = value_at(definition, key.clone(), env, defs, function)?;
                values.insert(key, value);
                Ok(values)
            })
            .map(Value::func)
    });
    function.building.set(false);
    let whole = result?;
    if !is_undecided_noted() {
        function.kept.whole.replace(Some(whole.clone()));
    }
    Ok(whole)
}

/// The function `definition` applied to `key`, evaluated only at the points the
/// application reaches, each once: `fact[n \in Nat]` applied to 4 evaluates
/// `fact` at 4, 3, 2, 1 and 0. An application inside the function, or inside a
/// [`with_function`] scope, reuses the values computed so far.
pub(crate) fn apply_function(
    name: Option<&Arc<str>>,
    definition: &FunctionDefinition,
    key: Value,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    if let Some(function) = name.and_then(|name| active_function(name, definition)) {
        return apply_memoized(definition, key, env, defs, &function);
    }
    with_function_of(
        name,
        definition,
        env,
        defs,
        |kept| kept.known_at(&key),
        |function, env| apply_at_new_point(definition, key.clone(), env, defs, function),
    )
}

/// The function `definition` applied to `key` with values of its own, not those
/// an active evaluation of it has computed: a primed application `f'[k]` reads
/// the next state, so it cannot reuse the values `f[k]` took in this one.
pub(crate) fn apply_function_anew(
    name: Option<&Arc<str>>,
    definition: &FunctionDefinition,
    key: Value,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let function = Rc::new(RecursiveFunction::new(name, definition, Rc::default()));
    apply_entered(name, &function, env, |function, env| {
        apply_memoized(definition, key, env, defs, function)
    })
}

fn apply_memoized(
    definition: &FunctionDefinition,
    key: Value,
    env: &mut Env,
    defs: &Definitions,
    function: &RecursiveFunction,
) -> Result<Value> {
    function.repeat_enumerations();
    match function.known_at(&key) {
        Some(value) => Ok(value),
        None => apply_at_new_point(definition, key, env, defs, function),
    }
}

/// The function applied to `key`, a point where it has no value yet.
fn apply_at_new_point(
    definition: &FunctionDefinition,
    key: Value,
    env: &mut Env,
    defs: &Definitions,
    function: &RecursiveFunction,
) -> Result<Value> {
    if !function.contains(&key, definition, env, defs)? {
        return Err(EvalError::domain_error(format!(
            "key {} not in function domain",
            format_value(&key)
        )));
    }
    value_at_new_point(definition, key, env, defs, function)
}

/// The value of the function at `key`, a point of its domain, computed once.
fn value_at(
    definition: &FunctionDefinition,
    key: Value,
    env: &mut Env,
    defs: &Definitions,
    function: &RecursiveFunction,
) -> Result<Value> {
    match function.known_at(&key) {
        Some(value) => Ok(value),
        None => value_at_new_point(definition, key, env, defs, function),
    }
}

fn value_at_new_point(
    definition: &FunctionDefinition,
    key: Value,
    env: &mut Env,
    defs: &Definitions,
    function: &RecursiveFunction,
) -> Result<Value> {
    let param = definition.param;
    let prev = env.insert(param.clone(), key.clone());
    let result = function.noting(|| eval_with_memo(definition.body, env, defs, function));
    match prev {
        Some(old) => {
            env.insert(param.clone(), old);
        }
        None => {
            env.remove(param);
        }
    }
    let value = result?;
    function.remember_at(key, &value);
    Ok(value)
}

fn eval_with_memo(
    expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
    function: &RecursiveFunction,
) -> Result<Value> {
    stacker::maybe_grow(STACK_RED_ZONE, STACK_GROWTH, || {
        eval_with_memo_inner(expr, env, defs, function)
    })
}

fn eval_with_memo_inner(
    expr: &Expr,
    env: &mut Env,
    defs: &Definitions,
    function: &RecursiveFunction,
) -> Result<Value> {
    match expr {
        Expr::FnApp(f, arg) => {
            if let Expr::Var(name) = f.as_ref()
                && !env.contains_key(name)
                && let Some(definition) = function_definition(name, defs)
                && function.is(name, definition.body)
            {
                let key = eval_with_memo(arg, env, defs, function)?;
                return apply_memoized(&definition, key, env, defs, function);
            }
            eval(expr, env, defs)
        }

        Expr::Let(var, binding, body) => {
            if let Some((params, op_body)) = super::ast_utils::parameterized_let_op(binding) {
                let mut local_defs = defs.clone();
                local_defs.insert(var.clone(), (params, Arc::new(op_body.clone())));
                return eval_with_memo(body, env, &local_defs, function);
            }
            if matches!(binding.as_ref(), Expr::FnDef(..)) {
                return eval(expr, env, defs);
            }
            if crate::substitution::is_read_by_instance(var, body) {
                return eval(expr, env, defs);
            }
            let substituted =
                crate::substitution::substitute_expr(body, &[(var.clone(), (**binding).clone())]);
            eval_with_memo(&substituted, env, defs, function)
        }

        Expr::If(cond, then_br, else_br) => {
            let cv = eval_with_memo(cond, env, defs, function)?;
            match cv {
                Value::Bool(true) => eval_with_memo(then_br, env, defs, function),
                Value::Bool(false) => eval_with_memo(else_br, env, defs, function),
                _ => Err(EvalError::type_mismatch_ctx("Bool", cv, "IF condition")),
            }
        }

        Expr::Add(l, r) => {
            let lv = eval_with_memo(l, env, defs, function)?;
            let rv = eval_with_memo(r, env, defs, function)?;
            match (lv, rv) {
                (Value::Int(a), Value::Int(b)) => a
                    .checked_add(b)
                    .map(Value::Int)
                    .ok_or_else(|| EvalError::domain_error("integer overflow in addition")),
                (a, b) => Err(EvalError::domain_error(format!(
                    "cannot add {} and {} (expected Int + Int)",
                    value_type_name(&a),
                    value_type_name(&b)
                ))),
            }
        }

        Expr::Eq(l, r) => {
            let lv = eval_with_memo(l, env, defs, function)?;
            let rv = eval_with_memo(r, env, defs, function)?;
            Ok(Value::Bool(super::compare::operands_equal(&lv, &rv)?))
        }

        Expr::SetMinus(l, r) => {
            let lv = eval_with_memo(l, env, defs, function)?;
            let rv = eval_with_memo(r, env, defs, function)?;
            infinite_sets::difference(lv, rv)
        }

        Expr::SetEnum(elems) => {
            let mut result = BTreeSet::new();
            for e in elems {
                result.insert(eval_with_memo(e, env, defs, function)?);
            }
            Ok(Value::set(result))
        }

        Expr::Var(name) => {
            if let Some(val) = env.get(name) {
                return Ok(val.clone());
            }
            match defs.get(name) {
                Some((params, body))
                    if params.is_empty() && !matches!(body.as_ref(), Expr::FnDef(..)) =>
                {
                    eval_with_memo(body, env, defs, function)
                }
                Some(_) => eval(expr, env, defs),
                None => Err(EvalError::undefined_var_with_env(name.clone(), env, defs)),
            }
        }

        _ => eval(expr, env, defs),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn numbers(count: i64) -> Vec<Value> {
        (1..=count).map(Value::Int).collect()
    }

    fn interval(count: i64) -> Value {
        Value::set(numbers(count).into_iter().collect())
    }

    /// A function applied to growing sequences, or whose values are large sets, keeps
    /// none of these between applications: comparing the sequences and holding the sets
    /// would cost more than evaluating them again.
    #[test]
    fn only_small_points_outlive_an_application() {
        let param: Arc<str> = Arc::from("n");
        let expr = Expr::Var(param.clone());
        let definition = FunctionDefinition {
            param: &param,
            domain: &expr,
            body: &expr,
        };
        let record = Value::record([(Arc::from("a"), Value::Int(1))].into());
        let one = Value::Int(1);
        for (key, value, outlives) in [
            (one.clone(), one.clone(), true),
            (Value::tuple(numbers(8)), one.clone(), true),
            (record.clone(), one.clone(), true),
            (one.clone(), interval(20), true),
            (Value::tuple(numbers(9)), one.clone(), false),
            (Value::tuple(vec![record]), one.clone(), false),
            (interval(2), one.clone(), false),
            (one.clone(), interval(100), false),
            (
                one.clone(),
                Value::tuple(vec![interval(40), interval(41)]),
                false,
            ),
        ] {
            let kept = Rc::<KeptFunction>::default();
            let function = RecursiveFunction::new(None, &definition, kept.clone());
            function.remember_at(key.clone(), &value);
            assert_eq!(function.known_at(&key), Some(value.clone()));
            let next = RecursiveFunction::new(None, &definition, kept.clone());
            let expected = outlives.then_some(value);
            assert_eq!(next.known_at(&key), expected, "at {key:?}");
            assert_eq!(kept.points.borrow().len(), usize::from(outlives));
        }
    }

    /// A recursive function applied to one filter of `Nat` after another looks each up
    /// among the others, which is no comparison that ends the evaluation.
    #[test]
    fn points_at_sets_held_by_their_parts_are_told_apart() {
        let param: Arc<str> = Arc::from("m");
        let nat = Value::IntSet(crate::ast::IntDomain::Nat);
        let points: Vec<Value> = (0..20)
            .map(|least| {
                let above = Expr::Gt(
                    Box::new(Expr::Var(param.clone())),
                    Box::new(Expr::Lit(Value::Int(least))),
                );
                let (env, defs) = (Env::new(), Definitions::new());
                infinite_sets::filter(&param, nat.clone(), &above, &env, &defs)
            })
            .collect();
        let expr = Expr::Var(param.clone());
        let definition = FunctionDefinition {
            param: &param,
            domain: &expr,
            body: &expr,
        };
        let function = RecursiveFunction::new(None, &definition, Rc::default());
        for (index, point) in points.iter().enumerate() {
            assert_eq!(function.known_at(point), None);
            function.remember_at(point.clone(), &Value::Int(index as i64));
            assert!(!is_undecided_noted());
        }
        for (index, point) in points.iter().enumerate() {
            assert_eq!(function.known_at(point), Some(Value::Int(index as i64)));
        }
        assert!(!is_undecided_noted());
    }
}
