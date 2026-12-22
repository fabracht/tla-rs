use std::cell::{Cell, OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::sync::Arc;

use crate::ast::{Env, Expr, Value};

use super::Definitions;
use super::bounded_integers::{enumerations_ever, holds_bounded_set, repeat_enumeration};
use super::constant_expressions::with_constant_function;
use super::core::{STACK_GROWTH, STACK_RED_ZONE, eval};
use super::error::{EvalError, Result, value_type_name};
use super::helpers::{ResolvedDomain, eval_set};
use crate::checker::format_value;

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

/// A function being evaluated, with the values computed so far; `name` is the
/// definition it is the body of, through which it may call itself. Its domain
/// is resolved once, the first time an argument is checked: only the points an
/// application reaches are evaluated, as in TLC. `enumerated` once its domain or one
/// of its values was found by enumerating the bounded `Nat` or `Int`.
pub(super) struct RecursiveFunction {
    name: Option<Arc<str>>,
    body: *const Expr,
    domain: OnceCell<ResolvedDomain>,
    values: RefCell<BTreeMap<Value, Value>>,
    whole: RefCell<Option<Value>>,
    building: Cell<bool>,
    enumerated: Cell<bool>,
}

impl RecursiveFunction {
    fn new(name: Option<&Arc<str>>, definition: &FunctionDefinition) -> Self {
        RecursiveFunction {
            name: name.cloned(),
            body: definition.body,
            domain: OnceCell::new(),
            values: RefCell::new(BTreeMap::new()),
            whole: RefCell::new(None),
            building: Cell::new(false),
            enumerated: Cell::new(false),
        }
    }

    /// Forgets the values at single points once there are more than `limit`.
    pub(super) fn keep_at_most(&self, limit: usize) {
        let mut values = self.values.borrow_mut();
        if values.len() > limit {
            values.clear();
        }
    }

    /// The value computed at `key`. A key that holds the bounded `Nat` or `Int` is not
    /// the one of an equal key written out, which stands for another set.
    fn kept_at(&self, key: &Value) -> Option<Value> {
        let kept = self.values.borrow().get(key).cloned();
        kept.filter(|_| !holds_bounded_set(key))
    }

    fn keep_at(&self, key: Value, value: &Value) {
        if !holds_bounded_set(&key) {
            self.values.borrow_mut().insert(key, value.clone());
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
        let domain = match self.domain.get() {
            Some(domain) => domain,
            None => {
                let resolved =
                    self.noting(|| ResolvedDomain::resolve(definition.domain, env, defs))?;
                self.domain.get_or_init(|| resolved)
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
    let function = Rc::new(RecursiveFunction::new(Some(name), &definition));
    let active = ActiveFunction::enter(&function);
    let result = body();
    drop(active);
    result
}

/// The whole function `definition`, built over its domain, with the values an
/// active evaluation of it has computed.
pub(crate) fn function_value(
    name: Option<&Arc<str>>,
    definition: &FunctionDefinition,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    match name.and_then(|name| active_function(name, definition)) {
        Some(function) => build_function(&function, definition, env, defs),
        None => with_function_of(name, definition, env, defs, |function, env| {
            build_function(function, definition, env, defs)
        }),
    }
}

/// `apply` run with the function `definition` active, no evaluation of it being
/// so: with the values it had before in the run when `name` is a constant
/// definition ([`with_constant_function`]).
fn with_function_of(
    name: Option<&Arc<str>>,
    definition: &FunctionDefinition,
    env: &mut Env,
    defs: &Definitions,
    apply: impl FnOnce(&RecursiveFunction, &mut Env) -> Result<Value>,
) -> Result<Value> {
    let new = || RecursiveFunction::new(name, definition);
    let is_definition = |body: &Expr| {
        FunctionDefinition::of(body).is_some_and(|found| std::ptr::eq(found.body, definition.body))
    };
    let named = name
        .and_then(|name| defs.get(name))
        .filter(|(_, body)| is_definition(body));
    let Some((_, body)) = named else {
        return apply_entered(name, &Rc::new(new()), env, apply);
    };
    with_constant_function(body, env, defs, new, |function, env| {
        apply_entered(name, function, env, apply)
    })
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
    let function = Rc::new(RecursiveFunction::new(name, definition));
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
    if let Some(whole) = function.whole.borrow().clone() {
        return Ok(whole);
    }
    if function.building.replace(true) {
        let name = function.name.as_deref().unwrap_or("a function");
        return Err(EvalError::domain_error(format!(
            "`{name}` is used as a whole value in its own definition"
        )));
    }
    let domain = function.noting(|| eval_set(definition.domain, env, defs));
    let result = domain.and_then(|domain| {
        domain
            .into_iter()
            .try_fold(BTreeMap::new(), |mut values, key| {
                let value = value_at(definition, key.clone(), env, defs, function)?;
                values.insert(key, value);
                Ok(values)
            })
    });
    function.building.set(false);
    let whole = Value::func(result?);
    function.whole.replace(Some(whole.clone()));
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
    with_function_of(name, definition, env, defs, |function, env| {
        apply_memoized(definition, key, env, defs, function)
    })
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
    let function = Rc::new(RecursiveFunction::new(name, definition));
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
    let cached = function.kept_at(&key);
    if let Some(value) = cached {
        return Ok(value);
    }
    if !function.contains(&key, definition, env, defs)? {
        return Err(EvalError::domain_error(format!(
            "key {} not in function domain",
            format_value(&key)
        )));
    }
    value_at(definition, key, env, defs, function)
}

/// The value of the function at `key`, a point of its domain, computed once.
fn value_at(
    definition: &FunctionDefinition,
    key: Value,
    env: &mut Env,
    defs: &Definitions,
    function: &RecursiveFunction,
) -> Result<Value> {
    let cached = function.kept_at(&key);
    if let Some(value) = cached {
        return Ok(value);
    }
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
    function.keep_at(key, &value);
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
            if super::ast_utils::is_operator_reference(binding, env, defs) {
                let mut local_defs = defs.clone();
                local_defs.insert(var.clone(), (vec![], Arc::new((**binding).clone())));
                return eval_with_memo(body, env, &local_defs, function);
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
            match (lv, rv) {
                (Value::Set(a), Value::Set(b)) => {
                    Ok(Value::set(a.difference(&b).cloned().collect()))
                }
                (a, b) => Err(EvalError::domain_error(format!(
                    "set minus requires Set \\ Set, got {} \\ {}",
                    value_type_name(&a),
                    value_type_name(&b)
                ))),
            }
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
