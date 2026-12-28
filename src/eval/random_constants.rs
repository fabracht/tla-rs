//! The value of an [`Expr::RandomConstant`]. TLC evaluates such a definition once, before the
//! search. Here its choices are drawn from numbers that depend on the seed of the run, on the
//! definition and on the instance it is in, so that every evaluation of it, in any order, gives
//! the same value, and one that nothing needs is not evaluated. A function chooses at each point
//! apart from the others, so that one is evaluated without the rest, which may have no value.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashMap};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::rc::Rc;
use std::sync::Arc;

use super::error::{EvalError, Result};
use super::global_state::{effects_silenced, with_state_vars_in_scope};
use super::helpers::apply_fn_value;
use super::infinite_sets;
use super::recursive::{FunctionDefinition, KeptFunction, apply_function_keeping};
use super::{
    Definitions, Env, eval, reads_variables, refers_through_definitions, uses_search_data,
};
use crate::ast::{Expr, Value};

/// A definition, by its name and the instance it is in, and its body there.
type Evaluated = ((Arc<str>, Expr), Expr);

/// The values of the state variables that a definition reads, `None` for one that reads none.
type StateRead = Option<Vec<Option<Value>>>;

/// The most points of functions that are kept.
const KEPT_POINTS: usize = 1 << 20;

/// What is known in one state of a function whose choices are random: its domain, which
/// `function` holds, and its values at points.
#[derive(Default)]
struct KeptPoints {
    state: StateRead,
    function: Rc<KeptFunction>,
    values: BTreeMap<Value, Value>,
}

thread_local! {
    static SEED: Cell<u64> = const { Cell::new(0) };
    static CHOICES: RefCell<Option<fastrand::Rng>> = const { RefCell::new(None) };
    static VALUES: RefCell<HashMap<Evaluated, Value>> = RefCell::new(HashMap::new());
    static POINTS: RefCell<HashMap<Evaluated, KeptPoints>> = RefCell::new(HashMap::new());
    static POINTS_KEPT: Cell<usize> = const { Cell::new(0) };
    /// The numbers that the choices being made started from.
    static ACTIVE: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) };
    /// The functions of which every point is being evaluated.
    static BUILDING: RefCell<Vec<Evaluated>> = const { RefCell::new(Vec::new()) };
}

pub(super) fn set_seed(seed: u64) {
    SEED.with(|cell| cell.set(seed));
    forget();
}

/// Drops the values kept for the last run.
pub(super) fn forget() {
    VALUES.with_borrow_mut(HashMap::clear);
    forget_points();
}

fn forget_points() {
    POINTS.with_borrow_mut(HashMap::clear);
    POINTS_KEPT.set(0);
}

/// The number below `count` that a `RandomElement` takes inside a random constant, or `None`
/// outside of one.
pub(super) fn choice(count: usize) -> Option<usize> {
    CHOICES.with_borrow_mut(|choices| choices.as_mut().map(|numbers| numbers.usize(..count)))
}

struct Building;

impl Building {
    /// Notes that every point of `function` is evaluated, which one of them cannot need.
    fn start(function: Evaluated) -> Result<Self> {
        if BUILDING.with_borrow(|building| building.contains(&function)) {
            let ((name, _), _) = &function;
            let name = name
                .rsplit_once('!')
                .map_or(name.as_ref(), |(_, name)| name);
            return Err(EvalError::domain_error(format!(
                "`{}` is used as a whole value in its own definition",
                crate::ast::written_name(name)
            )));
        }
        BUILDING.with_borrow_mut(|building| building.push(function));
        Ok(Self)
    }
}

impl Drop for Building {
    fn drop(&mut self) {
        BUILDING.with_borrow_mut(Vec::pop);
    }
}

struct RestoreChoices(Option<fastrand::Rng>);

impl Drop for RestoreChoices {
    fn drop(&mut self) {
        let outside = self.0.take();
        CHOICES.with_borrow_mut(|choices| *choices = outside);
        ACTIVE.with_borrow_mut(Vec::pop);
    }
}

/// `evaluate` with the choices that belong to `chosen`. One that needs itself goes on with the
/// choices it is making, as the same ones again would never end.
fn choosing<T>(chosen: impl Hash, evaluate: impl FnOnce() -> T) -> T {
    let mut hasher = DefaultHasher::new();
    (SEED.with(Cell::get), chosen).hash(&mut hasher);
    let seed = hasher.finish();
    if ACTIVE.with_borrow(|active| active.contains(&seed)) {
        return evaluate();
    }
    ACTIVE.with_borrow_mut(|active| active.push(seed));
    let numbers = fastrand::Rng::with_seed(seed);
    let outside = RestoreChoices(CHOICES.replace(Some(numbers)));
    let result = evaluate();
    drop(outside);
    result
}

/// What `body` reads of the state.
fn state_read(body: &Expr, env: &Env, defs: &Definitions) -> StateRead {
    with_state_vars_in_scope(|vars| {
        vars.filter(|vars| reads_variables(body, vars, defs))
            .map(|vars| vars.iter().map(|var| env.get(var).cloned()).collect())
    })
}

/// A random constant that is a function, and the name by which it applies itself.
struct RandomFunction<'a> {
    definition: FunctionDefinition<'a>,
    own_name: Option<&'a Arc<str>>,
}

impl<'a> RandomFunction<'a> {
    /// The function that `body` is, unless its domain is chosen at random too, or it varies in
    /// the search.
    fn of(body: &'a Expr, defs: &Definitions) -> Option<Self> {
        let (function, own_name) = match body {
            Expr::Let(own, function, used) if matches!(used.as_ref(), Expr::Var(used) if used == own) => {
                (function.as_ref(), Some(own))
            }
            _ => (body, None),
        };
        let definition = FunctionDefinition::of(function)?;
        let is_random = refers_through_definitions(definition.domain, defs, &|part| {
            matches!(part, Expr::RandomElement(_))
        });
        (!is_random && !uses_search_data(body, defs)).then_some(Self {
            definition,
            own_name,
        })
    }
}

/// Whether `expr` is a random constant that is a function.
pub(super) fn is_function(expr: &Expr, defs: &Definitions) -> bool {
    matches!(expr, Expr::RandomConstant(_, _, body) if RandomFunction::of(body, defs).is_some())
}

/// The domain of `expr` as it is written, when that is a random constant that is a function, and
/// the name of the constant.
pub(super) fn written_domain<'a>(
    expr: &'a Expr,
    defs: &Definitions,
) -> Option<(&'a Arc<str>, &'a Expr)> {
    let Expr::RandomConstant(name, _, body) = expr else {
        return None;
    };
    RandomFunction::of(body, defs).map(|function| (name, function.definition.domain))
}

/// `constant` applied to `key`, evaluated at that point only; `None` when it is no random
/// constant that is a function.
#[inline(never)]
pub(super) fn applied(
    constant: &Expr,
    key: Value,
    env: &mut Env,
    defs: &Definitions,
) -> Option<Result<Value>> {
    let Expr::RandomConstant(name, instance, body) = constant else {
        return None;
    };
    let function = RandomFunction::of(body, defs)?;
    let evaluated = ((name.clone(), (**instance).clone()), (**body).clone());
    let whole = VALUES.with_borrow(|values| values.get(&evaluated).cloned());
    if let Some(whole) = whole.filter(|whole| !matches!(whole, Value::LazyFn(_))) {
        return Some(apply_fn_value(&whole, key));
    }
    let state = state_read(body, env, defs);
    let (known, kept) = POINTS.with_borrow(|points| {
        points
            .get(&evaluated)
            .filter(|kept| kept.state == state)
            .map(|kept| (kept.values.get(&key).cloned(), kept.function.clone()))
            .unwrap_or_default()
    });
    if let Some(value) = known {
        return Some(Ok(value));
    }
    if !effects_silenced() {
        keep_domain(&evaluated, &state, &kept);
    }
    let inside = function.own_name.map(|own| {
        let mut inside = defs.clone();
        inside.insert(own.clone(), (Vec::new(), Arc::new(constant.clone())));
        inside
    });
    let defs = inside.as_ref().unwrap_or(defs);
    let value = choosing((name, instance, &state, &key), || {
        apply_function_keeping(kept, &function.definition, key.clone(), env, defs)
    });
    if let Ok(value) = &value
        && !effects_silenced()
    {
        keep_point(&evaluated, &state, key, value.clone());
    }
    Some(value)
}

/// Keeps `function`, which holds the domain once a point is evaluated, for the other points.
fn keep_domain(evaluated: &Evaluated, state: &StateRead, function: &Rc<KeptFunction>) {
    POINTS.with_borrow_mut(|points| {
        let is_kept = |kept: &KeptPoints| kept.state == *state;
        if !points.get(evaluated).is_some_and(is_kept) {
            let kept = KeptPoints {
                state: state.clone(),
                function: function.clone(),
                values: BTreeMap::new(),
            };
            points.insert(evaluated.clone(), kept);
        }
    });
}

/// Keeps `value` at `key`, unless the function has been forgotten or is kept for another state.
fn keep_point(evaluated: &Evaluated, state: &StateRead, key: Value, value: Value) {
    if POINTS_KEPT.get() >= KEPT_POINTS {
        forget_points();
    }
    POINTS.with_borrow_mut(|points| {
        if let Some(kept) = points.get_mut(evaluated)
            && kept.state == *state
        {
            POINTS_KEPT.set(POINTS_KEPT.get() + 1);
            kept.values.insert(key, value);
        }
    });
}

/// The whole of `constant`, which is `function`, with the value at each point that [`applied`]
/// gives, which one on an infinite set asks for when it is applied.
fn whole_function(
    constant: &Expr,
    function: &RandomFunction,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let domain = eval(function.definition.domain, env, defs)?;
    let at = |key: Expr| Expr::FnApp(Box::new(constant.clone()), Box::new(key));
    if infinite_sets::is_infinite(&domain) {
        let point: Arc<str> = "$point".into();
        let value = at(Expr::Var(point.clone()));
        return Ok(infinite_sets::function(&point, domain, &value, env, defs));
    }
    let Expr::RandomConstant(name, instance, body) = constant else {
        return eval(constant, env, defs);
    };
    let building = Building::start(((name.clone(), (**instance).clone()), (**body).clone()))?;
    let whole = infinite_sets::listed(domain)?
        .into_iter()
        .map(|key| {
            let value = match applied(constant, key.clone(), env, defs) {
                Some(value) => value?,
                None => eval(&at(Expr::Lit(key.clone())), env, defs)?,
            };
            Ok((key, value))
        })
        .collect::<Result<BTreeMap<_, _>>>()
        .map(Value::func);
    drop(building);
    whole
}

/// The value of `constant`, an [`Expr::RandomConstant`]. In an instance that puts an expression
/// of the state for a constant, the value belongs to the state, and is not kept. Where the cfg
/// replaces a constant that it reads by a definition that changes in the search, it is no
/// constant, and the choice is made at each use.
#[inline(never)]
pub(super) fn value(
    constant: &Expr,
    (name, instance, body): (&Arc<str>, &Expr, &Expr),
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let evaluated = ((name.clone(), instance.clone()), body.clone());
    if let Some(value) = VALUES.with_borrow(|values| values.get(&evaluated).cloned()) {
        return Ok(value);
    }
    if uses_search_data(body, defs) {
        return eval(body, env, defs);
    }
    let state = state_read(body, env, defs);
    let value = match RandomFunction::of(body, defs) {
        Some(function) => whole_function(constant, &function, env, defs),
        None => choosing((name, instance, &state), || eval(body, env, defs)),
    };
    if let Ok(value) = &value
        && state.is_none()
        && !effects_silenced()
    {
        POINTS.with_borrow_mut(|points| points.remove(&evaluated));
        VALUES.with_borrow_mut(|values| values.insert(evaluated, value.clone()));
    }
    value
}
