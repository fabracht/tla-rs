use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::{Arc, OnceLock};

use super::Definitions;
use super::compare::{lenient_membership, set_contains, values_equal};
use super::core::{eval, operator_call};
use super::error::{EvalError, Result};
use super::helpers::eval_set;
use super::infinite_sets::{self, as_pair, function_not_enumerable, is_infinite, not_enumerable};
use crate::ast::{AsFunction, CommunityOperator, Env, Expr, GraphKind, Value};
use crate::checker::format_value;
use crate::lazy_value::is_infinite_set;

type Adjacency = BTreeMap<Value, Vec<Value>>;

/// The value of `operator` applied to `args`, as TLC's CommunityModules Java
/// overrides compute it.
pub(crate) fn apply(operator: CommunityOperator, args: &[Value]) -> Result<Value> {
    match (operator, args) {
        (CommunityOperator::SimplePath(kind), [graph]) => {
            let graph = Graph::of("SimplePath", "first", kind, graph)?;
            Ok(Value::set(graph.adjacency()?.simple_paths(&graph.nodes)))
        }
        (CommunityOperator::AreConnectedIn(kind), [from, to, graph]) => {
            let graph = Graph::of("AreConnectedIn", "third", kind, graph)?;
            if !(is_member(&graph.nodes, from)? && is_member(&graph.nodes, to)?) {
                return Ok(Value::Bool(false));
            }
            if from == to {
                return Ok(Value::Bool(true));
            }
            let arcs = graph.adjacency()?;
            Ok(Value::Bool(reachable(from, &arcs.successors).contains(to)))
        }
        (CommunityOperator::IsStronglyConnected, [graph]) => {
            let graph = Graph::of("IsStronglyConnected", "first", GraphKind::Directed, graph)?;
            let Some(start) = graph.nodes.first() else {
                return Ok(Value::Bool(true));
            };
            let arcs = graph.adjacency()?;
            Ok(Value::Bool(
                reachable(start, &arcs.successors).len() == graph.nodes.len()
                    && reachable(start, &arcs.predecessors).len() == graph.nodes.len(),
            ))
        }
        (CommunityOperator::ConnectedComponents, [graph]) => {
            let graph = Graph::of("ConnectedComponents", "first", GraphKind::Undirected, graph)?;
            let arcs = graph.adjacency()?;
            Ok(Value::set(
                graph
                    .nodes
                    .iter()
                    .map(|node| Value::set(reachable(node, &arcs.successors)))
                    .collect(),
            ))
        }
        (CommunityOperator::IoEnv, []) => Ok(process_environment().clone()),
        (CommunityOperator::Atoi, [text]) => atoi(text),
        (CommunityOperator::SetToSeq, [set]) => match set {
            Value::Set(elements) => {
                for pair in elements.iter().collect::<Vec<_>>().windows(2) {
                    values_equal(pair[0], pair[1])?;
                }
                Ok(Value::tuple(elements.iter().cloned().collect()))
            }
            other if is_infinite(other) => Err(not_enumerable(other)),
            other => Err(argument_error("first", "SetToSeq", "a finite set", other)),
        },
        (CommunityOperator::Contains, [sequence, element]) => match sequence {
            Value::Tuple(elements) => Ok(Value::Bool(elements.contains(element))),
            Value::LazyFn(function) => Err(function_not_enumerable(function)),
            other => Err(argument_error("first", "Contains", "a sequence", other)),
        },
        (CommunityOperator::Reduce, [rational]) => reduce(rational),
        _ => Err(EvalError::domain_error(format!(
            "CommunityModules operator {operator:?} applied to {} arguments",
            args.len()
        ))),
    }
}

/// `Reduce` of `DyadicRationals` as TLC's override computes it: the fields
/// `num` and `den` divided by their greatest common divisor, the record itself
/// when that is 1, and an error when both are 0 or when the divisor does not fit
/// in TLC's 32-bit integers (`gcd(-2^31, 0)`).
fn reduce(rational: &Value) -> Result<Value> {
    let not_rational = || {
        argument_error(
            "first",
            "Reduce",
            "a record with integer fields num and den",
            rational,
        )
    };
    let fields = match rational {
        Value::Record(fields) => fields,
        Value::LazyFn(function) => return Err(function_not_enumerable(function)),
        _ => return Err(not_rational()),
    };
    let (Some(Value::Int(num)), Some(Value::Int(den))) = (fields.get("num"), fields.get("den"))
    else {
        return Err(not_rational());
    };
    let (mut a, mut b) = (num.unsigned_abs(), den.unsigned_abs());
    while b != 0 {
        (a, b) = (b, a % b);
    }
    let divisor = i32::try_from(a).map(i64::from).map_err(|_| {
        EvalError::domain_error(format!(
            "the greatest common divisor of {num} and {den} overflows"
        ))
    })?;
    match divisor {
        0 => Err(EvalError::domain_error(format!(
            "Reduce of {}: division by zero",
            format_value(rational)
        ))),
        1 => Ok(rational.clone()),
        _ => Ok(Value::record(BTreeMap::from([
            (Arc::from("num"), Value::Int(num / divisor)),
            (Arc::from("den"), Value::Int(den / divisor)),
        ]))),
    }
}

fn argument_error(position: &str, operator: &str, expected: &str, got: &Value) -> EvalError {
    EvalError::domain_error(format!(
        "The {position} argument of {operator} should be {expected}, but instead it is: {}",
        format_value(got)
    ))
}

/// The value of the fold `operator` applied to `args`, whose first is the
/// operator folded, in the order TLC's Java overrides fold: the elements of a
/// set, or of the domain of a function, in order, `op(x, acc)` (`op(acc, x)` once
/// per copy for `FoldBag`).
pub(crate) fn fold(
    operator: CommunityOperator,
    args: &[Expr],
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    let [op, base, rest @ ..] = args else {
        return Err(EvalError::domain_error(format!(
            "CommunityModules operator {operator:?} applied to {} arguments",
            args.len()
        )));
    };
    let base = eval(base, env, defs)?;
    let mut local = env.clone();
    let mut combine = |left: Value, right: Value| apply_binary(op, left, right, &mut local, defs);
    match (operator, rest) {
        (CommunityOperator::FoldSet, [set]) => eval_set(set, env, defs)?
            .into_iter()
            .try_fold(base, |acc, element| combine(element, acc)),
        (CommunityOperator::FoldFunction | CommunityOperator::FoldSeq, [function]) => {
            let function = eval(function, env, defs)?;
            let images = function_map("third", "FoldFunction", &function)?;
            images
                .into_values()
                .try_fold(base, |acc, image| combine(image, acc))
        }
        (CommunityOperator::FoldFunctionOnSet, [function, indices]) => {
            let function = eval(function, env, defs)?;
            let images = match function.as_function() {
                AsFunction::Listed(images) => images,
                AsFunction::Unlisted(function) => {
                    return eval_set(indices, env, defs)?
                        .into_iter()
                        .try_fold(base, |acc, index| {
                            combine(infinite_sets::apply(function, index)?, acc)
                        });
                }
                AsFunction::NotAFunction => {
                    return Err(argument_error(
                        "third",
                        "FoldFunctionOnSet",
                        "a function",
                        &function,
                    ));
                }
            };
            eval_set(indices, env, defs)?
                .into_iter()
                .try_fold(base, |acc, index| match images.get(&index) {
                    Some(image) => combine(image.clone(), acc),
                    None => Err(EvalError::domain_error(format!(
                        "Attempted to apply function:\n{}\nto argument {}, which is not in the domain of the function.",
                        format_value(&function),
                        format_value(&index)
                    ))),
                })
        }
        (CommunityOperator::FoldBag, [bag]) => {
            let bag = eval(bag, env, defs)?;
            let copies = function_map("third", "FoldBag", &bag)?;
            copies.into_iter().try_fold(base, |acc, (element, count)| {
                let count = match count {
                    Value::Int(count) if count > 0 => count,
                    other => {
                        return Err(EvalError::domain_error(format!(
                            "The third argument of FoldBag should be a bag, but the count of {} is {}, not an element of Nat",
                            format_value(&element),
                            format_value(&other)
                        )));
                    }
                };
                (0..count).try_fold(acc, |acc, _| combine(acc, element.clone()))
            })
        }
        _ => Err(EvalError::domain_error(format!(
            "CommunityModules operator {operator:?} applied to {} arguments",
            args.len()
        ))),
    }
}

fn function_map(
    position: &str,
    operator: &str,
    function: &Value,
) -> Result<BTreeMap<Value, Value>> {
    super::helpers::function_map(function)?
        .ok_or_else(|| argument_error(position, operator, "a function", function))
}

/// `op(left, right)` for the operator argument `op` of a fold: a two-parameter
/// `LAMBDA` or the name of a two-parameter operator.
fn apply_binary(
    op: &Expr,
    left: Value,
    right: Value,
    env: &mut Env,
    defs: &Definitions,
) -> Result<Value> {
    match op {
        Expr::Lambda(params, body) => match params.as_slice() {
            [first, second] => {
                env.insert(first.clone(), left);
                env.insert(second.clone(), right);
                eval(body, env, defs)
            }
            _ => Err(EvalError::domain_error(format!(
                "the operator argument of a fold takes 2 arguments, not {}",
                params.len()
            ))),
        },
        _ => match operator_call(op, vec![Expr::Lit(left), Expr::Lit(right)]) {
            Some(call) => eval(&call, env, defs),
            None => Err(EvalError::domain_error(
                "the operator argument of a fold must be an operator name or a LAMBDA expression",
            )),
        },
    }
}

/// The environment of the process as a record, read once per run as TLC reads it
/// once when it loads `IOUtils`; names or values that are not Unicode are
/// converted lossily.
fn process_environment() -> &'static Value {
    static ENVIRONMENT: OnceLock<Value> = OnceLock::new();
    ENVIRONMENT.get_or_init(|| {
        Value::record(
            std::env::vars_os()
                .map(|(name, value)| {
                    (
                        Arc::from(name.to_string_lossy().as_ref()),
                        Value::Str(Arc::from(value.to_string_lossy().as_ref())),
                    )
                })
                .collect(),
        )
    })
}

/// The first code unit of each run of ten decimal digits Java's
/// `Character.digit(c, 10)` accepts; `Integer.parseInt` reads UTF-16 code units,
/// so digits outside the Basic Multilingual Plane are not digits to it.
const DECIMAL_DIGIT_ZEROS: [u32; 37] = [
    0x0030, 0x0660, 0x06F0, 0x07C0, 0x0966, 0x09E6, 0x0A66, 0x0AE6, 0x0B66, 0x0BE6, 0x0C66, 0x0CE6,
    0x0D66, 0x0DE6, 0x0E50, 0x0ED0, 0x0F20, 0x1040, 0x1090, 0x17E0, 0x1810, 0x1946, 0x19D0, 0x1A80,
    0x1A90, 0x1B50, 0x1BB0, 0x1C40, 0x1C50, 0xA620, 0xA8D0, 0xA900, 0xA9D0, 0xA9F0, 0xAA50, 0xABF0,
    0xFF10,
];

fn decimal_digit(character: char) -> Option<i64> {
    let code = u32::from(character);
    DECIMAL_DIGIT_ZEROS
        .iter()
        .find(|zero| (**zero..**zero + 10).contains(&code))
        .map(|zero| i64::from(code - zero))
}

/// `Integer.parseInt`: an optional sign followed by at least one decimal digit,
/// denoting a 32-bit integer.
fn parse_int(text: &str) -> Option<i64> {
    let (negative, digits) = match text.chars().next() {
        Some('-') => (true, &text[1..]),
        Some('+') => (false, &text[1..]),
        _ => (false, text),
    };
    if digits.is_empty() {
        return None;
    }
    let magnitude = digits.chars().try_fold(0i64, |value, character| {
        let digit = decimal_digit(character)?;
        value
            .checked_mul(10)?
            .checked_add(digit)
            .filter(|value| *value <= i64::from(i32::MAX) + 1)
    })?;
    let number = if negative { -magnitude } else { magnitude };
    i32::try_from(number).ok().map(i64::from)
}

fn atoi(text: &Value) -> Result<Value> {
    match text {
        Value::Str(digits) => parse_int(digits).map(Value::Int),
        _ => None,
    }
    .ok_or_else(|| {
        EvalError::domain_error(format!(
            "The argument of atoi should be a string, but instead it is: {}",
            format_value(text)
        ))
    })
}

/// A graph argument, checked as the overrides' `toGraph` checks it; its arcs are
/// built only where the override builds them, after the checks it makes first.
struct Graph {
    kind: GraphKind,
    nodes: Arc<BTreeSet<Value>>,
    edges: Arc<BTreeSet<Value>>,
}

struct Arcs {
    successors: Adjacency,
    predecessors: Adjacency,
}

impl Graph {
    fn of(operator: &str, position: &str, kind: GraphKind, graph: &Value) -> Result<Self> {
        let kind_name = match kind {
            GraphKind::Directed => "graph",
            GraphKind::Undirected => "undirected graph",
        };
        let error = |expected: &str| {
            EvalError::domain_error(format!(
                "The {position} argument of {operator} should be a {kind_name} {expected}, but instead it is: {}",
                format_value(graph)
            ))
        };
        let fields = match graph {
            Value::Record(fields) => fields,
            Value::LazyFn(function) => return Err(function_not_enumerable(function)),
            _ => return Err(error("record with a node and an edge field")),
        };
        let set = |name: &str, expected: &str| match fields.get(name) {
            Some(Value::Set(elements)) => Ok(elements.clone()),
            Some(set) if is_infinite(set) => Err(not_enumerable(set)),
            _ => Err(error(expected)),
        };
        Ok(Self {
            kind,
            nodes: set("node", "record whose node field is a set")?,
            edges: set("edge", "record whose edge field is a set")?,
        })
    }

    /// The arcs between nodes: an edge whose endpoint cannot be compared with
    /// the nodes is TLC's error, one whose endpoint is not a node is ignored.
    fn adjacency(&self) -> Result<Arcs> {
        let mut successors = Adjacency::new();
        let mut predecessors = Adjacency::new();
        for edge in self.edges.iter() {
            let Some((from, to)) = endpoints(self.kind, edge)? else {
                continue;
            };
            if !(is_member(&self.nodes, &from)? && is_member(&self.nodes, &to)?) {
                continue;
            }
            if self.kind == GraphKind::Undirected && from != to {
                successors.entry(to.clone()).or_default().push(from.clone());
                predecessors
                    .entry(from.clone())
                    .or_default()
                    .push(to.clone());
            }
            successors.entry(from.clone()).or_default().push(to.clone());
            predecessors.entry(to).or_default().push(from);
        }
        Ok(Arcs {
            successors,
            predecessors,
        })
    }
}

impl Arcs {
    fn simple_paths(&self, nodes: &BTreeSet<Value>) -> BTreeSet<Value> {
        nodes
            .iter()
            .flat_map(|start| self.simple_paths_extending(vec![start.clone()]))
            .collect()
    }

    fn simple_paths_extending(&self, path: Vec<Value>) -> Vec<Value> {
        let last = path.last().cloned();
        let extensions = last
            .and_then(|last| self.successors.get(&last))
            .into_iter()
            .flatten()
            .filter(|next| !path.contains(next))
            .flat_map(|next| {
                let mut longer = path.clone();
                longer.push(next.clone());
                self.simple_paths_extending(longer)
            })
            .collect::<Vec<_>>();
        std::iter::once(Value::tuple(path))
            .chain(extensions)
            .collect()
    }
}

/// The endpoints of `edge`: `<<a, b>>` for a directed graph, `{a, b}` or `{a}`
/// for an undirected one; `None` for any other value, and an error for a function
/// or set that may be one but is not listed.
fn endpoints(kind: GraphKind, edge: &Value) -> Result<Option<(Value, Value)>> {
    match (kind, edge) {
        (GraphKind::Directed, _) => as_pair(edge),
        (GraphKind::Undirected, Value::Set(ends)) if ends.len() <= 2 => Ok(ends
            .first()
            .zip(ends.last())
            .map(|(from, to)| (from.clone(), to.clone()))),
        (GraphKind::Undirected, Value::LazySet(_)) if !is_infinite_set(edge) => {
            Err(not_enumerable(edge))
        }
        (GraphKind::Undirected, _) => Ok(None),
    }
}

/// `value \in nodes` as `\in` decides it: TLC's error when `value` cannot be
/// compared with the nodes, as the overrides' `SetEnumValue.member` raises it.
fn is_member(nodes: &Arc<BTreeSet<Value>>, value: &Value) -> Result<bool> {
    lenient_membership(|| set_contains(nodes, value))
}

fn reachable(start: &Value, adjacency: &Adjacency) -> BTreeSet<Value> {
    let mut visited = BTreeSet::from([start.clone()]);
    let mut frontier = VecDeque::from([start.clone()]);
    while let Some(node) = frontier.pop_front() {
        for next in adjacency.get(&node).into_iter().flatten() {
            if visited.insert(next.clone()) {
                frontier.push_back(next.clone());
            }
        }
    }
    visited
}
