use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::{Arc, OnceLock};

use super::compare::{lenient_membership, set_contains};
use super::error::{EvalError, Result};
use crate::ast::{CommunityOperator, GraphKind, Value};
use crate::checker::format_value;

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
        _ => Err(EvalError::domain_error(format!(
            "CommunityModules operator {operator:?} applied to {} arguments",
            args.len()
        ))),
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
        let Value::Record(fields) = graph else {
            return Err(error("record with a node and an edge field"));
        };
        let Some(Value::Set(nodes)) = fields.get("node") else {
            return Err(error("record whose node field is a set"));
        };
        let Some(Value::Set(edges)) = fields.get("edge") else {
            return Err(error("record whose edge field is a set"));
        };
        Ok(Self {
            kind,
            nodes: nodes.clone(),
            edges: edges.clone(),
        })
    }

    /// The arcs between nodes: an edge whose endpoint cannot be compared with
    /// the nodes is TLC's error, one whose endpoint is not a node is ignored.
    fn adjacency(&self) -> Result<Arcs> {
        let mut successors = Adjacency::new();
        let mut predecessors = Adjacency::new();
        for (from, to) in self
            .edges
            .iter()
            .filter_map(|edge| endpoints(self.kind, edge))
        {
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
/// for an undirected one; `None` for any other value.
fn endpoints(kind: GraphKind, edge: &Value) -> Option<(Value, Value)> {
    match (kind, edge) {
        (GraphKind::Directed, Value::Tuple(pair)) => match pair.as_slice() {
            [from, to] => Some((from.clone(), to.clone())),
            _ => None,
        },
        (GraphKind::Undirected, Value::Set(pair)) if (1..=2).contains(&pair.len()) => {
            let mut ends = pair.iter();
            let from = ends.next()?.clone();
            let to = ends.next().cloned().unwrap_or_else(|| from.clone());
            Some((from, to))
        }
        _ => None,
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
