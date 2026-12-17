use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::{Arc, OnceLock};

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
            Ok(Value::set(graph.simple_paths()))
        }
        (CommunityOperator::AreConnectedIn(kind), [from, to, graph]) => {
            let graph = Graph::of("AreConnectedIn", "third", kind, graph)?;
            Ok(Value::Bool(graph.connects(from, to)))
        }
        (CommunityOperator::IsStronglyConnected, [graph]) => {
            let graph = Graph::of("IsStronglyConnected", "first", GraphKind::Directed, graph)?;
            Ok(Value::Bool(graph.is_strongly_connected()))
        }
        (CommunityOperator::ConnectedComponents, [graph]) => {
            let graph = Graph::of("ConnectedComponents", "first", GraphKind::Undirected, graph)?;
            Ok(Value::set(graph.connected_components()))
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

fn atoi(text: &Value) -> Result<Value> {
    match text {
        Value::Str(digits) => digits
            .parse::<i32>()
            .map(|number| Value::Int(i64::from(number)))
            .map_err(|_| atoi_error(text)),
        other => Err(atoi_error(other)),
    }
}

fn atoi_error(argument: &Value) -> EvalError {
    EvalError::domain_error(format!(
        "The argument of atoi should be a string, but instead it is: {}",
        format_value(argument)
    ))
}

struct Graph {
    nodes: Arc<BTreeSet<Value>>,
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
        let mut successors = Adjacency::new();
        let mut predecessors = Adjacency::new();
        let pairs = edges
            .iter()
            .filter_map(|edge| endpoints(kind, edge))
            .filter(|(from, to)| nodes.contains(from) && nodes.contains(to));
        for (from, to) in pairs {
            if kind == GraphKind::Undirected && from != to {
                successors.entry(to.clone()).or_default().push(from.clone());
                predecessors
                    .entry(from.clone())
                    .or_default()
                    .push(to.clone());
            }
            successors.entry(from.clone()).or_default().push(to.clone());
            predecessors.entry(to).or_default().push(from);
        }
        Ok(Self {
            nodes: nodes.clone(),
            successors,
            predecessors,
        })
    }

    fn connects(&self, from: &Value, to: &Value) -> bool {
        self.nodes.contains(from)
            && self.nodes.contains(to)
            && (from == to || reachable(from, &self.successors).contains(to))
    }

    fn is_strongly_connected(&self) -> bool {
        self.nodes.iter().next().is_none_or(|start| {
            reachable(start, &self.successors).len() == self.nodes.len()
                && reachable(start, &self.predecessors).len() == self.nodes.len()
        })
    }

    fn connected_components(&self) -> BTreeSet<Value> {
        self.nodes
            .iter()
            .map(|node| Value::set(reachable(node, &self.successors)))
            .collect()
    }

    fn simple_paths(&self) -> BTreeSet<Value> {
        self.nodes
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
