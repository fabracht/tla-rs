use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// An infinite set decided by membership rather than enumerated: `Nat` and `Int`
/// and `STRING`, the set of all strings.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IntDomain {
    Nat,
    Int,
    String,
}

impl IntDomain {
    pub fn name(self) -> &'static str {
        match self {
            IntDomain::Nat => "Nat",
            IntDomain::Int => "Int",
            IntDomain::String => "STRING",
        }
    }

    pub fn contains(self, value: &Value) -> bool {
        match (self, value) {
            (IntDomain::Nat, Value::Int(n)) => *n >= 0,
            (IntDomain::Int, Value::Int(_)) | (IntDomain::String, Value::Str(_)) => true,
            _ => false,
        }
    }
}

/// `text` as a TLA+ string literal, with `"`, `\` and the control characters a
/// literal can hold escaped as SANY reads them.
pub fn quote_string(text: &str) -> String {
    let mut quoted = String::with_capacity(text.len() + 2);
    quoted.push('"');
    for c in text.chars() {
        match c {
            '"' => quoted.push_str("\\\""),
            '\\' => quoted.push_str("\\\\"),
            '\n' => quoted.push_str("\\n"),
            '\t' => quoted.push_str("\\t"),
            '\r' => quoted.push_str("\\r"),
            '\u{c}' => quoted.push_str("\\f"),
            c => quoted.push(c),
        }
    }
    quoted.push('"');
    quoted
}

/// A value of TLA+. Values are ordered by kind, then by content, and compared by
/// content; a comparison that the parts of a lazy set or function do not decide is
/// noted ([`crate::lazy_value`]).
#[derive(Debug, Clone)]
pub enum Value {
    Bool(bool),
    Int(i64),
    Str(Arc<str>),
    Model(Arc<str>),
    Set(Arc<BTreeSet<Value>>),
    Fn(Arc<BTreeMap<Value, Value>>),
    Record(Arc<BTreeMap<Arc<str>, Value>>),
    Tuple(Arc<Vec<Value>>),
    IntSet(IntDomain),
    /// An infinite set of integers other than `Nat` and `Int`, such as `Nat \ {0}`.
    InfiniteSet(Arc<crate::integer_set::IntegerSet>),
    /// Any other set built from an infinite set, such as `{n \in Nat : n > 5}`.
    LazySet(Arc<crate::lazy_value::LazySet>),
    /// A function whose domain is not enumerated, such as `[n \in Nat |-> 0]`.
    LazyFn(Arc<crate::lazy_value::LazyFunction>),
}

impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Value::Bool(l), Value::Bool(r)) => l == r,
            (Value::Int(l), Value::Int(r)) => l == r,
            (Value::Str(l), Value::Str(r)) | (Value::Model(l), Value::Model(r)) => l == r,
            (Value::Set(l), Value::Set(r)) => l == r,
            (Value::Fn(l), Value::Fn(r)) => l == r,
            (Value::Record(l), Value::Record(r)) => l == r,
            (Value::Tuple(l), Value::Tuple(r)) => l == r,
            (Value::IntSet(l), Value::IntSet(r)) => l == r,
            (Value::InfiniteSet(l), Value::InfiniteSet(r)) => l == r,
            (Value::LazySet(_) | Value::LazyFn(_), _)
            | (_, Value::LazySet(_) | Value::LazyFn(_)) => {
                crate::lazy_value::compare_lazy(self, other).is_eq()
            }
            _ => false,
        }
    }
}

impl Eq for Value {}

impl PartialOrd for Value {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// The order of two shared values: one is equal to itself without comparing its parts.
fn order_shared<T: Ord + ?Sized>(left: &Arc<T>, right: &Arc<T>) -> std::cmp::Ordering {
    match Arc::ptr_eq(left, right) {
        true => std::cmp::Ordering::Equal,
        false => left.cmp(right),
    }
}

impl Ord for Value {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        match (self, other) {
            (Value::Bool(l), Value::Bool(r)) => l.cmp(r),
            (Value::Int(l), Value::Int(r)) => l.cmp(r),
            (Value::Str(l), Value::Str(r)) | (Value::Model(l), Value::Model(r)) => {
                order_shared(l, r)
            }
            (Value::Set(l), Value::Set(r)) => order_shared(l, r),
            (Value::Fn(l), Value::Fn(r)) => order_shared(l, r),
            (Value::Record(l), Value::Record(r)) => order_shared(l, r),
            (Value::Tuple(l), Value::Tuple(r)) => order_shared(l, r),
            (Value::IntSet(l), Value::IntSet(r)) => l.cmp(r),
            (Value::InfiniteSet(l), Value::InfiniteSet(r)) => l.cmp(r),
            (Value::LazySet(_) | Value::LazyFn(_), _)
            | (_, Value::LazySet(_) | Value::LazyFn(_)) => {
                crate::lazy_value::compare_lazy(self, other)
            }
            _ => self.rank().cmp(&other.rank()),
        }
    }
}

impl std::hash::Hash for Value {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.rank().hash(state);
        match self {
            Value::Bool(b) => b.hash(state),
            Value::Int(n) => n.hash(state),
            Value::Str(text) | Value::Model(text) => text.hash(state),
            Value::Set(elements) => elements.hash(state),
            Value::Fn(map) => map.hash(state),
            Value::Record(fields) => fields.hash(state),
            Value::Tuple(elements) => elements.hash(state),
            Value::IntSet(domain) => domain.hash(state),
            Value::InfiniteSet(set) => set.hash(state),
            Value::LazySet(_) | Value::LazyFn(_) => {}
        }
    }
}

impl Value {
    /// The place of the kind of the value in the order of values.
    pub(crate) fn rank(&self) -> isize {
        match self {
            Value::Bool(_) => 0,
            Value::Int(_) => 1,
            Value::Str(_) => 2,
            Value::Model(_) => 3,
            Value::Set(_) => 4,
            Value::Fn(_) => 5,
            Value::Record(_) => 6,
            Value::Tuple(_) => 7,
            Value::IntSet(_) => 8,
            Value::InfiniteSet(_) => 9,
            Value::LazySet(_) => 10,
            Value::LazyFn(_) => 11,
        }
    }

    pub fn set(s: BTreeSet<Value>) -> Self {
        Value::Set(Arc::new(s))
    }

    pub fn func(m: BTreeMap<Value, Value>) -> Self {
        if is_seq_domain(&m) {
            return Value::Tuple(Arc::new(m.into_values().collect()));
        }
        if is_rec_domain(&m) {
            let fields = m
                .into_iter()
                .map(|(k, v)| match k {
                    Value::Str(s) => (s, v),
                    _ => unreachable!("is_rec_domain guarantees every key is Str"),
                })
                .collect();
            return Value::Record(Arc::new(fields));
        }
        Value::Fn(Arc::new(m))
    }

    pub fn record(m: BTreeMap<Arc<str>, Value>) -> Self {
        if m.is_empty() {
            return Value::Tuple(Arc::new(Vec::new()));
        }
        Value::Record(Arc::new(m))
    }

    pub fn tuple(v: Vec<Value>) -> Self {
        Value::Tuple(Arc::new(v))
    }

    pub fn is_function(&self) -> bool {
        matches!(
            self,
            Value::Fn(_) | Value::Record(_) | Value::Tuple(_) | Value::LazyFn(_)
        )
    }

    pub fn as_function(&self) -> AsFunction<'_> {
        match self {
            Value::Fn(f) => AsFunction::Listed(Cow::Borrowed(f)),
            Value::Record(r) => AsFunction::Listed(Cow::Owned(
                r.iter()
                    .map(|(k, v)| (Value::Str(k.clone()), v.clone()))
                    .collect(),
            )),
            Value::Tuple(t) => AsFunction::Listed(Cow::Owned(
                t.iter()
                    .enumerate()
                    .map(|(i, v)| (Value::Int(i as i64 + 1), v.clone()))
                    .collect(),
            )),
            Value::LazyFn(function) => AsFunction::Unlisted(function),
            Value::Bool(_)
            | Value::Int(_)
            | Value::Str(_)
            | Value::Model(_)
            | Value::Set(_)
            | Value::IntSet(_)
            | Value::InfiniteSet(_)
            | Value::LazySet(_) => AsFunction::NotAFunction,
        }
    }

    /// The set that is the domain of a function, tuple or record.
    pub fn function_domain(&self) -> Option<Value> {
        match self.as_function() {
            AsFunction::Listed(map) => Some(Value::set(map.keys().cloned().collect())),
            AsFunction::Unlisted(function) => Some(function.domain.clone()),
            AsFunction::NotAFunction => None,
        }
    }
}

/// What a value is as a function.
#[derive(Debug)]
pub enum AsFunction<'a> {
    /// A function, tuple or record, as its value at each element of its domain.
    Listed(Cow<'a, BTreeMap<Value, Value>>),
    /// A function whose domain is not a list of elements.
    Unlisted(&'a crate::lazy_value::LazyFunction),
    NotAFunction,
}

fn is_seq_domain(m: &BTreeMap<Value, Value>) -> bool {
    let n = m.len();
    if n == 0 {
        return true;
    }
    matches!(m.keys().next(), Some(Value::Int(1)))
        && matches!(m.keys().next_back(), Some(Value::Int(k)) if *k == n as i64)
}

fn is_rec_domain(m: &BTreeMap<Value, Value>) -> bool {
    !m.is_empty()
        && matches!(m.keys().next(), Some(Value::Str(_)))
        && matches!(m.keys().next_back(), Some(Value::Str(_)))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Quantifier {
    Forall,
    Exists,
    TemporalForall,
    TemporalExists,
}

impl std::fmt::Display for Quantifier {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Quantifier::Forall => "\\A",
            Quantifier::Exists => "\\E",
            Quantifier::TemporalForall => "\\AA",
            Quantifier::TemporalExists => "\\EE",
        })
    }
}

/// An operator of the standard module `TLCExt` that TLC implements in Java and
/// tla-rs implements natively; the parser gives it the body of the definition of
/// that name in a module named `TLCExt`, as TLC's Java override replaces it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TlcExtOperator {
    /// `Trace`: the states, as records of the variables, from an initial state to
    /// the current one along the path the search reached it by.
    Trace,
    /// `TLCGetOrDefault(key, default)`: the `TLCSet` register `key`, or `default`
    /// when it was never set or `key` names no register.
    GetOrDefault,
    /// `TLCModelValue(str)`: the model value named `str`.
    ModelValue,
    /// `TLCDefer(expression)`: `TRUE`. TLC defers `expression` to the successor
    /// its simulation mode picks and never evaluates it when model checking, so
    /// its argument is not evaluated.
    Defer,
}

impl TlcExtOperator {
    /// The operator that the definition `name` with `arity` parameters of the
    /// module `TLCExt` is.
    pub fn of_definition(name: &str, arity: usize) -> Option<Self> {
        match (name, arity) {
            ("Trace", 0) => Some(Self::Trace),
            ("TLCGetOrDefault", 2) => Some(Self::GetOrDefault),
            ("TLCModelValue", 1) => Some(Self::ModelValue),
            ("TLCDefer", 1) => Some(Self::Defer),
            _ => None,
        }
    }
}

/// Whether a CommunityModules graph has ordered edges `<<a, b>>` (module `Graphs`)
/// or unordered edges `{a, b}` (module `UndirectedGraphs`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum GraphKind {
    Directed,
    Undirected,
}

/// An operator of a CommunityModules module that TLC evaluates through a Java
/// override in `modules.jar` (`tlc2.overrides.Graphs`, `UndirectedGraphs`,
/// `IOUtils`, `FiniteSetsExt`, `Functions`, `SequencesExt`, `BagsExt`,
/// `DyadicRationals`) because
/// its TLA+ definition cannot be enumerated, is too slow, or computes another
/// value (the folds' order, `Contains` evaluating both arguments); the parser
/// gives it the body of the definition of that name in the module of that name.
///
/// A graph is a record with a set field `node` and a set field `edge`; edges that
/// are not a pair of nodes (`<<a, b>>` directed, `{a, b}` or `{a}` undirected) are
/// ignored, as the overrides ignore them.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CommunityOperator {
    /// `SimplePath(G)`: every non-empty sequence of distinct nodes along edges.
    SimplePath(GraphKind),
    /// `AreConnectedIn(m, n, G)`: `m` and `n` are nodes and `n` is reachable from
    /// `m`.
    AreConnectedIn(GraphKind),
    /// `IsStronglyConnected(G)` of `Graphs`: every node reaches every node.
    IsStronglyConnected,
    /// `ConnectedComponents(G)` of `UndirectedGraphs`: the set of the node sets of
    /// the connected components.
    ConnectedComponents,
    /// `IOEnv` of `IOUtils`: the record of the process environment variables,
    /// names to string values.
    IoEnv,
    /// `atoi(str)` of `IOUtils`: the 32-bit integer the string denotes.
    Atoi,
    /// `FoldSet(op, base, S)` of `FiniteSetsExt`: `op(x, acc)` over the elements
    /// of `S` in order, from `base`.
    FoldSet,
    /// `FoldFunction(op, base, f)` of `Functions`: `op(f[x], acc)` over `DOMAIN f`
    /// in order, from `base`.
    FoldFunction,
    /// `FoldFunctionOnSet(op, base, f, S)` of `Functions`: `op(f[x], acc)` over
    /// `S` in order, from `base`.
    FoldFunctionOnSet,
    /// `FoldSeq(op, base, s)` of `SequencesExt`: `FoldFunction(op, base, s)`.
    FoldSeq,
    /// `FoldBag(op, base, B)` of `BagsExt`: `op(acc, x)` once per copy of each
    /// element `x` of `DOMAIN B` in order, from `base`.
    FoldBag,
    /// `SetToSeq(S)` of `SequencesExt`: the elements of `S` in order.
    SetToSeq,
    /// `Contains(s, e)` of `SequencesExt`: `e` is an element of the sequence `s`,
    /// both evaluated.
    Contains,
    /// `Reduce(p)` of `DyadicRationals`: the record `p` with `num` and `den`
    /// divided by their greatest common divisor, `p` itself when that is 1, as
    /// TLC's override computes it (the module's definition takes the maximum of
    /// the common divisors, each found by a search over `1..den`).
    Reduce,
    /// An operator whose Java override reads or writes files, runs processes or
    /// computes a value its TLA+ definition does not (`TRUE`, an unbounded
    /// `CHOOSE`, a placeholder record): evaluating it is an error naming it.
    Unsupported(UnsupportedCommunityOperator),
}

impl CommunityOperator {
    /// Whether its first argument is an operator, which it applies.
    pub(crate) fn applies_first_argument(self) -> bool {
        matches!(
            self,
            Self::FoldSet
                | Self::FoldFunction
                | Self::FoldFunctionOnSet
                | Self::FoldSeq
                | Self::FoldBag
        )
    }
}

/// A CommunityModules operator tla-rs does not evaluate: its module and name.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct UnsupportedCommunityOperator {
    pub module: &'static str,
    pub name: &'static str,
}

/// The CommunityModules operators TLC evaluates only through a Java override that
/// tla-rs lacks: module, name and arity.
const UNSUPPORTED_COMMUNITY_OPERATORS: [(&str, &str, usize); 23] = [
    ("CBOR", "ToCBOR", 1),
    ("CBOR", "FromCBOR", 1),
    ("CBOR", "CBORSerialize", 2),
    ("CBOR", "CBORDeserialize", 1),
    ("CSV", "CSVWrite", 3),
    ("CSV", "CSVWriteRecord", 4),
    ("CSV", "CSVRead", 3),
    ("CSV", "CSVRecords", 1),
    ("GraphViz", "DotDiGraph", 3),
    ("IOUtils", "IOSerialize", 3),
    ("IOUtils", "IODeserialize", 2),
    ("IOUtils", "Serialize", 3),
    ("IOUtils", "Deserialize", 2),
    ("IOUtils", "IOExec", 1),
    ("IOUtils", "IOEnvExec", 2),
    ("IOUtils", "IOExecTemplate", 2),
    ("IOUtils", "IOEnvExecTemplate", 3),
    ("Statistics", "ChiSquare", 3),
    ("SVG", "SVGElemToString", 1),
    ("SVG", "NodeOfRingNetwork", 5),
    ("SVG", "NodesOfDirectedMultiGraph", 3),
    ("SVG", "PointOnLine", 3),
    ("VectorClocks", "CausalOrder", 4),
];

impl CommunityOperator {
    /// The operator that the definition `name` with `arity` parameters of the
    /// module `module` is.
    pub fn of_definition(module: &str, name: &str, arity: usize) -> Option<Self> {
        use GraphKind::{Directed, Undirected};
        match (module, name, arity) {
            ("Graphs", "SimplePath", 1) => Some(Self::SimplePath(Directed)),
            ("Graphs", "AreConnectedIn", 3) => Some(Self::AreConnectedIn(Directed)),
            ("Graphs", "IsStronglyConnected", 1) => Some(Self::IsStronglyConnected),
            ("UndirectedGraphs", "SimplePath", 1) => Some(Self::SimplePath(Undirected)),
            ("UndirectedGraphs", "AreConnectedIn", 3) => Some(Self::AreConnectedIn(Undirected)),
            ("UndirectedGraphs", "ConnectedComponents", 1) => Some(Self::ConnectedComponents),
            ("IOUtils", "IOEnv", 0) => Some(Self::IoEnv),
            ("IOUtils", "atoi", 1) => Some(Self::Atoi),
            ("FiniteSetsExt", "FoldSet", 3) => Some(Self::FoldSet),
            ("Functions", "FoldFunction", 3) => Some(Self::FoldFunction),
            ("Functions", "FoldFunctionOnSet", 4) => Some(Self::FoldFunctionOnSet),
            ("SequencesExt", "FoldSeq", 3) => Some(Self::FoldSeq),
            ("BagsExt", "FoldBag", 3) => Some(Self::FoldBag),
            ("SequencesExt", "SetToSeq", 1) => Some(Self::SetToSeq),
            ("SequencesExt", "Contains", 2) => Some(Self::Contains),
            ("DyadicRationals", "Reduce", 1) => Some(Self::Reduce),
            _ => UNSUPPORTED_COMMUNITY_OPERATORS
                .iter()
                .find(|unsupported| **unsupported == (module, name, arity))
                .map(|(module, name, _)| {
                    Self::Unsupported(UnsupportedCommunityOperator { module, name })
                }),
        }
    }
}

/// The shape of a bound tuple of names: `<<x, y>>`, or `<<x, <<y, z>>>>`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum TuplePattern {
    Name,
    Tuple(Vec<TuplePattern>),
}

impl std::fmt::Display for TuplePattern {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let TuplePattern::Tuple(parts) = self else {
            return f.write_str("_");
        };
        f.write_str("<<")?;
        for (index, part) in parts.iter().enumerate() {
            if index > 0 {
                f.write_str(", ")?;
            }
            write!(f, "{part}")?;
        }
        f.write_str(">>")
    }
}

/// What a value that is not a tuple of the pattern's shape is to the expression
/// that binds the pattern.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Unmatched {
    /// Not one of the values bound, as in a quantifier, `CHOOSE` or
    /// `{<<x, y>> \in S : P}`, whose definitions range over the tuples in `S`.
    Skipped,
    /// A value that leaves the names without a specified value, as in
    /// `{e : <<x, y>> \in S}` and `[<<x, y>> \in S |-> e]`, whose definitions
    /// range over all of `S`.
    Unspecified,
}

/// The name `@` has in the environment: [`Expr::OldValue`] reads the value it is
/// bound to, that of the innermost `EXCEPT` update around it.
pub(crate) const OLD_VALUE: &str = "@";

/// A name for the value that `@` has in one `EXCEPT` update, the `number`-th of `module`.
pub(crate) fn old_value_name(module: &str, number: u64) -> Arc<str> {
    Arc::from(format!("{OLD_VALUE}{module}{OLD_VALUE}{number}"))
}

/// Whether `name` is an [`old_value_name`].
pub(crate) fn is_old_value_name(name: &str) -> bool {
    name.starts_with(OLD_VALUE)
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Expr {
    Lit(Value),
    Unparsed(Arc<UnparsedDefinition>),
    Var(Arc<str>),
    Prime(Arc<str>),
    OldValue,

    And(Box<Expr>, Box<Expr>),
    Or(Box<Expr>, Box<Expr>),
    Not(Box<Expr>),
    Implies(Box<Expr>, Box<Expr>),
    Equiv(Box<Expr>, Box<Expr>),
    Eq(Box<Expr>, Box<Expr>),
    Neq(Box<Expr>, Box<Expr>),
    In(Box<Expr>, Box<Expr>),
    NotIn(Box<Expr>, Box<Expr>),

    Add(Box<Expr>, Box<Expr>),
    Sub(Box<Expr>, Box<Expr>),
    Mul(Box<Expr>, Box<Expr>),
    Div(Box<Expr>, Box<Expr>),
    Mod(Box<Expr>, Box<Expr>),
    Exp(Box<Expr>, Box<Expr>),
    Neg(Box<Expr>),
    BitwiseAnd(Box<Expr>, Box<Expr>),
    TransitiveClosure(Box<Expr>),
    ReflexiveTransitiveClosure(Box<Expr>),
    ActionCompose(Box<Expr>, Box<Expr>),
    Lt(Box<Expr>, Box<Expr>),
    Le(Box<Expr>, Box<Expr>),
    Gt(Box<Expr>, Box<Expr>),
    Ge(Box<Expr>, Box<Expr>),

    SetEnum(Vec<Expr>),
    SetRange(Box<Expr>, Box<Expr>),
    SetFilter(Arc<str>, Box<Expr>, Box<Expr>),
    SetMap(Arc<str>, Box<Expr>, Box<Expr>),
    Union(Box<Expr>, Box<Expr>),
    Intersect(Box<Expr>, Box<Expr>),
    SetMinus(Box<Expr>, Box<Expr>),
    Cartesian(Vec<Expr>),
    Subset(Box<Expr>, Box<Expr>),
    Powerset(Box<Expr>),
    Cardinality(Box<Expr>),
    IsFiniteSet(Box<Expr>),
    BigUnion(Box<Expr>),

    Exists(Arc<str>, Box<Expr>, Box<Expr>),
    Forall(Arc<str>, Box<Expr>, Box<Expr>),
    Choose(Arc<str>, Box<Expr>, Box<Expr>),
    ChooseUnbounded(Arc<str>, Box<Expr>),
    Unbounded(Quantifier, Arc<str>),

    FnApp(Box<Expr>, Box<Expr>),
    FnDef(Arc<str>, Box<Expr>, Box<Expr>),
    FnCall(Arc<str>, Vec<Expr>),
    Lambda(Vec<Arc<str>>, Box<Expr>),
    FnMerge(Box<Expr>, Box<Expr>),
    SingleFn(Box<Expr>, Box<Expr>),
    CustomOp(Arc<str>, Box<Expr>, Box<Expr>),
    Except(Box<Expr>, Vec<(Vec<Expr>, Expr)>),
    Domain(Box<Expr>),
    FunctionSet(Box<Expr>, Box<Expr>),

    RecordLit(Vec<(Arc<str>, Expr)>),
    RecordSet(Vec<(Arc<str>, Expr)>),
    RecordAccess(Box<Expr>, Arc<str>),

    TupleLit(Vec<Expr>),
    TupleAccess(Box<Expr>, usize),
    /// Whether a value is a tuple of the pattern's shape. The sets are what the
    /// expression that binds the pattern binds its later names over: when one of
    /// them is empty it binds nothing, whatever this value is, and a test that would
    /// be an error is FALSE.
    MatchesTuple(Box<Expr>, Box<TuplePattern>, Unmatched, Vec<Arc<Expr>>),

    Len(Box<Expr>),
    Head(Box<Expr>),
    Tail(Box<Expr>),
    Append(Box<Expr>, Box<Expr>),
    Concat(Box<Expr>, Box<Expr>),
    SubSeq(Box<Expr>, Box<Expr>, Box<Expr>),
    SelectSeq(Box<Expr>, Box<Expr>),
    SeqSet(Box<Expr>),
    Print(Box<Expr>, Box<Expr>),
    PrintT(Box<Expr>),
    Assert(Box<Expr>, Box<Expr>),
    JavaTime,
    SystemTime,
    Permutations(Box<Expr>),
    SortSeq(Box<Expr>, Box<Expr>),
    TLCToString(Box<Expr>),
    RandomElement(Box<Expr>),
    TLCGet(Box<Expr>),
    TLCSet(Box<Expr>, Box<Expr>),
    Any,
    TLCEval(Box<Expr>),
    TLCExt(TlcExtOperator, Vec<Expr>),
    Community(CommunityOperator, Vec<Expr>),

    IsABag(Box<Expr>),
    BagToSet(Box<Expr>),
    SetToBag(Box<Expr>),
    BagIn(Box<Expr>, Box<Expr>),
    EmptyBag,
    BagAdd(Box<Expr>, Box<Expr>),
    BagSub(Box<Expr>, Box<Expr>),
    BagUnion(Box<Expr>),
    SqSubseteq(Box<Expr>, Box<Expr>),
    SubBag(Box<Expr>),
    BagOfAll(Box<Expr>, Box<Expr>),
    BagCardinality(Box<Expr>),
    CopiesIn(Box<Expr>, Box<Expr>),

    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Let(Arc<str>, Box<Expr>, Box<Expr>),
    Case(Vec<(Expr, Expr)>),

    Unchanged(Vec<Arc<str>>),

    Always(Box<Expr>),
    Eventually(Box<Expr>),
    LeadsTo(Box<Expr>, Box<Expr>),
    WeakFairness(Box<Expr>, Box<Expr>),
    StrongFairness(Box<Expr>, Box<Expr>),
    BoxAction(Box<Expr>, Box<Expr>),
    DiamondAction(Box<Expr>, Box<Expr>),
    EnabledOp(Box<Expr>),
    /// `ENABLED A` written in an instanced module: as in TLA+, `ENABLED` binds
    /// the instanced module's own variables, not those of the expressions the
    /// instance maps them to. Each pair names one of them, by a fresh name or by
    /// the name of the state variable it shares its name with, and the
    /// expression giving its value in the current state; `A` refers to these
    /// names, and its steps may give them any next value.
    InstanceEnabled(Vec<(Arc<str>, Expr)>, Box<Expr>),

    QualifiedCall(Box<Expr>, Arc<str>, Vec<Expr>),

    LabeledAction(Arc<str>, Box<Expr>),

    /// What a constant stands for that the cfg replaces by a definition whose value changes
    /// during the search: its name, and the definition, evaluated at each use.
    ReplacedConstant(Arc<str>, Box<Expr>),

    /// The body of a definition without parameters that is a constant and makes a random
    /// choice: it has one value for the whole run. The first part tells the definition from
    /// others. The second, [`INSTANCE_NAME`] or what stands for it, tells the copies of the
    /// definition in the instances of the module from one another.
    RandomConstant(Arc<str>, Box<Expr>, Box<Expr>),
}

/// The value of each name in scope, in the order the names were bound.
#[derive(Clone, Debug)]
pub struct Env {
    entries: Vec<(Arc<str>, Value)>,
    /// The [signature](crate::intern::signature) of each name, apart from the entries so that
    /// a name is looked for among adjacent numbers.
    signatures: Vec<u64>,
}

impl Default for Env {
    fn default() -> Self {
        Self::new()
    }
}

impl Env {
    pub fn new() -> Self {
        Self {
            entries: Vec::new(),
            signatures: Vec::new(),
        }
    }

    pub fn with_capacity(cap: usize) -> Self {
        Self {
            entries: Vec::with_capacity(cap),
            signatures: Vec::with_capacity(cap),
        }
    }

    /// Where `key` is bound. The keys are distinct, so the search runs from the
    /// latest binding, which a bound variable or parameter usually is.
    fn position(&self, key: &Arc<str>) -> Option<usize> {
        const LATEST: usize = 4;
        let earlier = self.entries.len().saturating_sub(LATEST);
        let is_key = |(name, _): &(Arc<str>, Value)| Arc::ptr_eq(name, key);
        if let Some(index) = self.entries[earlier..].iter().rposition(is_key) {
            return Some(earlier + index);
        }
        let signature = crate::intern::signature(key);
        let mut end = self.signatures.len();
        while let Some(index) = last_index_of(&self.signatures[..end], signature) {
            let name = &self.entries[index].0;
            if Arc::ptr_eq(name, key) || name == key {
                return Some(index);
            }
            end = index;
        }
        None
    }

    /// Where `key` is bound, looked for first at `expected`: names that are bound in turn, as
    /// the variables of a state are, stand next to each other.
    fn position_from(&self, expected: usize, key: &Arc<str>) -> Option<usize> {
        match self.entries.get(expected) {
            Some((name, _)) if Arc::ptr_eq(name, key) => Some(expected),
            _ => self.position(key),
        }
    }

    /// The value of each of `names`.
    pub(crate) fn values_of<'a>(
        &'a self,
        names: &'a [Arc<str>],
    ) -> impl Iterator<Item = Option<&'a Value>> {
        let mut expected = 0;
        names.iter().map(move |name| {
            let index = self.position_from(expected, name)?;
            expected = index + 1;
            Some(&self.entries[index].1)
        })
    }

    /// The value of each of `names`, when they all have one. The vector is kept in a state, so it
    /// takes no more memory than they need.
    pub(crate) fn all_values_of(&self, names: &[Arc<str>]) -> Option<Vec<Value>> {
        let mut values = Vec::with_capacity(names.len());
        for value in self.values_of(names) {
            values.push(value?.clone());
        }
        Some(values)
    }

    /// Binds `key`, which has no value, to `value`.
    pub(crate) fn bind_new(&mut self, key: Arc<str>, value: Value) {
        debug_assert!(self.position(&key).is_none(), "{key} has a value");
        self.signatures.push(crate::intern::signature(&key));
        self.entries.push((key, value));
    }

    /// Binds each of `names` to its value among `values`.
    pub(crate) fn bind_each(&mut self, names: &[Arc<str>], values: &[Value]) {
        let mut expected = 0;
        for (name, value) in names.iter().zip(values) {
            let index = match self.position_from(expected, name) {
                Some(index) => {
                    self.entries[index].1 = value.clone();
                    index
                }
                None => {
                    self.bind_new(name.clone(), value.clone());
                    self.entries.len() - 1
                }
            };
            expected = index + 1;
        }
    }

    pub fn get(&self, key: &Arc<str>) -> Option<&Value> {
        self.position(key).map(|index| &self.entries[index].1)
    }

    pub fn insert(&mut self, key: Arc<str>, value: Value) -> Option<Value> {
        match self.position(&key) {
            Some(index) => Some(std::mem::replace(&mut self.entries[index].1, value)),
            None => {
                self.bind_new(key, value);
                None
            }
        }
    }

    pub fn remove(&mut self, key: &Arc<str>) -> Option<Value> {
        let index = self.position(key)?;
        self.signatures.remove(index);
        Some(self.entries.remove(index).1)
    }

    pub fn contains_key(&self, key: &Arc<str>) -> bool {
        self.position(key).is_some()
    }

    pub fn keys(&self) -> impl Iterator<Item = &Arc<str>> {
        self.entries.iter().map(|(k, _)| k)
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn iter(&self) -> impl Iterator<Item = (&Arc<str>, &Value)> {
        self.entries.iter().map(|(k, v)| (k, v))
    }
}

impl<'a> IntoIterator for &'a Env {
    type Item = (&'a Arc<str>, &'a Value);
    type IntoIter = std::iter::Map<
        std::slice::Iter<'a, (Arc<str>, Value)>,
        fn(&'a (Arc<str>, Value)) -> (&'a Arc<str>, &'a Value),
    >;

    fn into_iter(self) -> Self::IntoIter {
        self.entries.iter().map(|(k, v)| (k, v))
    }
}

impl IntoIterator for Env {
    type Item = (Arc<str>, Value);
    type IntoIter = std::vec::IntoIter<(Arc<str>, Value)>;

    fn into_iter(self) -> Self::IntoIter {
        self.entries.into_iter()
    }
}

impl FromIterator<(Arc<str>, Value)> for Env {
    fn from_iter<I: IntoIterator<Item = (Arc<str>, Value)>>(iter: I) -> Self {
        let entries: Vec<(Arc<str>, Value)> = iter.into_iter().collect();
        debug_assert!(
            {
                let mut seen = std::collections::HashSet::new();
                entries.iter().all(|(k, _)| seen.insert(&**k))
            },
            "Env::from_iter called with duplicate keys"
        );
        let signatures = entries
            .iter()
            .map(|(name, _)| crate::intern::signature(name))
            .collect();
        Self {
            entries,
            signatures,
        }
    }
}

/// The index of the last of `signatures` that is `wanted`. Those of a chunk are compared
/// together, which the compiler does several at a time.
fn last_index_of(signatures: &[u64], wanted: u64) -> Option<usize> {
    const TOGETHER: usize = 8;
    let mut end = signatures.len();
    while let Some(chunk) = signatures[..end].last_chunk::<TOGETHER>() {
        if chunk
            .iter()
            .fold(false, |found, &one| found | (one == wanted))
        {
            break;
        }
        end -= TOGETHER;
    }
    signatures[..end].iter().rposition(|&one| one == wanted)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct State {
    pub values: Vec<Value>,
}

impl std::hash::Hash for State {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        for value in &self.values {
            state.write_u64(crate::shared_values::hash_of(value));
        }
    }
}

#[derive(Debug, Clone)]
pub struct InstanceDecl {
    pub alias: Option<Arc<str>>,
    pub params: Vec<Arc<str>>,
    pub module_name: Arc<str>,
    pub substitutions: Vec<(Arc<str>, Expr)>,
    pub local: bool,
    /// The line and column of the module's name in the `INSTANCE`.
    pub site: (usize, usize),
}

impl InstanceDecl {
    /// Whether the module writes the instance, and does not have it for what a module it imports
    /// needs.
    pub(crate) fn is_written(&self) -> bool {
        self.site != (0, 0)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FairnessConstraint {
    Weak(Expr, Expr),
    Strong(Expr, Expr),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Transition {
    pub state: State,
    pub action: Option<Arc<str>>,
}

pub type DefinitionMap = BTreeMap<Arc<str>, (Vec<Arc<str>>, Arc<Expr>)>;

/// The key under which the instance `alias` keeps its definition `name`, which
/// no name in an environment can take (`.` is not part of an identifier).
pub fn instance_key(alias: &str, name: &str) -> Arc<str> {
    format!("{alias}.{name}").into()
}

/// Whether `alias` is the one the parser gives a `LET L == INSTANCE M`, or that of an
/// instance named inside the module such an instance makes (`L!J`), which reads what the
/// `WITH` expressions of `L` read.
pub fn is_let_instance_alias(alias: &str) -> bool {
    alias.contains('@') && !is_old_value_name(alias)
}

/// The name that a `LET` gives the instance that the parser calls `alias`, and `None` for any
/// other instance.
pub(crate) fn let_instance_name(alias: &str) -> Option<&str> {
    if !is_let_instance_alias(alias) || alias.contains('!') {
        return None;
    }
    alias.split_once('@').map(|(name, _)| name)
}

const USED_SUFFIX: &str = "$used";

/// The alias by which the definitions of a module reach its named instance
/// `alias` when a direct `L!J!Op` through a `LET L == INSTANCE` reaches it by
/// `alias` ([`shows_written_definitions`]).
pub fn used_alias(alias: &str) -> Arc<str> {
    format!("{alias}{USED_SUFFIX}").into()
}

/// Whether `alias` is an instance that [`used_alias`] adds for the uses in a
/// module.
pub fn is_used_alias(alias: &str) -> bool {
    alias.split('!').any(|part| part.ends_with(USED_SUFFIX))
}

/// Whether `alias` is the path of a `LET L == INSTANCE M` or of a named instance
/// reached directly through one, `L!J`. TLC makes the definitions such a path
/// names when it evaluates the `LET`, after it has replaced those of the modules
/// as the cfg says, so it shows them as written, while the uses inside `M` were
/// replaced.
pub fn shows_written_definitions(alias: &str) -> bool {
    let mut after_let = alias.rsplit('!').skip_while(|part| !part.contains('@'));
    let depth = alias.split('!').count() - after_let.clone().count();
    after_let.next().is_some() && !alias.rsplit('!').take(depth).any(|part| part.contains('$'))
}

pub fn instance_display(alias: &str) -> String {
    alias
        .replace(&*infix_key("!!"), "")
        .split('!')
        .map(|part| part.strip_suffix(USED_SUFFIX).unwrap_or(part))
        .map(|part| part.split(['@', '#']).next().unwrap_or(part))
        .map(|part| {
            let part = without_local_mark(part);
            crate::substitution::InstanceAbstraction::written_key(&part).to_string()
        })
        .collect::<Vec<_>>()
        .join("!")
}

const LOCAL_MARK: &str = "$LOCAL ";

/// The key of `name`, a definition or named instance that `module` declares
/// `LOCAL`, where the definitions of `module` are kept beside those of a module
/// that does not see it: a name no source can have.
pub(crate) fn local_key(name: &str, module: &str) -> Arc<str> {
    format!("{name}{LOCAL_MARK}{}", module.replace(['!', '.'], " ")).into()
}

const AROUND: &str = " around";

/// The name that a module nested in `module` has for what `name` means there, where `name` means
/// something else in the nested one, which has it from a module that it extends.
pub(crate) fn around_key(name: &str, module: &str) -> Arc<str> {
    local_key(name, &format!("{module}{AROUND}"))
}

/// The name that `key` is the [`around_key`] of, and the module.
pub(crate) fn name_around(key: &str) -> Option<(Arc<str>, Arc<str>)> {
    let (name, module) = key.strip_suffix(AROUND)?.split_once(LOCAL_MARK)?;
    Some((name.into(), module.replace(' ', "!").into()))
}

/// Whether `name` is a [`local_key`].
pub(crate) fn is_local_key(name: &str) -> bool {
    name.contains(LOCAL_MARK)
}

/// Whether `key` is the [`local_key`] of `name` in some module.
pub(crate) fn is_local_key_of(key: &str, name: &str) -> bool {
    key.strip_prefix(name)
        .is_some_and(|rest| rest.starts_with(LOCAL_MARK))
}

/// `name` with each [`local_key`] in it, such as the instance of an
/// [`instance_key`], as its module writes it.
fn without_local_mark(name: &str) -> Cow<'_, str> {
    let Some((written, rest)) = name.split_once(LOCAL_MARK) else {
        return Cow::Borrowed(name);
    };
    match rest.find(['.', '!']) {
        Some(end) => Cow::Owned(format!("{written}{}", without_local_mark(&rest[end..]))),
        None => Cow::Borrowed(written),
    }
}

/// The name the definition under `key` is written by: `key` without the
/// instance of an [`instance_key`] and without the suffix of an abstract copy
/// ([`crate::substitution::InstanceAbstraction::abstract_key`]).
pub fn definition_display(key: &str) -> Cow<'_, str> {
    let key = crate::substitution::InstanceAbstraction::written_key(key);
    let name = match key.split_once('.') {
        Some((alias, name)) if alias.starts_with(|c: char| c.is_ascii_alphabetic()) => name,
        _ => key,
    };
    local_name_shown(name)
}

/// [`name_shown`] of `name` [`without_local_mark`].
fn local_name_shown(name: &str) -> Cow<'_, str> {
    match without_local_mark(name) {
        Cow::Borrowed(name) => Cow::Borrowed(name_shown(name)),
        Cow::Owned(name) => Cow::Owned(name_shown(&name).to_string()),
    }
}

/// [`definition_display`] for the operator `name` where it is applied, without what tells it
/// from others of that name.
pub(crate) fn operator_display(name: &str) -> Cow<'_, str> {
    let name = crate::substitution::name_without_forward(name);
    let name = crate::substitution::name_without_level(name);
    let written = name
        .split_once(crate::substitution::OWNED)
        .map_or(name, |(written, _)| written);
    definition_display(written)
}

/// The name of the infix operator `symbol`, which is `o` for `\o` and `++` for `++`: a
/// definition, constant, parameter or `LET` operator written with the symbol has this name
/// everywhere. No identifier starts with a backslash, so `o` is another name.
pub fn infix_key(symbol: &str) -> Arc<str> {
    format!("\\{symbol}").into()
}

/// The symbol of the infix operator `name`, or `None` when `name` is an identifier.
pub(crate) fn infix_symbol(name: &str) -> Option<&str> {
    name.strip_prefix('\\')
}

/// The key in [`Spec::infix_symbols`] that tells that a module of the specification has a side
/// effect (`TLCSet`, `Print`, `PrintT` or `Assert`). Only then does it matter whether an action
/// uses a definition that is a constant or the formula it is defined as, and the parser leaves
/// such a use as a name.
pub(crate) const SIDE_EFFECT_KEY: &str = "()";

/// The key in [`Spec::infix_symbols`] of `name`, which another module defines or declares and
/// which is a constant.
pub(crate) fn imported_constant_key(name: &str) -> Arc<str> {
    format!("{name}()").into()
}

/// [`imported_constant_key`] of a name that can be a constant, as the definition of an operator
/// that calls one of an instance.
pub(crate) fn imported_candidate_key(name: &str) -> Arc<str> {
    format!("{name}(?)").into()
}

/// The key among the symbols a module is parsed with that tells that the nested module `path`
/// has `name` from a module that it extends, which comes before what the modules around it
/// define. `is_standard` is whether it is the operator of a standard module.
pub(crate) fn extended_key(path: &str, name: &str, is_standard: bool) -> Arc<str> {
    let source = if is_standard { "standard" } else { "extended" };
    format!("{path} {source} {name}").into()
}

/// The path, the name and whether it is standard of an [`extended_key`].
pub(crate) fn extended_name(key: &str) -> Option<(&str, &str, bool)> {
    let (path, rest) = key.split_once(' ')?;
    let (source, name) = rest.split_once(' ')?;
    Some((path, name, source == "standard"))
}

/// The key in [`Spec::infix_symbols`] that tells that a module makes a random choice.
pub(crate) const RANDOM_KEY: &str = "(random)";

/// The key in [`Spec::infix_symbols`] of the definition `name`, which makes a random choice
/// through what other definitions choose and is a constant.
pub(crate) fn random_constant_key(name: &str) -> Arc<str> {
    format!("{name}{RANDOM_KEY}").into()
}

/// The key in [`Spec::infix_symbols`] of the standard operator `name`, which the module applies
/// through an instance, as in `I!PrintT(x)`.
pub(crate) fn selected_operator_key(name: &str) -> Arc<str> {
    format!("!{name}").into()
}

/// The ending of a [`replaced_module_key`].
pub(crate) const REPLACED_ENDING: &str = "(file)";

/// The key in [`Spec::infix_symbols`] that tells that a file takes the place of the standard
/// module `module`, which the module imports, or that `module` is not the one of the book
/// "Specifying Systems" ([`crate::stdlib::BOOK_SOURCES`]).
pub(crate) fn replaced_module_key(module: &str) -> Arc<str> {
    format!("{module}{REPLACED_ENDING}").into()
}

/// The ending of a [`used_standard_key`].
pub(crate) const USED_STANDARD_ENDING: &str = "(set)";

/// The key in [`Spec::infix_symbols`] of the operator `name` of a standard module, which
/// the module uses and not through an instance.
pub(crate) fn used_standard_key(name: &str) -> Arc<str> {
    format!("{name}{USED_STANDARD_ENDING}").into()
}

/// What tells an [`Expr::RandomConstant`] the instance it is in, where it stands for the alias:
/// two named instances of a module choose apart from one another, as in TLC.
pub(crate) const INSTANCE_NAME: &str = "$instance";

/// What [`INSTANCE_NAME`] stands for in an instance whose constants can differ from one use of
/// it to the next, one with arguments or in a `LET`. A definition has no single value there,
/// and the choice is made at each use.
pub(crate) const EACH_USE: Expr = Expr::Lit(Value::Bool(false));

/// Whether `instance`, what stands for [`INSTANCE_NAME`], is or is inside an instance of
/// [`EACH_USE`].
pub(crate) fn chooses_at_each_use(instance: &Expr) -> bool {
    match instance {
        Expr::TupleLit(places) => places.iter().any(chooses_at_each_use),
        instance => *instance == EACH_USE,
    }
}

/// The string that the second conjunct in [`checked_formula`] compares with itself. No module
/// can write it: a string has no escape for its first character.
const ITEM_CHECK: &str = "\0item";

/// `item`, the only one of a junction list, as a formula: a conjunct, whose value has to be a
/// Boolean.
pub(crate) fn checked_formula(item: Expr) -> Expr {
    let mark = || Box::new(Expr::Lit(Value::Str(ITEM_CHECK.into())));
    Expr::And(Box::new(item), Box::new(Expr::Eq(mark(), mark())))
}

/// The item that [`checked_formula`] made `expr` of.
pub(crate) fn checked_item(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::And(item, check) => match check.as_ref() {
            Expr::Eq(mark, _) => match mark.as_ref() {
                Expr::Lit(Value::Str(text)) if text.as_ref() == ITEM_CHECK => Some(item),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// `name`, an identifier or an [`infix_key`], as it is written in a module: `\o` and `++`.
pub(crate) fn name_shown(name: &str) -> &str {
    match infix_symbol(name) {
        Some(symbol) if !symbol.starts_with(|c: char| c.is_ascii_alphabetic()) => symbol,
        _ => name,
    }
}

/// A liveness obligation named after the definition it came from: a cfg `PROPERTY`,
/// or (legacy, without a cfg that defines the behavior) a `*Spec` definition whose
/// temporal conjuncts are checked instead of assumed.
#[derive(Debug, Clone)]
pub struct LivenessProperty {
    pub name: Arc<str>,
    pub formula: Expr,
    pub from_specification: bool,
}

/// The non-liveness parts of a cfg `PROPERTY`, checked during the safety search as
/// TLC does: a state predicate on the initial states, and `[][A]_v` on every
/// transition. A `[]P` conjunct is added to the invariants instead.
#[derive(Debug, Clone)]
pub enum SafetyProperty {
    Init { name: Arc<str>, predicate: Expr },
    Action { name: Arc<str>, formula: Expr },
}

impl SafetyProperty {
    pub fn name(&self) -> &Arc<str> {
        match self {
            SafetyProperty::Init { name, .. } | SafetyProperty::Action { name, .. } => name,
        }
    }

    pub fn expr(&self) -> &Expr {
        match self {
            SafetyProperty::Init { predicate, .. } => predicate,
            SafetyProperty::Action { formula, .. } => formula,
        }
    }
}

/// Names a module writes outside its definitions, each place by line and column.
#[derive(Debug, Clone, Default)]
pub struct WrittenNames {
    /// Where a `CONSTANT`, `VARIABLE` or `RECURSIVE` first declares each name.
    pub declarations: BTreeMap<Arc<str>, (usize, usize)>,
    /// The names to the left of `<-` in the `WITH` of the `INSTANCE` at each
    /// [`InstanceDecl::site`], in order.
    pub targets: BTreeMap<(usize, usize), Vec<Arc<str>>>,
    /// The names that a parameter, a binder or a `LET` binds around the `INSTANCE` at
    /// each [`InstanceDecl::site`].
    pub bound: BTreeMap<(usize, usize), BTreeSet<Arc<str>>>,
    /// The operator in whose definition the `INSTANCE` at each [`InstanceDecl::site`] is
    /// written. It is not defined there yet, unlike a function.
    pub within: BTreeMap<(usize, usize), Arc<str>>,
    /// Where each named theorem whose statement is a definition begins.
    pub theorems: BTreeMap<Arc<str>, (usize, usize)>,
    /// The definitions of functions, `f[x \in S] == e`, which can use their own names.
    pub functions: BTreeSet<Arc<str>>,
    /// The instances left out because the module has one of the same module under the name.
    pub repeated: Vec<InstanceDecl>,
    /// The symbols that a module named like a standard one defines in its own way and that keep
    /// their standard meaning, because tla-rs cannot redefine them, by their [`infix_key`].
    pub native_symbols: BTreeSet<Arc<str>>,
    /// The named instances of such a module that only definitions left to the native operators
    /// use.
    pub native_instances: BTreeSet<Arc<str>>,
}

/// Where a nested module is written, and what it sees there.
#[derive(Debug, Clone)]
pub struct NestedScope {
    /// The path of the module, `M!N` for a module `N` nested in `M`: the name an
    /// [`InstanceDecl`] or [`Spec::extends`] refers to it by.
    pub path: Arc<str>,
    /// The modules that those around it extend, those of the innermost first, which is the
    /// order in which they give a name.
    pub extends: Vec<Arc<str>>,
    /// The instances that those around it declare before it.
    pub instances: Vec<InstanceDecl>,
    /// The names among the module's `vars` and `constants` that it does not
    /// declare but sees of the modules around it. A module that imports it gets
    /// none of them from it.
    pub captured: BTreeSet<Arc<str>>,
}

/// How a conjunct of a definition is written.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WrittenConjunct {
    /// As a name: of a definition, a constant or an instance's operator, or `TRUE` or
    /// `FALSE`.
    Name(Arc<str>),
    /// As a conjunction of its own with a name in it, or without any conjunct when these
    /// cannot be told from its layout.
    Conjunction(Vec<WrittenConjunct>),
    Other,
}

#[derive(Debug, Clone)]
pub struct Spec {
    pub vars: Vec<Arc<str>>,
    pub constants: Vec<Arc<str>>,
    pub extends: Vec<Arc<str>>,
    pub definitions: DefinitionMap,
    pub assumes: Vec<Expr>,
    /// Where each of `assumes` is written, in the same order.
    pub assume_sites: Vec<AssumeSite>,
    pub instances: Vec<InstanceDecl>,
    pub init: Option<Expr>,
    pub next: Option<Expr>,
    pub invariants: Vec<Expr>,
    pub invariant_names: Vec<Option<Arc<str>>>,
    pub fairness: Vec<FairnessConstraint>,
    pub quantified_fairness: Vec<(Arc<str>, Expr, Expr)>,
    pub liveness_properties: Vec<LivenessProperty>,
    pub safety_properties: Vec<SafetyProperty>,
    /// The cfg `SPECIFICATION`'s temporal conjuncts other than `WF`/`SF`, which TLC
    /// treats as assumptions: only behaviors satisfying them are checked.
    pub temporal_assumptions: Vec<Expr>,
    /// The cfg's `Name <- Definition` substitutions for constants: `Name` takes the
    /// value of the zero-parameter `Definition`, evaluated once the modules the spec
    /// extends and instantiates are loaded.
    pub constant_substitutions: Vec<(Arc<str>, Arc<str>)>,
    /// The constants declared with parameters (`CONSTANT F(_, _)`) and how many
    /// each takes. A cfg `F <- Def` makes `F` the operator `Def`, which must take
    /// as many.
    pub constant_operators: BTreeMap<Arc<str>, usize>,
    /// The cfg's `Op <- Def` substitutions of operators (an `Op` that is not a
    /// declared constant). The modules are parsed with every use of `Op` referring to
    /// `Def`, so they must be parsed again when these change.
    pub operator_overrides: crate::parser::OperatorOverrides,
    /// Names defined by a named `ASSUME` or `THEOREM` (`THEOREM T == e`). They can
    /// be used in expressions, but, as in TLC, a cfg directive cannot name them.
    pub theorem_names: BTreeSet<Arc<str>>,
    /// The infix operators, by their [`infix_key`], that the module was parsed as
    /// defining, declaring or importing, so that a use of a built-in symbol among them
    /// (`:>`, `@@`, `\oplus`, ...) applies that one. A nested module has those that the
    /// modules around it import too. The constants of other modules that it was parsed as using
    /// are here as well, by their [`imported_constant_key`] or [`imported_candidate_key`],
    /// with [`SIDE_EFFECT_KEY`], [`RANDOM_KEY`], the definitions of the module named by a
    /// [`random_constant_key`], the operators named by a [`selected_operator_key`] and the sets
    /// named by a [`used_standard_key`].
    pub infix_symbols: BTreeSet<Arc<str>>,
    /// The names the module defines `LOCAL`, which the modules importing it do not see.
    pub local_definitions: BTreeSet<Arc<str>>,
    /// For each zero-parameter definition, the number of arguments SANY gives the
    /// operator applied at the top of its body as written, before the parser
    /// inlines the definitions it uses (`Sym == Perms` applies `Perms` to none).
    /// TLC applies no `SYMMETRY` whose count is at least its number of
    /// permutations. `None` for a body that is a `LET`, which applies no operator.
    pub operator_arities: BTreeMap<Arc<str>, Option<usize>>,
    /// For each zero-parameter definition with a conjunct written as a name
    /// (`Init`, a constant, `TRUE`), how its conjuncts are written, in order: the
    /// parser inlines the definitions those names stand for, and TLC reports a
    /// conjunct of a `SPECIFICATION` by its name.
    pub written_conjuncts: BTreeMap<Arc<str>, Vec<WrittenConjunct>>,
    /// The module's zero-parameter definitions whose names end in `Spec`, in order,
    /// as long as no cfg defines the behavior: one of them is then the behavior, which
    /// [`crate::config::read_module_specifications`] chooses.
    pub specification_names: Vec<Arc<str>>,
    /// The conjuncts of the initial predicate of the cfg's `SPECIFICATION`, each
    /// with the name it is written as, if any: TLC evaluates a named one that is a
    /// constant before the search. `None` without a `SPECIFICATION`.
    pub specification_init: Option<Vec<(Option<Arc<str>>, Expr)>>,
    /// How the module uses and defines `/`, which decides across the modules of
    /// a spec whether a `/` without a definition is integer division or an error.
    pub slash_uses: SlashUses,
    /// The subexpressions the module names of definitions it does not define
    /// itself (`Inv!2` of an extended `Inv`, `I!Op!1` of an instanced `Op`),
    /// each with the line and column of its first use: it refers to each as the
    /// definition [`Selection::name`], which the module defining the base adds
    /// when it is parsed with the selection requested.
    pub selections: BTreeMap<Selection, (usize, usize)>,
    /// The line and column where the module writes each of its definitions.
    pub definition_sites: BTreeMap<Arc<str>, (usize, usize)>,
    pub written_names: WrittenNames,
    /// Where the module is nested, when it is. Its `vars` and `constants` then
    /// include the names it sees of the modules around it, definitions and named
    /// instances among them: an instance of the module takes those from where it
    /// is declared, by the implicit substitution.
    pub nested: Option<Box<NestedScope>>,
    /// The modules written inside this one, by name.
    pub nested_modules: BTreeMap<Arc<str>, Arc<Spec>>,
}

/// One step of a subexpression name after `Op`, as SANY reads it.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Selector {
    /// `!n` or `!<<` (the first): the `n`th operand.
    Operand(usize),
    /// `!>>`: the second operand of an operator that has exactly two.
    Second,
    /// `!(e1, ..., ek)`: the body of a construct binding `k` names, with the
    /// arguments for them.
    Bound(usize),
    /// `!lab` or `!lab(e1, ..., ek)`: the expression labeled `lab`, with the
    /// arguments for the label's parameters.
    Label(Arc<str>, usize),
}

/// A subexpression name `base!s1!s2...`, without the arguments it is applied to.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Selection {
    pub base: Arc<str>,
    pub selectors: Vec<Selector>,
    /// Whether the base is an operator of an instance (`I!Op!1`), defined in
    /// the instanced module, rather than one the module itself sees.
    pub qualified: bool,
}

impl Selection {
    /// The name of the definition the subexpression stands for, which takes the
    /// base's parameters followed by one per argument of its selectors:
    /// `Inv!2`, `Q!(_)!1`, `Op!lab(_, _)`.
    pub fn name(&self) -> Arc<str> {
        let holes = |count: usize| vec!["_"; count].join(", ");
        let mut name = self.base.to_string();
        for selector in &self.selectors {
            match selector {
                Selector::Operand(index) => name.push_str(&format!("!{index}")),
                Selector::Second => name.push_str("!>>"),
                Selector::Bound(count) => name.push_str(&format!("!({})", holes(*count))),
                Selector::Label(label, 0) => name.push_str(&format!("!{label}")),
                Selector::Label(label, count) => {
                    name.push_str(&format!("!{label}({})", holes(*count)))
                }
            }
        }
        name.into()
    }
}

/// Where an `ASSUME` is written: the module, when it has a name, and the line
/// and column its expression starts at.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AssumeSite {
    pub module: Option<Arc<str>>,
    pub line: usize,
    pub column: usize,
}

impl std::fmt::Display for AssumeSite {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (line, column) = (self.line, self.column);
        write!(f, "line {line}, col {column}")?;
        match &self.module {
            Some(module) => write!(f, " of module {module}"),
            None => Ok(()),
        }
    }
}

/// Whether a module parsed a `/` as integer division, where no definition of
/// `/` was in scope, and whether it defines `/` anywhere (in a `LET` or a
/// nested module too). A module never has both: that is a parse error.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SlashUses {
    pub integer_division: Option<crate::span::Span>,
    pub defined: bool,
}

/// A definition whose text did not parse. It stays defined, with this as its body,
/// so a use of it fails with why it did not parse.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct UnparsedDefinition {
    pub name: Arc<str>,
    pub file: Option<Arc<str>>,
    pub line: usize,
    pub column: usize,
    pub message: String,
}

impl std::fmt::Display for UnparsedDefinition {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (name, line, column, message) = (&self.name, self.line, self.column, &self.message);
        write!(f, "`{name}` is defined, but its definition did not parse: ")?;
        match &self.file {
            Some(file) => write!(f, "{file}:{line}:{column}: {message}"),
            None => write!(f, "line {line}, column {column}: {message}"),
        }
    }
}

/// Why the definition `name` in `definitions` did not parse, when it did not.
pub fn unparsed_definition<'a>(
    definitions: &'a DefinitionMap,
    name: &str,
) -> Option<&'a UnparsedDefinition> {
    match definitions.get(name).map(|(_, body)| body.as_ref()) {
        Some(Expr::Unparsed(unparsed)) => Some(unparsed),
        _ => None,
    }
}

impl Spec {
    /// Makes `name` one that the nested module sees of those around it, as a constant
    /// ([`Spec::nested`]).
    pub(crate) fn capture(&mut self, name: Arc<str>) {
        if let Some(scope) = &mut self.nested
            && !self.constants.contains(&name)
        {
            scope.captured.insert(name.clone());
            self.constants.push(name);
        }
    }

    /// The modules that the module's `EXTENDS` names.
    pub fn written_extends(&self) -> impl Iterator<Item = &str> {
        let extends = self.extends.iter().map(AsRef::as_ref);
        extends.filter(|module| !crate::stdlib::is_native_part(module))
    }

    /// Whether a module of the specification is known to have a side effect.
    pub(crate) fn has_side_effect(&self) -> bool {
        self.infix_symbols.contains(SIDE_EFFECT_KEY)
    }

    /// Whether the module is known to make a random choice.
    pub(crate) fn chooses_at_random(&self) -> bool {
        self.infix_symbols.contains(RANDOM_KEY)
    }

    /// Whether the module applies the standard operator `name` through an instance.
    pub(crate) fn selects_operator(&self, name: &str) -> bool {
        self.infix_symbols.contains(&selected_operator_key(name))
    }

    /// Whether the module uses `name` as the operator of a standard module.
    pub(crate) fn uses_standard(&self, name: &str) -> bool {
        self.infix_symbols.contains(&used_standard_key(name))
    }

    /// Whether the module defines `name` `LOCAL`, or `name` is a subexpression name
    /// (`Op!1`) of such a definition: the modules importing it do not see it.
    pub(crate) fn defines_local(&self, name: &str) -> bool {
        let is_local = |name: &str| self.local_definitions.contains(name);
        is_local(name)
            || name
                .split_once('!')
                .is_some_and(|(base, _)| !base.is_empty() && is_local(base))
    }

    /// The definitions and named instances that this module declares `LOCAL`. They hide what
    /// an unnamed `INSTANCE` brings in under the same names, also from those importing it.
    pub(crate) fn local_names(&self) -> BTreeSet<Arc<str>> {
        let definitions = self.definitions.keys();
        let instances = self.instances.iter().filter(|inst| inst.local);
        definitions
            .filter(|name| self.defines_local(name))
            .chain(instances.filter_map(|inst| inst.alias.as_ref()))
            .cloned()
            .collect()
    }

    /// The definitions that the unnamed instances without substitutions of modules
    /// nested in this one bring in, for a spec checked from its text alone, where
    /// no module is loaded from a file.
    pub fn nested_imports(&self) -> DefinitionMap {
        self.instances
            .iter()
            .filter(|inst| inst.alias.is_none() && inst.substitutions.is_empty())
            .filter_map(|inst| {
                let (_, name) = inst.module_name.rsplit_once('!')?;
                self.nested_modules.get(name)
            })
            .flat_map(|module| {
                let mut definitions = module.nested_imports();
                definitions.extend(module.definitions.clone());
                definitions
            })
            .collect()
    }

    /// Forgets the `Init` and `Next` found by their names when the spec declares
    /// no variable, even through what it extends: such a module has no behavior,
    /// as in TLC, which checks it by its assumptions.
    pub fn forget_behavior_without_variables(&mut self) {
        if self.vars.is_empty() {
            self.init = None;
            self.next = None;
        }
    }

    /// The `ASSUME` at `index` of `assumes`, as an error names it: where it is
    /// written, or its index when that is unknown.
    pub fn describe_assume(&self, index: usize) -> String {
        match self.assume_sites.get(index) {
            Some(site) => format!("the ASSUME at {site}"),
            None => format!("ASSUME {index}"),
        }
    }

    /// Why the definition `name` did not parse, when it did not.
    pub fn unparsed_definition(&self, name: &str) -> Option<&UnparsedDefinition> {
        unparsed_definition(&self.definitions, name)
    }

    /// The definitions that did not parse, each once (an alias or an instance
    /// key shares the body of the definition it names), in name order.
    pub fn unparsed_definitions(&self) -> impl Iterator<Item = &UnparsedDefinition> {
        self.definitions
            .keys()
            .filter_map(|name| self.unparsed_definition(name))
            .map(|unparsed| {
                (
                    (
                        &unparsed.name,
                        &unparsed.file,
                        unparsed.line,
                        unparsed.column,
                    ),
                    unparsed,
                )
            })
            .collect::<BTreeMap<_, _>>()
            .into_values()
    }

    /// The definitions of `EXTENDS`ed modules that did not parse: the root
    /// module's are reported by its own parse.
    pub fn unparsed_extended_definitions(&self) -> impl Iterator<Item = &UnparsedDefinition> {
        self.unparsed_definitions()
            .filter(|unparsed| unparsed.file.is_some())
    }

    /// The declared constants that neither have a value in `domains` nor are
    /// substituted by the cfg.
    pub fn unassigned_constants<'a>(&'a self, domains: &Env) -> Vec<&'a Arc<str>> {
        self.constants
            .iter()
            .filter(|c| {
                !domains.contains_key(c)
                    && !self
                        .constant_substitutions
                        .iter()
                        .any(|(name, _)| name == *c)
            })
            .collect()
    }
}

/// `[](P => <>Q)` with `P` and `Q` free of temporal operators, which is exactly
/// `P ~> Q`. Any other shape under `[]` is left alone so it is never mistaken for a
/// leads-to property.
pub fn leads_to_form(expr: &Expr) -> Option<(&Expr, &Expr)> {
    let Expr::Always(inner) = expr else {
        return None;
    };
    let Expr::Implies(p, rhs) = inner.as_ref() else {
        return None;
    };
    let Expr::Eventually(q) = rhs.as_ref() else {
        return None;
    };
    (is_state_level(p) && is_state_level(q)).then_some((p.as_ref(), q.as_ref()))
}

pub fn expr_contains_temporal(expr: &Expr) -> bool {
    if leads_to_form(expr).is_some() {
        return true;
    }
    match expr {
        Expr::WeakFairness(_, _)
        | Expr::StrongFairness(_, _)
        | Expr::Eventually(_)
        | Expr::LeadsTo(_, _)
        | Expr::DiamondAction(_, _) => true,
        Expr::And(l, r) | Expr::Or(l, r) => expr_contains_temporal(l) || expr_contains_temporal(r),
        Expr::Always(inner) => expr_contains_temporal(inner),
        Expr::Forall(_, _, body) | Expr::Exists(_, _, body) => expr_contains_temporal(body),
        _ => false,
    }
}

/// Collect the temporal conjuncts of a specification body: fairness into
/// `fairness`, other temporal formulas into `liveness`, whole: only a conjunction
/// is split, since a behavior satisfies a disjunction by one disjunct alone. A state
/// predicate in `liveness` stands for `[]<>` of it. A `\A x \in S : body` goes
/// to `quantified` when its body holds fairness and to `liveness` (whole) when its
/// body holds other temporal formulas; each consumer takes only its own kind when
/// the quantifier is expanded.
pub fn collect_temporal(
    expr: &Expr,
    fairness: &mut Vec<FairnessConstraint>,
    liveness: &mut Vec<Expr>,
    quantified: &mut Vec<(Arc<str>, Expr, Expr)>,
    warnings: &mut Vec<String>,
) {
    match expr {
        Expr::WeakFairness(subscript, action) => {
            fairness.push(FairnessConstraint::Weak(
                (**subscript).clone(),
                (**action).clone(),
            ));
        }
        Expr::StrongFairness(subscript, action) => {
            fairness.push(FairnessConstraint::Strong(
                (**subscript).clone(),
                (**action).clone(),
            ));
        }
        Expr::Eventually(inner) => {
            liveness.push(Expr::Eventually(inner.clone()));
        }
        Expr::LeadsTo(p, q) => {
            liveness.push(Expr::LeadsTo(p.clone(), q.clone()));
        }
        Expr::And(l, r) => {
            collect_temporal(l, fairness, liveness, quantified, warnings);
            collect_temporal(r, fairness, liveness, quantified, warnings);
        }
        Expr::Always(inner) => {
            if let Some((p, q)) = leads_to_form(expr) {
                liveness.push(Expr::LeadsTo(Box::new(p.clone()), Box::new(q.clone())));
                return;
            }
            match inner.as_ref() {
                Expr::Eventually(p) if is_state_level(p) => liveness.push((**p).clone()),
                Expr::And(l, r) => {
                    for conjunct in [l, r] {
                        let boxed = Expr::Always(conjunct.clone());
                        collect_temporal(&boxed, fairness, liveness, quantified, warnings);
                    }
                }
                Expr::Always(_)
                | Expr::LeadsTo(_, _)
                | Expr::BoxAction(_, _)
                | Expr::WeakFairness(_, _)
                | Expr::StrongFairness(_, _) => {
                    collect_temporal(inner, fairness, liveness, quantified, warnings);
                }
                Expr::Forall(var, domain, body) if has_temporal_operator(body) => {
                    let instances = always_of_instances(var, domain, body);
                    collect_temporal(&instances, fairness, liveness, quantified, warnings);
                }
                _ if has_temporal_operator(inner) => liveness.push(expr.clone()),
                _ => {}
            }
        }
        Expr::Forall(var, domain, body) if has_temporal_operator(body) => {
            let mut body_fairness = Vec::new();
            let mut body_liveness = Vec::new();
            let mut body_quantified = Vec::new();
            collect_temporal(
                body,
                &mut body_fairness,
                &mut body_liveness,
                &mut body_quantified,
                warnings,
            );
            if !body_fairness.is_empty() || !body_quantified.is_empty() {
                quantified.push((var.clone(), (**domain).clone(), (**body).clone()));
            }
            if !body_liveness.is_empty() {
                liveness.push(expr.clone());
            }
        }
        Expr::Exists(var, domain, body) if has_temporal_operator(body) => {
            liveness.push(distribute_exists(var, domain, body).unwrap_or_else(|| expr.clone()));
        }
        Expr::DiamondAction(_, _) => {
            warnings.push(
                "temporal operator <<A>>_v (diamond action) is not currently extracted into fairness or liveness — dropping".to_string(),
            );
        }
        Expr::BoxAction(_, _) => {}
        _ if has_temporal_operator(expr) => liveness.push(expr.clone()),
        _ => {}
    }
}

/// `\E x \in S : <>Q(x)` is `<>(\E x \in S : Q(x))` and `\E x \in S : []<>Q(x)` is
/// `[]<>(\E x \in S : Q(x))`, because `<>` and `[]<>` distribute over disjunction.
/// No other temporal body distributes, so those return `None`.
fn distribute_exists(var: &Arc<str>, domain: &Expr, body: &Expr) -> Option<Expr> {
    let exists = |inner: &Expr| {
        Expr::Exists(
            var.clone(),
            Box::new(domain.clone()),
            Box::new(inner.clone()),
        )
    };
    match body {
        Expr::Eventually(inner) if is_state_level(inner) => {
            Some(Expr::Eventually(Box::new(exists(inner))))
        }
        Expr::Always(inner) => match inner.as_ref() {
            Expr::Eventually(p) if is_state_level(p) => Some(exists(p)),
            _ => None,
        },
        _ => None,
    }
}

pub(crate) fn labels_temporal_formula(expr: &Expr) -> bool {
    has_temporal_operator(expr) && !has_box_action(expr)
}

fn has_box_action(expr: &Expr) -> bool {
    match expr {
        Expr::BoxAction(_, _) => true,
        Expr::And(l, r)
        | Expr::Or(l, r)
        | Expr::Implies(l, r)
        | Expr::Equiv(l, r)
        | Expr::LeadsTo(l, r) => has_box_action(l) || has_box_action(r),
        Expr::Not(e) | Expr::LabeledAction(_, e) | Expr::Always(e) | Expr::Eventually(e) => {
            has_box_action(e)
        }
        Expr::If(c, t, e) => has_box_action(c) || has_box_action(t) || has_box_action(e),
        Expr::Forall(_, _, body) | Expr::Exists(_, _, body) => has_box_action(body),
        _ => false,
    }
}

pub(crate) fn without_conjunct_labels(expr: &Expr) -> Expr {
    match expr {
        Expr::And(l, r) => Expr::And(
            Box::new(without_conjunct_labels(l)),
            Box::new(without_conjunct_labels(r)),
        ),
        Expr::LabeledAction(_, labeled) if labels_temporal_formula(labeled) => {
            without_conjunct_labels(labeled)
        }
        other => other.clone(),
    }
}

pub(crate) fn has_temporal_operator(expr: &Expr) -> bool {
    match expr {
        Expr::Always(_)
        | Expr::Eventually(_)
        | Expr::LeadsTo(_, _)
        | Expr::WeakFairness(_, _)
        | Expr::StrongFairness(_, _)
        | Expr::BoxAction(_, _)
        | Expr::DiamondAction(_, _) => true,
        Expr::And(l, r) | Expr::Or(l, r) | Expr::Implies(l, r) | Expr::Equiv(l, r) => {
            has_temporal_operator(l) || has_temporal_operator(r)
        }
        Expr::Not(e) | Expr::LabeledAction(_, e) => has_temporal_operator(e),
        Expr::If(c, t, e) => {
            has_temporal_operator(c) || has_temporal_operator(t) || has_temporal_operator(e)
        }
        Expr::Forall(_, _, body) | Expr::Exists(_, _, body) => has_temporal_operator(body),
        Expr::Let(_, binding, body) => {
            has_temporal_operator(body)
                || (crate::eval::parameterized_let_op(binding).is_none()
                    && has_temporal_operator(binding))
        }
        _ => false,
    }
}

pub(crate) fn is_state_level(expr: &Expr) -> bool {
    !has_temporal_operator(expr)
}

/// `[](\A x \in S : F)` as `\A x \in S : []F`: the set is constant.
fn always_of_instances(var: &Arc<str>, domain: &Expr, body: &Expr) -> Expr {
    Expr::Forall(
        var.clone(),
        Box::new(domain.clone()),
        Box::new(Expr::Always(Box::new(body.clone()))),
    )
}

/// Whether `expr` is nothing but fairness conditions, joined by `/\`, `\A` and `[]`:
/// `[]WF_v(A)` is `WF_v(A)`, since a suffix of a behavior is as fair as the behavior.
pub(crate) fn is_fairness(expr: &Expr) -> bool {
    match expr {
        Expr::WeakFairness(_, _) | Expr::StrongFairness(_, _) => true,
        Expr::And(l, r) => is_fairness(l) && is_fairness(r),
        Expr::Forall(_, _, body) | Expr::Always(body) => is_fairness(body),
        _ => false,
    }
}

/// Whether some part of `expr`, or of a definition of `defs` it calls, is a fairness
/// condition: a `WF` or `SF`, or the formula one of an instance becomes when the
/// instance maps a variable to an expression.
pub(crate) fn holds_fairness(expr: &Expr, defs: &DefinitionMap) -> bool {
    crate::eval::refers_through_definitions(expr, defs, &|e| {
        matches!(e, Expr::WeakFairness(..) | Expr::StrongFairness(..)) || is_instance_fairness(e)
    })
}

/// Whether `expr` has the form [`crate::substitution::InstanceAbstraction`] gives a
/// fairness condition: `[]<>~ENABLED <<A>>_v \/ []<><<A>>_v`, or the same with
/// `<>[]~ENABLED <<A>>_v`, over the variables of the instanced module.
fn is_instance_fairness(expr: &Expr) -> bool {
    let Expr::Or(unless_taken, taken) = expr else {
        return false;
    };
    let disabled = match unless_taken.as_ref() {
        Expr::Always(inner) => match inner.as_ref() {
            Expr::Eventually(disabled) => disabled,
            _ => return false,
        },
        Expr::Eventually(inner) => match inner.as_ref() {
            Expr::Always(disabled) => disabled,
            _ => return false,
        },
        _ => return false,
    };
    let Expr::Not(enabled) = disabled.as_ref() else {
        return false;
    };
    matches!(enabled.as_ref(), Expr::InstanceEnabled(_, action)
        if matches!(**action, Expr::DiamondAction(..)))
        && matches!(taken.as_ref(), Expr::Always(inner)
            if matches!(inner.as_ref(), Expr::Eventually(step)
                if matches!(**step, Expr::DiamondAction(..))))
}

/// Whether `expr` is nothing but fairness once the constants are known: fairness
/// conditions joined by `/\`, `\A`, `[]` and an `IF` on a constant, also in the bodies of
/// the operators it calls with constant arguments. An operator of an instance is not
/// followed, and counts as more than fairness.
pub(crate) fn becomes_fairness(expr: &Expr, vars: &[Arc<str>], defs: &DefinitionMap) -> bool {
    selects_only_fairness(expr, vars, defs, &mut Vec::new())
}

/// [`becomes_fairness`] in the scope of `defs`, the operators of the enclosing `LET`s
/// included; the operators in `entered` are already walked, each with its body, since two
/// operators can have one name.
fn selects_only_fairness(
    expr: &Expr,
    vars: &[Arc<str>],
    defs: &DefinitionMap,
    entered: &mut Vec<(Arc<str>, Arc<Expr>)>,
) -> bool {
    let is_constant = |e: &Expr| !crate::eval::references_state(e, vars, defs);
    match expr {
        Expr::WeakFairness(_, _) | Expr::StrongFairness(_, _) => true,
        Expr::Lit(Value::Bool(true)) => true,
        Expr::And(l, r) => {
            selects_only_fairness(l, vars, defs, entered)
                && selects_only_fairness(r, vars, defs, entered)
        }
        Expr::Forall(_, _, body) | Expr::Always(body) => {
            selects_only_fairness(body, vars, defs, entered)
        }
        Expr::If(condition, then_branch, else_branch) => {
            is_constant(condition)
                && selects_only_fairness(then_branch, vars, defs, entered)
                && selects_only_fairness(else_branch, vars, defs, entered)
        }
        Expr::Let(name, binding, body) => {
            let (params, bound) =
                crate::eval::parameterized_let_op(binding).unwrap_or_else(|| (Vec::new(), binding));
            let mut scope = defs.clone();
            scope.insert(name.clone(), (params, Arc::new(bound.clone())));
            selects_only_fairness(body, vars, &scope, entered)
        }
        Expr::Var(name) | Expr::FnCall(name, _) | Expr::CustomOp(name, ..) => {
            let has_constant_arguments = match expr {
                Expr::FnCall(_, args) => args.iter().all(is_constant),
                Expr::CustomOp(_, l, r) => is_constant(l) && is_constant(r),
                _ => true,
            };
            has_constant_arguments
                && defs.get(name).is_some_and(|(_, body)| {
                    let operator = (name.clone(), body.clone());
                    if entered.contains(&operator) {
                        return true;
                    }
                    entered.push(operator);
                    selects_only_fairness(body, vars, defs, entered)
                })
        }
        _ => false,
    }
}

/// The conjuncts of `expr`, also those under a `[]` or a `\A`, which distribute over
/// `/\`: `\A x \in S : F /\ G` is `\A x \in S : F` and `\A x \in S : G`.
pub(crate) fn temporal_conjuncts(expr: &Expr) -> Vec<Expr> {
    match expr {
        Expr::And(l, r) => {
            let mut conjuncts = temporal_conjuncts(l);
            conjuncts.extend(temporal_conjuncts(r));
            conjuncts
        }
        Expr::Always(inner) if has_temporal_operator(inner) => match inner.as_ref() {
            Expr::And(l, r) => [l, r]
                .into_iter()
                .flat_map(|conjunct| temporal_conjuncts(&Expr::Always(conjunct.clone())))
                .collect(),
            Expr::Forall(var, domain, body) => {
                temporal_conjuncts(&always_of_instances(var, domain, body))
            }
            _ => vec![expr.clone()],
        },
        Expr::Forall(var, domain, body) if has_temporal_operator(body) => temporal_conjuncts(body)
            .into_iter()
            .map(|conjunct| Expr::Forall(var.clone(), domain.clone(), Box::new(conjunct)))
            .collect(),
        _ => vec![expr.clone()],
    }
}

/// Whether `expr` holds on a behavior exactly when it holds on each of its suffixes, as
/// fairness and `[]<>P` do, so that `[]` and `<>` in front of it change nothing.
fn is_suffix_invariant(expr: &Expr) -> bool {
    match expr {
        Expr::WeakFairness(_, _) | Expr::StrongFairness(_, _) => true,
        Expr::And(l, r) | Expr::Or(l, r) | Expr::Implies(l, r) | Expr::Equiv(l, r) => {
            is_suffix_invariant(l) && is_suffix_invariant(r)
        }
        Expr::Not(inner) | Expr::Forall(_, _, inner) | Expr::Exists(_, _, inner) => {
            is_suffix_invariant(inner)
        }
        Expr::Always(inner) => matches!(**inner, Expr::Eventually(_)) || is_suffix_invariant(inner),
        Expr::Eventually(inner) => matches!(**inner, Expr::Always(_)) || is_suffix_invariant(inner),
        _ => false,
    }
}

/// The conjuncts of a `SPECIFICATION` body, its temporal definitions inlined, each in
/// the one place [`specification_conjuncts`] gives it.
#[derive(Default)]
pub(crate) struct SpecificationConjuncts {
    /// The conjuncts without a temporal operator, joined: the initial predicate.
    pub init: Option<Expr>,
    /// The next-state relations of the conjuncts `[][Next]_v`.
    pub next: Vec<Expr>,
    pub fairness: Vec<FairnessConstraint>,
    /// The conjuncts `\A x \in S : F` with nothing but fairness in `F`.
    pub quantified_fairness: Vec<(Arc<str>, Expr, Expr)>,
    /// Every other conjunct, whole.
    pub assumptions: Vec<Expr>,
}

/// The conjuncts of `expr`, a `SPECIFICATION` body with its temporal definitions
/// inlined. Every conjunct ends in exactly one field of the result; a call of a
/// recursive temporal operator of `defs` that is still to be expanded is an
/// assumption.
pub(crate) fn specification_conjuncts(expr: &Expr, defs: &DefinitionMap) -> SpecificationConjuncts {
    let mut conjuncts = SpecificationConjuncts::default();
    match expr {
        Expr::And(l, r) => {
            let (l, r) = (
                specification_conjuncts(l, defs),
                specification_conjuncts(r, defs),
            );
            conjuncts = l;
            conjuncts.init = match (conjuncts.init, r.init) {
                (Some(l), Some(r)) => Some(Expr::And(Box::new(l), Box::new(r))),
                (one, None) | (None, one) => one,
            };
            conjuncts.next.extend(r.next);
            conjuncts.fairness.extend(r.fairness);
            conjuncts.quantified_fairness.extend(r.quantified_fairness);
            conjuncts.assumptions.extend(r.assumptions);
        }
        Expr::BoxAction(next, _) => conjuncts.next.push((**next).clone()),
        Expr::WeakFairness(subscript, action) => conjuncts.fairness.push(FairnessConstraint::Weak(
            (**subscript).clone(),
            (**action).clone(),
        )),
        Expr::StrongFairness(subscript, action) => conjuncts.fairness.push(
            FairnessConstraint::Strong((**subscript).clone(), (**action).clone()),
        ),
        Expr::Always(inner) if is_fairness(inner) => return specification_conjuncts(inner, defs),
        Expr::Forall(var, domain, body) if is_fairness(body) => conjuncts
            .quantified_fairness
            .push((var.clone(), (**domain).clone(), (**body).clone())),
        temporal
            if has_temporal_operator(temporal) || crate::eval::defines_temporal(temporal, defs) =>
        {
            conjuncts.assumptions.push(temporal.clone())
        }
        initial => conjuncts.init = Some(initial.clone()),
    }
    conjuncts
}

/// The formula without its `WF`/`SF` conjuncts (including quantified ones), or `None`
/// when nothing else is left.
pub fn without_fairness(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::WeakFairness(_, _) | Expr::StrongFairness(_, _) => None,
        Expr::And(l, r) => match (without_fairness(l), without_fairness(r)) {
            (Some(l), Some(r)) => Some(Expr::And(Box::new(l), Box::new(r))),
            (one, None) | (None, one) => one,
        },
        Expr::Forall(var, domain, body) => without_fairness(body)
            .map(|body| Expr::Forall(var.clone(), domain.clone(), Box::new(body))),
        other => Some(other.clone()),
    }
}

/// One conjunct of a cfg `PROPERTY`, classified as TLC does (`processConfigProps`).
#[derive(Debug, Clone)]
pub enum PropertyPart {
    /// A state predicate: checked on the initial states only.
    Init(Expr),
    /// `[]P` with `P` a state predicate: an invariant.
    Invariant(Expr),
    /// `[][A]_v`, possibly under `\A x \in S`: every transition is an `A` step or
    /// leaves `v` unchanged, for every instance.
    Action(Expr),
    /// Everything else: in the form `liveness::find_violation` checks, or as written
    /// for the tableau checker.
    Liveness(Expr),
}

/// Split a cfg `PROPERTY` into what is checked and how. Every conjunct is an
/// obligation, so a shape the checker cannot represent is an error: in a
/// `SPECIFICATION` body a dropped conjunct only weakens an assumption, but in a
/// property it would silently report the missing obligation as satisfied.
/// With [`Classification::Rewriting`] a disjunction with a temporal disjunct is
/// checked only as `<>(P \/ Q)` or `[]<>(P \/ Q)` (see `merge_disjuncts`) and is
/// rejected otherwise: checking each disjunct as its own obligation would report a
/// behavior that satisfies one of them as a violation.
///
/// With [`Classification::Syntactic`] the property is classified as TLC does, on its
/// syntax once operators are expanded: only a state predicate, `[]P` and `[][A]_v`
/// are safety parts, and every other conjunct, whatever its shape, is passed whole
/// to the tableau checker. `[]P` is a safety part only when TLC's level bound of `P`
/// ([`crate::level::Levels::bound`]) is at most that of a state, and an error when
/// `P` is an action, as in SANY.
pub fn classify_property(
    expr: &Expr,
    vars: &[Arc<str>],
    defs: &DefinitionMap,
    instances: &InstanceDefinitions,
    mode: Classification,
) -> Result<Vec<PropertyPart>, String> {
    let normalizer = Normalizer::new(vars, defs, instances, mode);
    let normalized = normalizer.expanded(expr, 0);
    if let Some(message) = normalizer.unsupported.take() {
        return Err(message);
    }
    normalizer.require_constant_domains(&normalized)?;
    let mut parts = Vec::new();
    let mut levels = crate::level::LevelAnalysis::new(vars, defs);
    classify_into(&normalized, mode, &mut levels, &mut parts)?;
    Ok(parts)
}

/// `expr` with the operators, those of `instances` included, and the `LET`
/// definitions whose bodies are temporal expanded in place, and nothing else
/// rewritten. A recursive operator is expanded once: its calls of itself stay calls,
/// which [`expand_temporal_recursion`] expands once the constants are known.
pub fn inline_temporal_definitions(
    expr: &Expr,
    vars: &[Arc<str>],
    defs: &DefinitionMap,
    instances: &InstanceDefinitions,
) -> Result<Expr, String> {
    Normalizer::new(vars, defs, instances, Classification::Syntactic).inlined(expr)
}

/// `expr`, a formula [`inline_temporal_definitions`] or [`classify_property`]
/// returned, with the calls of recursive temporal operators it still holds expanded:
/// an `IF` whose condition is constant becomes the branch it selects, a quantifier
/// around a temporal formula the conjunction or disjunction of its instances, and a
/// constant argument its value, so the result is as large as the recursion the
/// constants give. An error when that is deeper than [`MAX_RECURSION_DEPTH`] or
/// larger than [`MAX_EXPANDED_NODES`].
pub(crate) fn expand_temporal_recursion(
    expr: &Expr,
    vars: &[Arc<str>],
    defs: &DefinitionMap,
    instances: &InstanceDefinitions,
    constants: &Env,
) -> Result<Expr, String> {
    let normalizer = Normalizer {
        constants: Some(constants),
        ..Normalizer::new(vars, defs, instances, Classification::Syntactic)
    };
    normalizer.inlined(expr)
}

#[derive(Debug, Clone, Default)]
pub struct InstanceDefinitions {
    pub resolved: BTreeMap<Arc<str>, DefinitionMap>,
    pub parameterized: crate::eval::ParameterizedInstances,
    pub resolution_error: Option<String>,
    pub unresolved: BTreeMap<Arc<str>, String>,
}

/// How a `PROPERTY` is classified: rewritten into the shapes the property-shape
/// checker supports, or taken as written for the tableau checker.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Classification {
    Rewriting,
    Syntactic,
}

/// How deep operator definitions are inlined while a property is rewritten for the
/// property-shape checker; a recursive operator stops being expanded there and is
/// left as a call.
const MAX_INLINE_DEPTH: usize = 32;

/// How deep the calls of temporal operators may nest once expanded.
const MAX_RECURSION_DEPTH: usize = 256;

/// How many nodes the bodies of the operators expanded in one temporal formula may
/// have in total.
const MAX_EXPANDED_NODES: usize = 2_000_000;

/// The same for a property rewritten for the property-shape checker, whose guards
/// are repeated in every part of it.
const MAX_REWRITTEN_NODES: usize = 500_000;

const REWRITING_EXPANDS_BOTH: &str = "; the legacy liveness engine expands both branches of an \
     `IF`, and the tableau engine only the one the constants select (`--liveness-engine \
     tableau`, MCP `liveness_engine: \"tableau\"`)";

/// Rewrites a property into the shapes `classify_into` understands, preserving its
/// meaning: operators and `LET` definitions whose bodies are temporal are inlined,
/// `[][]P` and `<><>P` collapse, negation is pushed through `[]`, `<>`, `/\`, `\/`,
/// `=>` and quantifiers, and an antecedent (or `IF` condition) that refers to no
/// state variable is pushed inside the temporal operators it guards.
/// With [`Classification::Syntactic`] only operators and `LET` definitions are
/// expanded.
struct Normalizer<'a> {
    vars: &'a [Arc<str>],
    defs: &'a DefinitionMap,
    instances: &'a InstanceDefinitions,
    mode: Classification,
    /// The constants, once they are known: a constant `IF` and the instances of a
    /// quantifier are then resolved, and recursive operators expanded in full.
    constants: Option<&'a Env>,
    /// The operators whose bodies are being expanded, outermost first. An operator is
    /// looked up in the `scope` its call is in: the definitions, and the operators of the
    /// enclosing `LET`s, each of which has a name of its own.
    expanding: std::cell::RefCell<Vec<Arc<str>>>,
    expanded_nodes: std::cell::Cell<usize>,
    /// The answers of [`Normalizer::is_free_in_a_definition`].
    free_names: std::cell::RefCell<BTreeMap<Arc<str>, bool>>,
    unsupported: std::cell::RefCell<Option<String>>,
}

impl<'a> Normalizer<'a> {
    fn new(
        vars: &'a [Arc<str>],
        defs: &'a DefinitionMap,
        instances: &'a InstanceDefinitions,
        mode: Classification,
    ) -> Self {
        Normalizer {
            vars,
            defs,
            instances,
            mode,
            constants: None,
            expanding: std::cell::RefCell::new(Vec::new()),
            expanded_nodes: std::cell::Cell::new(0),
            free_names: std::cell::RefCell::new(BTreeMap::new()),
            unsupported: std::cell::RefCell::new(None),
        }
    }
}

impl Normalizer<'_> {
    /// `expr`, which no binder is around, with the operators expanded. In `expr` and in every
    /// body put in place of a call, each binder and `LET` operator first gets a name of its
    /// own, so a replacement is captured by none, and those names are taken back in the
    /// result where the ones the module wrote do. A conjunct in which nothing is expanded, as
    /// the next-state relation often is, stays as it is.
    fn expanded(&self, expr: &Expr, depth: usize) -> Expr {
        if let Expr::And(l, r) = expr {
            return Expr::And(
                Box::new(self.expanded(l, depth)),
                Box::new(self.expanded(r, depth)),
            );
        }
        let (_, distinct) = crate::substitution::with_distinct_binders(&[], expr, &[], 0);
        let expanded = self.normalize(&distinct, self.defs, 0, depth);
        if expanded == distinct {
            return expr.clone();
        }
        crate::substitution::with_written_binders(&expanded, &|name| {
            self.vars.contains(name)
                || self.defs.contains_key(name)
                || self.is_free_in_a_definition(name)
        })
    }

    fn inlined(&self, expr: &Expr) -> Result<Expr, String> {
        let inlined = self.expanded(expr, 0);
        match self.unsupported.take() {
            Some(message) => Err(message),
            None => Ok(inlined),
        }
    }

    /// The value of `expr` when the constants are known and it depends on nothing
    /// else.
    fn constant_value(&self, expr: &Expr, scope: &DefinitionMap) -> Option<Value> {
        let constants = self.constants?;
        if self.refers_to_state(expr, scope) {
            return None;
        }
        crate::eval::eval(expr, &mut constants.clone(), scope).ok()
    }

    /// `expr` as its value when that is known, so an argument does not grow with
    /// each call it is passed through.
    fn as_constant(&self, expr: &Expr, scope: &DefinitionMap) -> Expr {
        self.constant_value(expr, scope)
            .map_or_else(|| expr.clone(), Expr::Lit)
    }

    /// Whether a call of the operator `name`, whose body is `body`, inside its own body
    /// is left as it is.
    fn defers(&self, name: &Arc<str>, body: &Expr, scope: &DefinitionMap) -> bool {
        self.mode == Classification::Syntactic
            && self.constants.is_none()
            && self.expanding.borrow().contains(name)
            && crate::eval::calls_itself(name, body, scope)
    }

    /// Whether `expr` still calls a temporal operator, as a recursive one does until
    /// the constants are known. A quantifier around anything else keeps its form,
    /// and its instances are built only where they are needed.
    fn has_deferred_call(&self, expr: &Expr, scope: &DefinitionMap) -> bool {
        crate::eval::refers_through_definitions(expr, &DefinitionMap::new(), &|e| match e {
            Expr::Var(_) | Expr::FnCall(..) | Expr::CustomOp(..) => {
                crate::eval::defines_temporal(e, scope)
            }
            Expr::Let(_, binding, _) => crate::eval::parameterized_let_op(binding)
                .is_some_and(|(_, body)| crate::eval::reaches_temporal(body, scope)),
            Expr::QualifiedCall(instance, op, _) => self
                .instance_definitions(instance)
                .and_then(|(alias, defs)| {
                    let (_, body) = defs.get(&instance_key(&alias, op))?;
                    let merged = crate::eval::with_instance_definitions(scope, &alias, &defs);
                    Some(crate::eval::reaches_temporal(body, &merged))
                })
                .unwrap_or(false),
            _ => false,
        })
    }

    /// `body`, the operator `name` applied to its arguments, expanded in turn by `expand`,
    /// given the depth inside it, or `None` once the formula is past its limits, with the
    /// reason recorded.
    fn expand_body(
        &self,
        name: &Arc<str>,
        body: &Expr,
        depth: usize,
        expand: &dyn Fn(usize) -> Expr,
    ) -> Option<Expr> {
        if self.unsupported.borrow().is_some() {
            return None;
        }
        let operator = || match name.split_once('!') {
            Some((alias, op)) if !name.starts_with('\\') => {
                format!("{}!{}", instance_display(alias), name_shown(op))
            }
            _ => written_name(name).to_string(),
        };
        if self.mode == Classification::Syntactic && depth >= MAX_RECURSION_DEPTH {
            self.unsupported.replace(Some(format!(
                "the temporal operator `{}` is still not fully expanded after \
                 {MAX_RECURSION_DEPTH} nested calls",
                operator()
            )));
            return None;
        }
        let (limit, remedy) = match self.mode {
            Classification::Syntactic => (MAX_EXPANDED_NODES, ""),
            Classification::Rewriting => (MAX_REWRITTEN_NODES, REWRITING_EXPANDS_BOTH),
        };
        let nodes = self.expanded_nodes.get();
        let nodes = nodes + node_count(body, limit - nodes);
        self.expanded_nodes.set(nodes);
        if nodes >= limit {
            self.unsupported.replace(Some(format!(
                "the temporal formula is too large once its operators are expanded: more than \
                 {limit} nodes, reached in `{}`{remedy}",
                operator()
            )));
            return None;
        }
        self.expanding.borrow_mut().push(name.clone());
        let inlined = expand(depth + 1);
        self.expanding.borrow_mut().pop();
        Some(inlined)
    }

    /// The instances of `body` for the values of `var` in `domain`, joined; `None`
    /// when the constants are not known or `domain` cannot be enumerated.
    fn instances_of(
        &self,
        quantifier: &Expr,
        scope: &DefinitionMap,
        level: usize,
        depth: usize,
    ) -> Option<Expr> {
        let (var, domain, body) = match quantifier {
            Expr::Forall(var, domain, body) | Expr::Exists(var, domain, body) => {
                (var, domain, body)
            }
            _ => return None,
        };
        let Ok(Value::Set(elements)) =
            crate::eval::eval_constant_domain(domain, self.vars, self.constants?, scope)
        else {
            return None;
        };
        let universal = matches!(quantifier, Expr::Forall(..));
        let operator = self.expanding.borrow().last().unwrap_or(var).clone();
        let joined = elements
            .iter()
            .filter_map(|element| {
                let instance = with_value(var, element.clone(), body);
                self.expand_body(&operator, &instance, depth, &|depth| {
                    self.normalize(&instance, scope, level, depth)
                })
            })
            .reduce(|earlier, instance| {
                if universal {
                    Expr::And(Box::new(earlier), Box::new(instance))
                } else {
                    Expr::Or(Box::new(earlier), Box::new(instance))
                }
            });
        Some(joined.unwrap_or(Expr::Lit(Value::Bool(universal))))
    }

    fn normalize(&self, expr: &Expr, scope: &DefinitionMap, level: usize, depth: usize) -> Expr {
        stacker::maybe_grow(
            crate::eval::STACK_RED_ZONE,
            crate::eval::STACK_GROWTH,
            || self.normalize_node(expr, scope, level, depth),
        )
    }

    fn normalize_node(
        &self,
        expr: &Expr,
        scope: &DefinitionMap,
        level: usize,
        depth: usize,
    ) -> Expr {
        let recurse = |e: &Expr| self.normalize(e, scope, level, depth);
        if let Expr::LabeledAction(_, labeled) = expr
            && labels_temporal_formula(labeled)
        {
            return recurse(labeled);
        }
        if self.mode == Classification::Syntactic {
            let rebuilt = match expr {
                Expr::Implies(l, r) => {
                    Some(Expr::Implies(Box::new(recurse(l)), Box::new(recurse(r))))
                }
                Expr::Not(inner) => Some(Expr::Not(Box::new(recurse(inner)))),
                Expr::Equiv(l, r) => Some(Expr::Equiv(Box::new(recurse(l)), Box::new(recurse(r)))),
                Expr::If(cond, then_branch, else_branch) => {
                    Some(match self.constant_value(cond, scope) {
                        Some(Value::Bool(true)) => recurse(then_branch),
                        Some(Value::Bool(false)) => recurse(else_branch),
                        _ => Expr::If(
                            Box::new(recurse(cond)),
                            Box::new(recurse(then_branch)),
                            Box::new(recurse(else_branch)),
                        ),
                    })
                }
                Expr::Always(inner) | Expr::Eventually(inner) => {
                    let inner = recurse(inner);
                    Some(match expr {
                        _ if self.constants.is_some() && is_suffix_invariant(&inner) => inner,
                        Expr::Always(_) => Expr::Always(Box::new(inner)),
                        _ => Expr::Eventually(Box::new(inner)),
                    })
                }
                _ => None,
            };
            if let Some(rebuilt) = rebuilt {
                return rebuilt;
            }
        }
        match expr {
            Expr::And(l, r) => Expr::And(Box::new(recurse(l)), Box::new(recurse(r))),
            Expr::Or(l, r) => Expr::Or(Box::new(recurse(l)), Box::new(recurse(r))),
            Expr::Implies(l, r) => {
                let (guard, body) = (recurse(l), recurse(r));
                self.guarded(guard, body, scope)
            }
            Expr::Not(inner) => {
                if let Expr::If(cond, then_branch, else_branch) = inner.as_ref()
                    && !self.refers_to_state(cond, scope)
                {
                    let branches = Expr::If(
                        cond.clone(),
                        Box::new(Expr::Not(then_branch.clone())),
                        Box::new(Expr::Not(else_branch.clone())),
                    );
                    return recurse(&branches);
                }
                let inner = recurse(inner);
                if has_temporal_operator(&inner) {
                    negate(inner)
                } else {
                    Expr::Not(Box::new(inner))
                }
            }
            Expr::If(cond, then_branch, else_branch) => {
                let (then_branch, else_branch) = (recurse(then_branch), recurse(else_branch));
                if !has_temporal_operator(&then_branch) && !has_temporal_operator(&else_branch) {
                    return expr.clone();
                }
                let cond = recurse(cond);
                if self.refers_to_state(&cond, scope) {
                    return Expr::If(Box::new(cond), Box::new(then_branch), Box::new(else_branch));
                }
                Expr::And(
                    Box::new(self.guarded(cond.clone(), then_branch, scope)),
                    Box::new(self.guarded(Expr::Not(Box::new(cond)), else_branch, scope)),
                )
            }
            Expr::Always(inner) => always(recurse(inner)),
            Expr::Eventually(inner) => eventually(recurse(inner)),
            Expr::LeadsTo(l, r) => Expr::LeadsTo(Box::new(recurse(l)), Box::new(recurse(r))),
            Expr::Forall(_, _, body) | Expr::Exists(_, _, body)
                if self.constants.is_some() && self.has_deferred_call(body, scope) =>
            {
                self.instances_of(expr, scope, level, depth)
                    .unwrap_or_else(|| expr.clone())
            }
            Expr::Forall(var, domain, body) | Expr::Exists(var, domain, body) => {
                let inside = level.max(crate::substitution::level_inside(var));
                let body = self.normalize(body, scope, inside, depth);
                let rebuilt = |b: Expr| match expr {
                    Expr::Forall(..) => Expr::Forall(var.clone(), domain.clone(), Box::new(b)),
                    _ => Expr::Exists(var.clone(), domain.clone(), Box::new(b)),
                };
                rebuilt(body)
            }
            Expr::Let(name, binding, body) => {
                let recursive = crate::eval::mentions(binding, name);
                let operator = crate::eval::parameterized_let_op(binding)
                    .or_else(|| recursive.then(|| (Vec::new(), binding.as_ref())));
                let inlined = match operator {
                    Some((params, op_body)) => {
                        let mut inner = scope.clone();
                        inner.insert(name.clone(), (params, Arc::new(op_body.clone())));
                        let inside = level.max(crate::substitution::level_inside(name));
                        let inlined = self.normalize(body, &inner, inside, depth);
                        let rebind = |leaf: Expr| {
                            crate::substitution::bind_let_operator(name, binding, leaf, &inner)
                        };
                        wrap_non_temporal(inlined, &rebind)
                    }
                    None if crate::eval::reaches_temporal(body, scope)
                        || crate::eval::reaches_temporal(binding, scope) =>
                    {
                        let subs = [(name.clone(), self.as_constant(binding, scope))];
                        let applied = crate::substitution::substitute_expr(body, &subs);
                        let normalized = self.normalize(&applied, scope, level, depth);
                        bound_for_instances(normalized, body, &subs)
                    }
                    None => return expr.clone(),
                };
                if self.constants.is_some() || has_temporal_operator(&inlined) {
                    inlined
                } else {
                    expr.clone()
                }
            }
            Expr::Var(name) => self.inline(expr, name, &[], scope, level, depth),
            Expr::FnCall(name, args) => self.inline(expr, name, args, scope, level, depth),
            Expr::CustomOp(name, l, r) => {
                let args = [l.as_ref().clone(), r.as_ref().clone()];
                self.inline(expr, name, &args, scope, level, depth)
            }
            Expr::QualifiedCall(..) => self.inline_qualified(expr, scope, level, depth),
            _ => expr.clone(),
        }
    }

    fn inline_qualified(
        &self,
        call: &Expr,
        scope: &DefinitionMap,
        level: usize,
        depth: usize,
    ) -> Expr {
        let Expr::QualifiedCall(instance, op, args) = call else {
            return call.clone();
        };
        if self.stops_at(depth) {
            return call.clone();
        }
        let Some((alias, instance_defs)) = self.instance_definitions(instance) else {
            let alias = match instance.as_ref() {
                Expr::Var(alias) | Expr::FnCall(alias, _) => Some(alias),
                _ => None,
            };
            let error = alias
                .and_then(|alias| {
                    self.instances
                        .unresolved
                        .get(crate::substitution::instance_without_renames(alias))
                })
                .or(self.instances.resolution_error.as_ref());
            if let Some(error) = error {
                self.unsupported
                    .borrow_mut()
                    .get_or_insert_with(|| error.clone());
            }
            return call.clone();
        };
        let key = instance_key(&alias, op);
        let Some((params, body)) = instance_defs.get(&key) else {
            return call.clone();
        };
        if params.len() != args.len() {
            return call.clone();
        }
        let merged = crate::eval::with_instance_definitions(scope, &alias, &instance_defs);
        if !crate::eval::reaches_temporal(body, &merged) || self.defers(&key, body, &merged) {
            return call.clone();
        }
        let prefix = instance_key(&alias, "");
        let qualified: Vec<(Arc<str>, Expr)> = instance_defs
            .keys()
            .filter_map(|key| {
                let name = key.strip_prefix(&*prefix)?;
                let call = Expr::QualifiedCall(instance.clone(), name.into(), Vec::new());
                Some((key.clone(), call))
            })
            .collect();
        let arguments = self.arguments(params, args, scope);
        if passes_its_own_name(body, &arguments) {
            return call.clone();
        }
        let subs: Vec<_> = arguments.iter().cloned().chain(qualified).collect();
        let applied = crate::substitution::with_distinct_binders(&[], body, &subs, level).1;
        let expand = |depth| {
            let normalized = self.normalize(&applied, scope, level, depth);
            bound_for_instances(normalized, body, &arguments)
        };
        self.expand_body(&key, &applied, depth, &expand)
            .filter(|inlined| self.constants.is_some() || has_temporal_operator(inlined))
            .unwrap_or_else(|| call.clone())
    }

    /// Whether a property being rewritten keeps the calls at `depth` as they are.
    fn stops_at(&self, depth: usize) -> bool {
        self.mode == Classification::Rewriting && depth >= MAX_INLINE_DEPTH
    }

    fn instance_definitions(&self, instance: &Expr) -> Option<(Arc<str>, DefinitionMap)> {
        match instance {
            Expr::Var(alias) => {
                let resolved = |alias: &str| self.instances.resolved.get(alias);
                let defs = crate::substitution::instance_or_copy(alias, resolved)?;
                Some((alias.clone(), defs))
            }
            Expr::FnCall(alias, args) => {
                let templates = |alias: &str| self.instances.parameterized.get(alias);
                let template = crate::substitution::template_or_copy(alias, templates)?;
                let defs =
                    crate::eval::resolve_parameterized_defs_symbolic(&template, args.clone());
                Some((alias.clone(), defs))
            }
            _ => None,
        }
    }

    /// The body of the operator `name` of `scope`, a definition or one a `LET` declares,
    /// applied to `args`, when that body is temporal; otherwise the call is left for the
    /// evaluator.
    fn inline(
        &self,
        call: &Expr,
        name: &Arc<str>,
        args: &[Expr],
        scope: &DefinitionMap,
        level: usize,
        depth: usize,
    ) -> Expr {
        if self.stops_at(depth) {
            return call.clone();
        }
        let Some((params, body)) = scope.get(name) else {
            return call.clone();
        };
        if params.len() != args.len() || self.defers(name, body, scope) {
            return call.clone();
        }
        let arguments = self.arguments(params, args, scope);
        if passes_its_own_name(body, &arguments) {
            return call.clone();
        }
        let applied = crate::substitution::with_distinct_binders(&[], body, &arguments, level).1;
        let is_temporal = if crate::eval::calls_itself(name, body, scope) {
            crate::eval::defines_temporal(&applied, scope)
        } else {
            crate::eval::reaches_temporal(&applied, scope)
        };
        if !is_temporal {
            return call.clone();
        }
        let expand = |depth| match args.is_empty() && level == 0 {
            true => self.expanded(body, depth),
            false => {
                let normalized = self.normalize(&applied, scope, level, depth);
                bound_for_instances(normalized, body, &arguments)
            }
        };
        self.expand_body(name, &applied, depth, &expand)
            .filter(|inlined| self.constants.is_some() || has_temporal_operator(inlined))
            .unwrap_or_else(|| call.clone())
    }

    /// The substitutions of `args` for the parameters `params` of an operator.
    fn arguments(
        &self,
        params: &[Arc<str>],
        args: &[Expr],
        scope: &DefinitionMap,
    ) -> Vec<(Arc<str>, Expr)> {
        params
            .iter()
            .cloned()
            .zip(args.iter().map(|arg| self.as_constant(arg, scope)))
            .collect()
    }

    /// Whether a definition of the module or of an instance reads `name` from outside
    /// itself, as it does a constant.
    fn is_free_in_a_definition(&self, name: &Arc<str>) -> bool {
        let known = self.free_names.borrow().get(name).copied();
        known.unwrap_or_else(|| {
            let is_free = std::iter::once(self.defs)
                .chain(self.instances.resolved.values())
                .chain(
                    self.instances
                        .parameterized
                        .values()
                        .map(|i| &i.module_defs),
                )
                .flat_map(|definitions| definitions.values())
                .any(|(params, body)| !params.contains(name) && crate::eval::mentions(body, name));
            self.free_names.borrow_mut().insert(name.clone(), is_free);
            is_free
        })
    }

    /// A quantifier around a temporal formula ranges over a set fixed at the start
    /// of the behavior; TLC rejects one whose set depends on the state, and checking
    /// it per state would give a different formula, so it is rejected here too.
    fn require_constant_domains(&self, expr: &Expr) -> Result<(), String> {
        if !has_temporal_operator(expr) {
            return Ok(());
        }
        match expr {
            Expr::Forall(var, domain, body) | Expr::Exists(var, domain, body) => {
                if self.domain_reads_state(domain) {
                    let var = written_name(var);
                    return Err(format!(
                        "a quantifier `{var} \\in ..` around a temporal formula must range over a \
                         set that does not depend on the state"
                    ));
                }
                self.require_constant_domains(body)
            }
            Expr::And(l, r)
            | Expr::Or(l, r)
            | Expr::Implies(l, r)
            | Expr::Equiv(l, r)
            | Expr::LeadsTo(l, r) => {
                self.require_constant_domains(l)?;
                self.require_constant_domains(r)
            }
            Expr::Always(e) | Expr::Eventually(e) | Expr::Not(e) => {
                self.require_constant_domains(e)
            }
            Expr::If(c, t, e) => {
                self.require_constant_domains(c)?;
                self.require_constant_domains(t)?;
                self.require_constant_domains(e)
            }
            _ => Ok(()),
        }
    }

    /// Whether the set `domain` reads the state, not counting a parameter or bound name of
    /// a definition spelled like a state variable, as in `Up(x) == 1..x`, and looking into
    /// the instances' operators it calls.
    fn domain_reads_state(&self, domain: &Expr) -> bool {
        self.refers_to_state(domain, self.defs)
            && self.reads_state_through_instances(
                &crate::substitution::with_distinct_binders(&[], domain, &[], 0).1,
                &self.definitions_apart_from_variables(self.defs),
                &std::cell::RefCell::new(BTreeSet::new()),
            )
    }

    fn definitions_apart_from_variables(&self, definitions: &DefinitionMap) -> DefinitionMap {
        definitions
            .iter()
            .map(|(name, (params, body))| {
                let (params, body) =
                    crate::substitution::with_distinct_binders(params, body, &[], 0);
                (name.clone(), (params, Arc::new(body)))
            })
            .collect()
    }

    fn reads_state_through_instances(
        &self,
        expr: &Expr,
        defs: &DefinitionMap,
        entered: &std::cell::RefCell<BTreeSet<Arc<str>>>,
    ) -> bool {
        crate::eval::references_state_through(expr, self.vars, defs, &|call| {
            let Expr::QualifiedCall(instance, op, _) = call else {
                return false;
            };
            let Some((alias, instance_defs)) = self.instance_definitions(instance) else {
                return true;
            };
            let key = instance_key(&alias, op);
            let instance_defs = self.definitions_apart_from_variables(&instance_defs);
            let Some((_, body)) = instance_defs.get(&key) else {
                return true;
            };
            entered.borrow_mut().insert(key)
                && self.reads_state_through_instances(
                    body,
                    &crate::eval::with_instance_definitions(defs, &alias, &instance_defs),
                    entered,
                )
        })
    }

    fn refers_to_state(&self, expr: &Expr, scope: &DefinitionMap) -> bool {
        crate::eval::references_state(expr, self.vars, scope)
    }

    /// `guard => body`, with a guard that refers to no state variable pushed inside
    /// the temporal operators of `body` (it has the same value in every state).
    fn guarded(&self, guard: Expr, body: Expr, scope: &DefinitionMap) -> Expr {
        let implies = |g: Expr, b: Expr| Expr::Implies(Box::new(g), Box::new(b));
        if !has_temporal_operator(&body)
            || has_temporal_operator(&guard)
            || self.refers_to_state(&guard, scope)
        {
            return implies(guard, body);
        }
        push_guard(&guard, &body).unwrap_or_else(|| implies(guard, body))
    }
}

/// The name of the definition kept under `key`, `Module!Name#copy`, that linking the modules
/// gives one that the root does not see.
fn name_of_linked_key(key: &str) -> Option<&str> {
    let (path, copy) = key.rsplit_once('#')?;
    let is_copy = !copy.is_empty() && copy.bytes().all(|byte| byte.is_ascii_digit());
    let (_, name) = path.rsplit_once('!').filter(|_| is_copy)?;
    (!name.is_empty()).then_some(name)
}

/// The name a binder or an operator a `LET` declares has in the module, before a
/// substitution gave it another.
pub(crate) fn written_name(name: &str) -> Cow<'_, str> {
    if is_local_key(name) {
        return local_name_shown(name);
    }
    let name = crate::substitution::name_without_level(name);
    let name = name_of_linked_key(name).unwrap_or(name);
    let mark = match infix_symbol(name) {
        Some(symbol) if symbol.starts_with('$') => crate::substitution::OWNED,
        _ => "$",
    };
    let written = name.split_once(mark).map_or(name, |(written, _)| written);
    Cow::Borrowed(name_shown(written))
}

/// How many nodes `expr` has, counting no further than `limit`.
fn node_count(expr: &Expr, limit: usize) -> usize {
    let counted = std::cell::Cell::new(0);
    crate::eval::refers_through_definitions(expr, &DefinitionMap::new(), &|_| {
        counted.set(counted.get() + 1);
        counted.get() >= limit
    });
    counted.get()
}

/// `expr` with `wrap` applied to each maximal subformula free of temporal operators
/// (state predicates, actions and subscripts), leaving the temporal structure intact.
fn wrap_non_temporal(expr: Expr, wrap: &dyn Fn(Expr) -> Expr) -> Expr {
    if !has_temporal_operator(&expr) {
        return wrap(expr);
    }
    let go = |e: Box<Expr>| Box::new(wrap_non_temporal(*e, wrap));
    match expr {
        Expr::Always(e) => Expr::Always(go(e)),
        Expr::Eventually(e) => Expr::Eventually(go(e)),
        Expr::Not(e) => Expr::Not(go(e)),
        Expr::And(l, r) => Expr::And(go(l), go(r)),
        Expr::Or(l, r) => Expr::Or(go(l), go(r)),
        Expr::Implies(l, r) => Expr::Implies(go(l), go(r)),
        Expr::Equiv(l, r) => Expr::Equiv(go(l), go(r)),
        Expr::LeadsTo(l, r) => Expr::LeadsTo(go(l), go(r)),
        Expr::If(c, t, e) => Expr::If(go(c), go(t), go(e)),
        Expr::Forall(v, d, b) => Expr::Forall(v, go(d), go(b)),
        Expr::Exists(v, d, b) => Expr::Exists(v, go(d), go(b)),
        Expr::BoxAction(a, v) => Expr::BoxAction(go(a), go(v)),
        Expr::DiamondAction(a, v) => Expr::DiamondAction(go(a), go(v)),
        Expr::WeakFairness(v, a) => Expr::WeakFairness(go(v), go(a)),
        Expr::StrongFairness(v, a) => Expr::StrongFairness(go(v), go(a)),
        other => other,
    }
}

/// `body` with `value` for `name`, also where an instance that a `LET` of `body` declares
/// reads it.
pub(crate) fn with_value(name: &Arc<str>, value: Value, body: &Expr) -> Expr {
    let subs = [(name.clone(), Expr::Lit(value))];
    let replaced = crate::substitution::substitute_expr(body, &subs);
    bound_for_instances(replaced, body, &subs)
}

/// Whether one of `arguments`, for a parameter that an instance a `LET` of `body` declares
/// can read, reads that parameter of another call: [`bound_for_instances`] would bind it to
/// itself.
fn passes_its_own_name(body: &Expr, arguments: &[(Arc<str>, Expr)]) -> bool {
    arguments.iter().any(|(param, argument)| {
        crate::substitution::is_read_by_instance(param, body)
            && crate::eval::mentions(argument, param)
    })
}

/// `formula`, made from `body` by replacing the names of `arguments`, with those names bound
/// where an instance a `LET` of `body` declares reads them: replaced in what the operators of
/// the instance brought into the text, and by a `LET` around each subformula without temporal
/// operators that still uses such an instance.
fn bound_for_instances(formula: Expr, body: &Expr, arguments: &[(Arc<str>, Expr)]) -> Expr {
    let read: Vec<(Arc<str>, Expr)> = arguments
        .iter()
        .filter(|(param, _)| crate::substitution::is_read_by_instance(param, body))
        .cloned()
        .collect();
    if read.is_empty() {
        return formula;
    }
    let bind = |part: Expr| match crate::substitution::uses_let_instance(&part) {
        true => read.iter().rev().fold(part, |inner, (param, argument)| {
            let binding = crate::substitution::let_binding(argument);
            Expr::Let(param.clone(), Box::new(binding), Box::new(inner))
        }),
        false => part,
    };
    wrap_non_temporal(crate::substitution::substitute_expr(&formula, &read), &bind)
}

fn always(inner: Expr) -> Expr {
    match inner {
        Expr::Always(_) => inner,
        other => Expr::Always(Box::new(other)),
    }
}

fn eventually(inner: Expr) -> Expr {
    match inner {
        Expr::Eventually(_) => inner,
        other => Expr::Eventually(Box::new(other)),
    }
}

/// `~expr` for a normalized temporal `expr`, pushed inward as far as the operators
/// allow; what cannot be pushed through stays under `~`.
fn negate(expr: Expr) -> Expr {
    let not = |e: Expr| {
        if has_temporal_operator(&e) {
            negate(e)
        } else {
            Expr::Not(Box::new(e))
        }
    };
    match expr {
        Expr::Not(inner) => *inner,
        Expr::Always(inner) => eventually(not(*inner)),
        Expr::Eventually(inner) => always(not(*inner)),
        Expr::And(l, r) => Expr::Or(Box::new(not(*l)), Box::new(not(*r))),
        Expr::Or(l, r) => Expr::And(Box::new(not(*l)), Box::new(not(*r))),
        Expr::Implies(l, r) => Expr::And(l, Box::new(not(*r))),
        Expr::Forall(var, domain, body) => Expr::Exists(var, domain, Box::new(not(*body))),
        Expr::Exists(var, domain, body) => Expr::Forall(var, domain, Box::new(not(*body))),
        other => Expr::Not(Box::new(other)),
    }
}

/// `guard => body` rewritten so the guard sits under the temporal operators, valid
/// because the guard has the same value in every state. `None` when `body` has a
/// shape the guard cannot be pushed into.
fn push_guard(guard: &Expr, body: &Expr) -> Option<Expr> {
    let implies = |b: &Expr| Expr::Implies(Box::new(guard.clone()), Box::new(b.clone()));
    let and_guard = |b: &Expr| Expr::And(Box::new(guard.clone()), Box::new(b.clone()));
    if is_state_level(body) {
        return Some(implies(body));
    }
    if let Some((p, q)) = leads_to_form(body) {
        return Some(Expr::LeadsTo(Box::new(and_guard(p)), Box::new(q.clone())));
    }
    match body {
        Expr::And(l, r) => Some(Expr::And(
            Box::new(push_guard(guard, l)?),
            Box::new(push_guard(guard, r)?),
        )),
        Expr::Or(l, r) => Some(Expr::Or(
            Box::new(push_guard(guard, l)?),
            Box::new(push_guard(guard, r)?),
        )),
        Expr::Always(inner) => match inner.as_ref() {
            Expr::Eventually(p) if is_state_level(p) => Some(always(eventually(implies(p)))),
            p if is_state_level(p) => Some(always(implies(p))),
            _ => None,
        },
        Expr::Eventually(inner) => match inner.as_ref() {
            Expr::Always(p) if is_state_level(p) => Some(eventually(always(implies(p)))),
            p if is_state_level(p) => Some(eventually(implies(p))),
            _ => None,
        },
        Expr::LeadsTo(p, q) => Some(Expr::LeadsTo(Box::new(and_guard(p)), q.clone())),
        Expr::BoxAction(action, subscript) => Some(Expr::BoxAction(
            Box::new(implies(action)),
            subscript.clone(),
        )),
        Expr::Forall(var, domain, inner) if !crate::eval::expr_references(guard, var) => {
            Some(Expr::Forall(
                var.clone(),
                domain.clone(),
                Box::new(push_guard(guard, inner)?),
            ))
        }
        _ => None,
    }
}

fn classify_into(
    expr: &Expr,
    mode: Classification,
    levels: &mut crate::level::LevelAnalysis<'_>,
    parts: &mut Vec<PropertyPart>,
) -> Result<(), String> {
    if is_state_level(expr) {
        parts.push(PropertyPart::Init(expr.clone()));
        return Ok(());
    }
    match expr {
        Expr::And(l, r) => {
            classify_into(l, mode, levels, parts)?;
            classify_into(r, mode, levels, parts)
        }
        Expr::Or(_, _) if mode == Classification::Syntactic => {
            parts.push(PropertyPart::Liveness(expr.clone()));
            Ok(())
        }
        Expr::Or(l, r) => {
            let mut left = Vec::new();
            classify_into(l, mode, levels, &mut left)?;
            let mut right = Vec::new();
            classify_into(r, mode, levels, &mut right)?;
            match (left.as_slice(), right.as_slice()) {
                ([PropertyPart::Liveness(l)], [PropertyPart::Liveness(r)]) => {
                    parts.push(PropertyPart::Liveness(merge_disjuncts(l, r)?));
                    Ok(())
                }
                _ => Err(format!(
                    "a disjunction with a disjunct that is not a liveness property (such as \
                     `x = 1 \\/ <>P` or `[]P \\/ []Q`){LEGACY_UNSUPPORTED}"
                )),
            }
        }
        Expr::Always(inner) if is_state_level(inner) => {
            use crate::level::Level;
            let inner_levels = levels.levels(inner);
            if inner_levels.exact == Level::Action {
                return Err("[] followed by an action not of the form [A]_v".to_string());
            }
            if inner_levels.bound <= Level::State || mode == Classification::Rewriting {
                parts.push(PropertyPart::Invariant((**inner).clone()));
            } else {
                parts.push(PropertyPart::Liveness(expr.clone()));
            }
            Ok(())
        }
        Expr::BoxAction(_, _) => {
            parts.push(PropertyPart::Action(expr.clone()));
            Ok(())
        }
        Expr::Forall(var, domain, body) => {
            let bind = |inner: Expr| Expr::Forall(var.clone(), domain.clone(), Box::new(inner));
            let mut has_liveness = false;
            let mut body_parts = Vec::new();
            classify_into(body, mode, levels, &mut body_parts)?;
            for part in body_parts {
                match part {
                    PropertyPart::Init(p) => parts.push(PropertyPart::Init(bind(p))),
                    PropertyPart::Invariant(p) => parts.push(PropertyPart::Invariant(bind(p))),
                    PropertyPart::Action(f) => parts.push(PropertyPart::Action(bind(f))),
                    PropertyPart::Liveness(f) if mode == Classification::Rewriting => {
                        let temporal = if is_state_level(&f) {
                            always(eventually(f))
                        } else {
                            f
                        };
                        parts.push(PropertyPart::Liveness(bind(temporal)));
                    }
                    PropertyPart::Liveness(_) => has_liveness = true,
                }
            }
            if has_liveness {
                parts.push(PropertyPart::Liveness(expr.clone()));
            }
            Ok(())
        }
        _ if mode == Classification::Syntactic => {
            parts.push(PropertyPart::Liveness(expr.clone()));
            Ok(())
        }
        _ => {
            parts.push(PropertyPart::Liveness(liveness_form(expr)?));
            Ok(())
        }
    }
}

const LEGACY_UNSUPPORTED: &str = " is not supported in a PROPERTY by the legacy liveness engine; \
     the tableau engine checks it (`--liveness-engine tableau`, MCP `liveness_engine: \"tableau\"`)";

/// The disjunction of two properties in the forms `liveness_form` returns, as one
/// such form. Only `<>P \/ <>Q` (`<>(P \/ Q)`) and `[]<>P \/ []<>Q` (`[]<>(P \/ Q)`:
/// a behavior with infinitely many `P \/ Q` states has infinitely many `P` states or
/// infinitely many `Q` states) have one; a behavior violates any other disjunction
/// only when it violates both disjuncts, which the per-property search cannot express.
fn merge_disjuncts(l: &Expr, r: &Expr) -> Result<Expr, String> {
    let or = |p: &Expr, q: &Expr| Expr::Or(Box::new(p.clone()), Box::new(q.clone()));
    match (l, r) {
        (Expr::Eventually(p), Expr::Eventually(q)) if is_state_level(p) && is_state_level(q) => {
            Ok(eventually(or(p, q)))
        }
        (p, q) if is_state_level(p) && is_state_level(q) => Ok(or(p, q)),
        _ => Err(format!(
            "a disjunction of temporal formulas other than `<>P \\/ <>Q` or `[]<>P \\/ []<>Q` \
             (such as `[]<>P \\/ <>[]Q`){LEGACY_UNSUPPORTED}"
        )),
    }
}

/// `expr` in a form `liveness::find_violation` checks, or why the legacy engine has
/// none for it.
pub(crate) fn liveness_form(expr: &Expr) -> Result<Expr, String> {
    let unsupported = |what: &str| Err(format!("{what}{LEGACY_UNSUPPORTED}"));
    match expr {
        Expr::Or(l, r) => merge_disjuncts(&liveness_form(l)?, &liveness_form(r)?),
        Expr::LeadsTo(p, q) if is_state_level(p) && is_state_level(q) => Ok(expr.clone()),
        Expr::Eventually(inner) => match inner.as_ref() {
            Expr::Always(p) if is_state_level(p) => Ok(expr.clone()),
            other if is_state_level(other) => Ok(expr.clone()),
            _ => unsupported("`<>` applied to a temporal formula"),
        },
        Expr::Always(inner) => {
            if let Some((p, q)) = leads_to_form(expr) {
                return Ok(Expr::LeadsTo(Box::new(p.clone()), Box::new(q.clone())));
            }
            match inner.as_ref() {
                Expr::Eventually(p) if is_state_level(p) => Ok((**p).clone()),
                _ => unsupported("a `[]` formula other than `[]P`, `[]<>P` or `[](P => <>Q)`"),
            }
        }
        Expr::Exists(var, domain, body) => match distribute_exists(var, domain, body) {
            Some(property) => Ok(property),
            None => unsupported("`\\E x \\in S : P` with a body other than `<>Q` or `[]<>Q`"),
        },
        Expr::WeakFairness(_, _) | Expr::StrongFairness(_, _) => {
            unsupported("a fairness formula (`WF`/`SF`)")
        }
        Expr::BoxAction(_, _) | Expr::DiamondAction(_, _) => {
            unsupported("an action-level formula other than a `[][A]_v` conjunct")
        }
        Expr::Implies(_, _) | Expr::If(_, _, _) => unsupported(
            "a temporal formula guarded by a condition on the state (`P => []Q`, `IF P THEN ..`)",
        ),
        _ => unsupported("this temporal formula"),
    }
}

#[derive(Debug, Clone)]
pub struct GuardEval {
    pub expression: String,
    pub result: bool,
    pub bindings: Vec<(String, Value)>,
}

#[derive(Debug, Clone)]
pub struct TransitionWithGuards {
    pub transition: Transition,
    pub guards: Vec<GuardEval>,
    pub parameter_bindings: Vec<(String, Value)>,
}

#[derive(Debug, Clone)]
pub struct VarChange {
    pub state_idx: usize,
    pub path: String,
    pub old_value: Value,
    pub new_value: Value,
    pub action: Option<Arc<str>>,
}

#[derive(Debug, Clone)]
pub struct SubExprEval {
    pub expression: String,
    pub value: Value,
    pub passed: bool,
}

#[derive(Debug, Clone)]
pub struct InvariantViolationInfo {
    pub name: String,
    pub failing_bindings: Vec<(String, Value)>,
    pub subexpression_evals: Vec<SubExprEval>,
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::{Env, Expr, Value, last_index_of};
    use crate::intern::signature;

    fn names(texts: &[&str]) -> Vec<Arc<str>> {
        texts.iter().map(|&text| text.into()).collect()
    }

    fn number(value: &Value) -> i64 {
        match value {
            Value::Int(number) => *number,
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn a_name_is_found_among_names_with_the_same_signature() {
        let texts = [
            "received_a_messages",
            "received_b_messages",
            "c",
            "d",
            "e",
            "f",
            "received_g_messages",
        ];
        assert_eq!(signature(texts[0]), signature(texts[1]));
        let mut env = Env::new();
        for (value, name) in names(&texts).into_iter().enumerate() {
            assert!(env.insert(name, Value::Int(value as i64)).is_none());
        }
        let found = |env: &Env, text: &str| env.get(&text.into()).map(number);
        assert_eq!(
            texts.map(|text| found(&env, text)),
            [0, 1, 2, 3, 4, 5, 6].map(Some)
        );
        assert_eq!(found(&env, "received_h_messages"), None);
        assert_eq!(
            env.remove(&"received_b_messages".into())
                .map(|v| number(&v)),
            Some(1)
        );
        assert_eq!(found(&env, "received_a_messages"), Some(0));
        assert_eq!(found(&env, "received_b_messages"), None);
        assert_eq!(found(&env, "received_g_messages"), Some(6));
        assert_eq!(
            env.insert("c".into(), Value::Int(9)).map(|v| number(&v)),
            Some(2)
        );
        assert_eq!(found(&env, "c"), Some(9));
    }

    #[test]
    fn names_bound_together_are_read_together_in_any_order() {
        let bound = names(&["x", "y", "z", "u", "v", "w"]);
        let values: Vec<Value> = (0..6).map(Value::Int).collect();
        let mut env: Env = [("y".into(), Value::Int(7)), ("k".into(), Value::Int(8))]
            .into_iter()
            .collect();
        env.bind_each(&bound, &values);
        let read = |texts: &[&str]| {
            let values = |names: &[Arc<str>]| {
                let found = env.values_of(names);
                found.map(|value| value.map(number)).collect::<Vec<_>>()
            };
            values(&names(texts))
        };
        assert_eq!(read(&["x", "y", "z"]), [Some(0), Some(1), Some(2)]);
        assert_eq!(
            read(&["w", "none", "k", "x"]),
            [Some(5), None, Some(8), Some(0)]
        );
        assert_eq!(env.iter().count(), 7);
        let all = env.all_values_of(&bound).unwrap();
        assert_eq!((all.capacity(), all), (6, values));
        assert!(env.all_values_of(&names(&["x", "none"])).is_none());
    }

    #[test]
    fn the_last_of_equal_signatures_is_found_in_and_before_whole_chunks() {
        for length in 0..20 {
            for place in 0..length {
                let mut signatures = vec![0; length];
                signatures[place] = 1;
                assert_eq!(last_index_of(&signatures, 1), Some(place));
                assert_eq!(last_index_of(&signatures, 2), None);
            }
            assert_eq!(last_index_of(&vec![1; length], 1), length.checked_sub(1));
        }
    }

    /// The parser inlines definitions, so the expressions of a spec can be a large
    /// part of the memory of a run.
    #[test]
    fn an_expression_node_takes_at_most_64_bytes() {
        assert!(size_of::<Expr>() <= 64, "{}", size_of::<Expr>());
    }
}
