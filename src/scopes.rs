//! Names kept apart so that each means what it means where it is written.
//!
//! The evaluator looks a name up where it is used: a bound name and the definition of a
//! `LET` operator are in scope in every operator called from there too. In TLA+ a name
//! belongs to the text that binds it. The two agree as long as no binder has the name of
//! something that an operator called inside it reads, so such a binder gets another name
//! before the spec is evaluated ([`separate_names`], [`separate_instances`]).

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;

use crate::ast::{Expr, FairnessConstraint, SafetyProperty, Spec};
use crate::eval::{
    Definitions, Fingerprint, fingerprint_of, let_definition, names_in, visit_subexpressions,
};
use crate::substitution::{
    SharedDefinitions, is_exchangeable, name_without_level, separated, uses_let_instance,
};

/// The fingerprints of the `LET`s, quantifiers, conjunctions and disjunctions of one text, by
/// address, so that one of a text nested in others is not computed again for each of those:
/// each is made of those of its parts.
#[derive(Default)]
struct Texts(HashMap<*const Expr, Fingerprint>);

impl Texts {
    /// Of the text `expr`, which must outlive the use of the result.
    fn of(expr: &Expr) -> Self {
        let mut texts = Self::default();
        texts.add(expr);
        texts
    }

    fn add(&mut self, expr: &Expr) -> Fingerprint {
        let fingerprint = match parts_of(expr) {
            Some((name, parts)) => {
                combined(expr, name, parts.into_iter().map(|part| self.add(part)))
            }
            None => return fingerprint_of(&[expr]),
        };
        self.0.insert(std::ptr::from_ref(expr), fingerprint);
        fingerprint
    }

    fn fingerprint(&self, expr: &Expr) -> Fingerprint {
        if let Some(fingerprint) = self.0.get(&std::ptr::from_ref(expr)) {
            return *fingerprint;
        }
        match parts_of(expr) {
            Some((name, parts)) => {
                let parts = parts.into_iter().map(|part| self.fingerprint(part));
                combined(expr, name, parts)
            }
            None => fingerprint_of(&[expr]),
        }
    }

    fn inside(&self, inside: &[&Expr]) -> Vec<Fingerprint> {
        inside.iter().map(|expr| self.fingerprint(expr)).collect()
    }
}

/// The name that `expr` binds and its parts, for the kinds of expression that [`Texts`]
/// makes the fingerprint of from those of the parts.
fn parts_of(expr: &Expr) -> Option<(Option<&Arc<str>>, Vec<&Expr>)> {
    match expr {
        Expr::Let(name, first, second)
        | Expr::Forall(name, first, second)
        | Expr::Exists(name, first, second) => Some((Some(name), vec![first, second])),
        Expr::And(first, second) | Expr::Or(first, second) => Some((None, vec![first, second])),
        _ => None,
    }
}

fn combined(
    expr: &Expr,
    name: Option<&Arc<str>>,
    parts: impl Iterator<Item = Fingerprint>,
) -> Fingerprint {
    let parts: Vec<Fingerprint> = parts.collect();
    fingerprint_of(&(std::mem::discriminant(expr), name, parts))
}

/// The new name of each binder, by its name and, for one kept apart from others of that
/// name, the text it is around, so every copy of a definition gets the same names.
type GivenNames = BTreeMap<(Arc<str>, Vec<Fingerprint>), Arc<str>>;

/// The names the binders of a spec get. A binder is any place that gives a name a
/// meaning in a part of the text: a quantifier and the like, an operator's parameter, a
/// `LAMBDA`'s, or a `LET`.
pub(crate) struct Separation {
    /// The names every binder is kept apart from.
    taken: BTreeSet<Arc<str>>,
    /// The names of several binders that a `LET` operator or function reads, or of a `LET`
    /// value that some step primes: a value has no next value, whatever else has its name.
    shared: BTreeSet<Arc<str>>,
    given: RefCell<GivenNames>,
    /// Those of the operator whose binders are being named.
    texts: RefCell<Texts>,
    used: Rc<RefCell<UsedNames>>,
}

/// The names of a spec, and the first number to try for the next name made from each.
struct UsedNames {
    names: HashSet<Arc<str>>,
    next: BTreeMap<Arc<str>, usize>,
}

impl UsedNames {
    fn of(names: HashSet<Arc<str>>) -> Rc<RefCell<Self>> {
        let next = BTreeMap::new();
        Rc::new(RefCell::new(Self { names, next }))
    }

    fn unused(&mut self, name: &str) -> Arc<str> {
        let written = name_without_level(name);
        let level = self.next.entry(written.into()).or_default();
        loop {
            let new = crate::substitution::name_at_level(written, *level);
            *level += 1;
            if self.names.insert(new.clone()) {
                return new;
            }
        }
    }
}

impl Separation {
    fn renames_some(&self) -> bool {
        !(self.taken.is_empty() && self.shared.is_empty())
    }

    fn concerns(&self, name: &Arc<str>) -> bool {
        is_exchangeable(name) && (self.taken.contains(name) || self.shared.contains(name))
    }

    /// The names of the binders `names`, which are around `inside`.
    pub(crate) fn names(&self, names: &[Arc<str>], inside: &[&Expr]) -> Vec<Arc<str>> {
        names.iter().map(|name| self.name(name, inside)).collect()
    }

    fn name(&self, name: &Arc<str>, inside: &[&Expr]) -> Arc<str> {
        if !self.concerns(name) {
            return name.clone();
        }
        let around = match self.shared.contains(name) {
            true => self.texts.borrow().inside(inside),
            false => Vec::new(),
        };
        let key = (name.clone(), around);
        self.given
            .borrow_mut()
            .entry(key)
            .or_insert_with(|| self.used.borrow_mut().unused(name))
            .clone()
    }

    fn applies_to(&self, params: &[Arc<str>], body: &Expr) -> bool {
        params.iter().any(|param| self.concerns(param))
            || visit_subexpressions(body, &|part| match part {
                Expr::Forall(name, ..)
                | Expr::Exists(name, ..)
                | Expr::Choose(name, ..)
                | Expr::ChooseUnbounded(name, _)
                | Expr::FnDef(name, ..)
                | Expr::SetFilter(name, ..)
                | Expr::SetMap(name, ..) => self.concerns(name),
                Expr::Lambda(params, _) => params.iter().any(|param| self.concerns(param)),
                Expr::Let(name, binding, _) => {
                    self.concerns(name)
                        || let_definition(binding).is_some_and(|(params, _)| {
                            params.iter().any(|param| self.concerns(param))
                        })
                }
                _ => false,
            })
    }

    fn operator(
        self: &Rc<Self>,
        params: &[Arc<str>],
        body: &Expr,
    ) -> Option<(Vec<Arc<str>>, Expr)> {
        if !self.applies_to(params, body) {
            return None;
        }
        if !self.shared.is_empty() {
            self.texts.replace(Texts::of(body));
        }
        let separate = separated(params, body, self.clone());
        self.texts.take();
        Some(separate)
    }

    fn separate(self: &Rc<Self>, expr: &mut Expr) {
        if let Some((_, separate)) = self.operator(&[], expr) {
            *expr = separate;
        }
    }

    fn separate_definitions(self: &Rc<Self>, definitions: &mut Definitions) {
        let mut separate = SharedDefinitions::new();
        for definition in definitions.values_mut() {
            let written = definition.1.clone();
            if let Some((_, separate)) = separate.get(&Arc::as_ptr(&written)) {
                *definition = separate.clone();
                continue;
            }
            if let Some((params, body)) = self.operator(&definition.0, &written) {
                *definition = (params, Arc::new(body));
            }
            separate.insert(Arc::as_ptr(&written), (written, definition.clone()));
        }
    }
}

/// Calls `visit` with `expr` and each part of it, as written.
fn visit_nodes(expr: &Expr, visit: &dyn Fn(&Expr)) {
    visit_subexpressions(expr, &|part| {
        visit(part);
        false
    });
}

/// Calls `visit` with each operator of `spec`: its parameters and its body.
fn visit_operators<'a>(spec: &'a Spec, visit: &mut dyn FnMut(&'a [Arc<str>], &'a Expr)) {
    for (params, body) in spec.definitions.values() {
        visit(params, body);
    }
    spec.init
        .iter()
        .chain(&spec.next)
        .chain(&spec.invariants)
        .chain(&spec.assumes)
        .chain(&spec.temporal_assumptions)
        .chain(spec.liveness_properties.iter().map(|p| &p.formula))
        .chain(
            spec.safety_properties
                .iter()
                .map(|property| match property {
                    SafetyProperty::Init { predicate, .. } => predicate,
                    SafetyProperty::Action { formula, .. } => formula,
                }),
        )
        .chain(
            spec.fairness
                .iter()
                .flat_map(|constraint| match constraint {
                    FairnessConstraint::Weak(subscript, action)
                    | FairnessConstraint::Strong(subscript, action) => [subscript, action],
                }),
        )
        .chain(
            spec.instances
                .iter()
                .flat_map(|instance| instance.substitutions.iter().map(|(_, expr)| expr)),
        )
        .for_each(|expr| visit(&[], expr));
    for (name, domain, body) in &spec.quantified_fairness {
        visit(&[], domain);
        visit(std::slice::from_ref(name), body);
    }
}

/// What the binders and the `LET` definitions of some operators hold.
#[derive(Default)]
struct Bindings {
    /// The bodies already counted: a definition of an instance has two names, and those of
    /// the root are in the definitions of the run too.
    added: HashSet<*const Expr>,
    names: HashSet<Arc<str>>,
    /// The names the `LET` operators and functions read, those they are defined by, and those
    /// bound around a use of an instance a `LET` declares, which can read them.
    read_by_definitions: BTreeSet<Arc<str>>,
    /// The names each `LET` value reads.
    values: BTreeMap<Arc<str>, BTreeSet<Arc<str>>>,
    /// The names in `x'` and `UNCHANGED x`.
    primed: BTreeSet<Arc<str>>,
}

/// Calls `bound` with each binder of the operator `params` `body`: its names, and what they
/// are around.
fn visit_binders(params: &[Arc<str>], body: &Expr, bound: &impl Fn(&[Arc<str>], &[&Expr])) {
    bound(params, &[body]);
    visit_nodes(body, &|node| match node {
        Expr::Forall(name, _, body)
        | Expr::Exists(name, _, body)
        | Expr::Choose(name, _, body)
        | Expr::ChooseUnbounded(name, body)
        | Expr::FnDef(name, _, body)
        | Expr::SetFilter(name, _, body)
        | Expr::SetMap(name, _, body) => bound(std::slice::from_ref(name), &[body]),
        Expr::Lambda(params, body) => bound(params, &[body]),
        Expr::Let(name, binding, body) if name.as_ref() != "_params" => {
            match let_definition(binding) {
                Some((params, operator)) => {
                    bound(&params, &[operator]);
                    bound(std::slice::from_ref(name), &[binding, body]);
                }
                None => bound(std::slice::from_ref(name), &[body]),
            }
        }
        _ => {}
    });
}

impl Bindings {
    fn add(&mut self, params: &[Arc<str>], body: &Expr) {
        if !self.added.insert(std::ptr::from_ref(body)) {
            return;
        }
        let names = RefCell::new(&mut self.names);
        let count = |name: &Arc<str>| {
            let mut names = names.borrow_mut();
            if !names.contains(name) {
                names.insert(name.clone());
            }
        };
        params.iter().for_each(count);
        let read = RefCell::new(BTreeSet::new());
        let values = RefCell::new(Vec::new());
        let primed = RefCell::new(BTreeSet::new());
        visit_nodes(body, &|node| {
            crate::eval::visit_names(node, &count);
            match node {
                Expr::Prime(name) => {
                    primed.borrow_mut().insert(name.clone());
                }
                Expr::Unchanged(names) => primed.borrow_mut().extend(names.iter().cloned()),
                _ => {}
            }
            if let Expr::Let(name, binding, _) = node
                && name.as_ref() != "_params"
            {
                let mut names = names_in(binding);
                match let_definition(binding) {
                    Some((params, _)) => {
                        names.retain(|name| !params.contains(name));
                        names.insert(name.clone());
                        read.borrow_mut().append(&mut names);
                    }
                    None => values.borrow_mut().push((name.clone(), names)),
                }
            }
        });
        if uses_let_instance(body) {
            visit_binders(params, body, &|names, inside| {
                if inside.iter().any(|expr| uses_let_instance(expr)) {
                    read.borrow_mut().extend(names.iter().cloned());
                }
            });
        }
        self.primed.append(&mut primed.into_inner());
        self.read_by_definitions.append(&mut read.into_inner());
        for (name, mut names) in values.into_inner() {
            self.values.entry(name).or_default().append(&mut names);
        }
    }

    /// The names of `LET` values that some step primes, one of another binder then.
    fn primed_values(&self) -> BTreeSet<Arc<str>> {
        self.values
            .keys()
            .filter(|name| self.primed.contains(*name))
            .cloned()
            .collect()
    }

    /// The names a `LET` operator or function reads, itself or through `LET` values.
    fn reached_by_definitions(&self) -> BTreeSet<Arc<str>> {
        let mut reached = self.read_by_definitions.clone();
        let mut pending: Vec<Arc<str>> = reached.iter().cloned().collect();
        while let Some(name) = pending.pop() {
            for read in self.values.get(&name).into_iter().flatten() {
                if reached.insert(read.clone()) {
                    pending.push(read.clone());
                }
            }
        }
        reached
    }
}

/// The different texts that the binders of each of `candidates` are around, no more than
/// the two that tell it is the name of several.
struct BinderTexts<'a> {
    candidates: &'a BTreeSet<Arc<str>>,
    texts: BTreeMap<Arc<str>, BTreeSet<Vec<Fingerprint>>>,
}

impl BinderTexts<'_> {
    fn add(&mut self, params: &[Arc<str>], body: &Expr) {
        let of_body = Texts::of(body);
        let texts = RefCell::new(self);
        visit_binders(params, body, &|names, inside| {
            texts.borrow_mut().bound(names, inside, &of_body);
        });
    }

    fn bound(&mut self, names: &[Arc<str>], inside: &[&Expr], of_body: &Texts) {
        for name in names.iter().filter(|name| self.candidates.contains(*name)) {
            let texts = self.texts.entry(name.clone()).or_default();
            if texts.len() < 2 {
                texts.insert(of_body.inside(inside));
            }
        }
    }

    fn shared(self) -> BTreeSet<Arc<str>> {
        self.texts
            .into_iter()
            .filter(|(_, texts)| texts.len() > 1)
            .map(|(name, _)| name)
            .collect()
    }
}

fn global_names<'a>(
    spec: &'a Spec,
    definitions: &'a Definitions,
) -> impl Iterator<Item = &'a Arc<str>> {
    definitions.keys().chain(&spec.vars).chain(&spec.constants)
}

/// Gives another name to each binder of `spec` that has the name of a definition, a
/// variable or a constant, which the text inside it cannot mean but an operator called
/// there can (one of a module the binder's module does not see, or defined after it), and
/// to each that a `LET` operator or function inside it reads when another binder has the
/// name too: the operator can be passed to where that one is.
pub(crate) fn separate_names(spec: &mut Spec) {
    let mut bindings = Bindings::default();
    visit_operators(spec, &mut |params, body| bindings.add(params, body));
    let candidates = bindings.reached_by_definitions();
    let mut binders = BinderTexts {
        candidates: &candidates,
        texts: BTreeMap::new(),
    };
    if !bindings.read_by_definitions.is_empty() {
        visit_operators(spec, &mut |params, body| binders.add(params, body));
    }
    let mut shared = binders.shared();
    shared.extend(bindings.primed_values());
    let taken: BTreeSet<Arc<str>> = global_names(spec, &spec.definitions).cloned().collect();
    let used = bindings.names.iter().chain(&taken).cloned().collect();
    let separation = Rc::new(Separation {
        taken,
        shared,
        given: RefCell::default(),
        texts: RefCell::default(),
        used: UsedNames::of(used),
    });
    if !separation.renames_some() {
        return;
    }
    separation.separate_definitions(&mut spec.definitions);
    spec.init
        .iter_mut()
        .chain(&mut spec.next)
        .chain(&mut spec.invariants)
        .chain(&mut spec.assumes)
        .chain(&mut spec.temporal_assumptions)
        .chain(spec.liveness_properties.iter_mut().map(|p| &mut p.formula))
        .chain(
            spec.safety_properties
                .iter_mut()
                .map(|property| match property {
                    SafetyProperty::Init { predicate, .. } => predicate,
                    SafetyProperty::Action { formula, .. } => formula,
                }),
        )
        .chain(
            spec.fairness
                .iter_mut()
                .flat_map(|constraint| match constraint {
                    FairnessConstraint::Weak(subscript, action)
                    | FairnessConstraint::Strong(subscript, action) => [subscript, action],
                }),
        )
        .chain(
            spec.instances
                .iter_mut()
                .flat_map(|instance| instance.substitutions.iter_mut().map(|(_, expr)| expr)),
        )
        .for_each(|expr| separation.separate(expr));
    for (name, domain, body) in &mut spec.quantified_fairness {
        separation.separate(domain);
        if let Some((params, separate)) = separation.operator(std::slice::from_ref(name), body) {
            *body = separate;
            if let [new] = params.as_slice() {
                *name = new.clone();
            }
        }
    }
}

/// Gives another name to each binder of the instances of a spec that has the name of
/// something in `definitions`, a variable or a constant of `spec`, of a name a `LET`
/// operator or function of `spec` or of an instance reads, or of a `LET` value whose name
/// a step primes: an operator passed to one of
/// the instances is called inside its binders, and one passed to an instance's constant is
/// given what its binders hold.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn separate_instances(
    spec: &Spec,
    definitions: &Definitions,
    instances: &mut crate::eval::ResolvedInstances,
    parameterized: &mut crate::eval::ParameterizedInstances,
) {
    let mut bindings = Bindings::default();
    for (params, body) in definitions.values() {
        bindings.add(params, body);
    }
    visit_operators(spec, &mut |params, body| bindings.add(params, body));
    let of_instances = instances
        .values()
        .chain(parameterized.values().map(|instance| &instance.module_defs));
    for (params, body) in of_instances.flat_map(BTreeMap::values) {
        bindings.add(params, body);
    }
    let mut taken = bindings.reached_by_definitions();
    taken.extend(bindings.primed_values());
    taken.extend(global_names(spec, definitions).cloned());
    let used = UsedNames::of(bindings.names.iter().chain(&taken).cloned().collect());
    let of_instances = instances.values_mut().chain(
        parameterized
            .values_mut()
            .map(|instance| &mut instance.module_defs),
    );
    for instance in of_instances {
        let separation = Rc::new(Separation {
            taken: taken.clone(),
            shared: BTreeSet::new(),
            given: RefCell::default(),
            texts: RefCell::default(),
            used: used.clone(),
        });
        separation.separate_definitions(instance);
    }
}

/// Makes the copies of `LET` instances that the renaming of the binders around their uses
/// asks for, in `spec`, `definitions` and the instances of the run.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn load_renamed_instances(spec: &Spec, definitions: &Definitions) {
    if !crate::substitution::has_let_instance() {
        return;
    }
    let load = crate::substitution::load_renamed_instances;
    visit_operators(spec, &mut |_, body| load(body));
    definitions.values().for_each(|(_, body)| load(body));
    crate::eval::definitions_of_instances()
        .iter()
        .for_each(|body| load(body));
}
