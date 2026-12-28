//! The states a search has found, each by the index it was found at, which the traces,
//! the steps and the liveness graph refer to it by.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use crate::ast::{Env, Expr, State, Value};
use crate::eval::{Definitions, EvalError, bind_state, eval, state_value};
use crate::shared_values::StoredStates;
use crate::symmetry::{Permutation, SymmetryConfig};

/// Past this many renamings of the symmetric sets, a `VIEW` is not minimized over them.
pub(crate) const MAX_VIEW_RENAMINGS: usize = 720;

/// The cfg `VIEW`: as TLC fingerprints the view of a state rather than the state,
/// states with the same view value are one state of the search, and the first one
/// reached stands for all of them. Under `SYMMETRY` the view is the least over every
/// renaming of the state (`renamings`, the symmetry group), so states whose views
/// differ only by a renaming are one state; TLC takes the view of one renaming, so it
/// can keep several of them. `renamings` is empty without
/// symmetry, or when the group has more than [`MAX_VIEW_RENAMINGS`] elements.
pub(crate) struct StateView<'a> {
    expr: &'a Expr,
    env: RefCell<Env>,
    symmetry: &'a SymmetryConfig,
    renamings: Vec<Permutation>,
}

impl<'a> StateView<'a> {
    pub(crate) fn new(expr: &'a Expr, constants: &Env, symmetry: &'a SymmetryConfig) -> Self {
        let renamings = if symmetry.is_empty() {
            Vec::new()
        } else {
            symmetry.group(MAX_VIEW_RENAMINGS).unwrap_or_default()
        };
        Self {
            expr,
            env: RefCell::new(constants.clone()),
            symmetry,
            renamings,
        }
    }

    /// Whether the symmetry group has too many renamings to minimize the view over.
    pub(crate) fn leaves_renamings_out(&self) -> bool {
        !self.symmetry.is_empty() && self.renamings.is_empty()
    }

    fn value(
        &self,
        state: &State,
        vars: &[Arc<str>],
        defs: &Definitions,
    ) -> Result<Value, EvalError> {
        let mut env = self.env.borrow_mut();
        let mut view_of = |state: &State| {
            bind_state(&mut env, vars, state);
            state_value("VIEW", eval(self.expr, &mut env, defs)?)
        };
        let mut least = view_of(state)?;
        for renaming in &self.renamings {
            let value = view_of(&self.symmetry.permute(state, renaming))?;
            if value < least {
                least = value;
            }
        }
        Ok(least)
    }
}

/// The states found, in the order they were found. Without a `VIEW` each is there
/// once. Under one there is an entry for each view value, as in TLC: a state whose
/// view differs from one evaluation to the next, such as one that reads
/// `TLCGet("level")`, has several, each explored on its own.
pub(crate) enum FoundStates<'a> {
    Distinct(StoredStates),
    ByView {
        view: StateView<'a>,
        entries: Vec<State>,
        entry_of: HashMap<Value, usize>,
    },
}

impl<'a> FoundStates<'a> {
    pub(crate) fn new(view: Option<StateView<'a>>) -> Self {
        match view {
            None => Self::Distinct(StoredStates::default()),
            Some(view) => Self::ByView {
                view,
                entries: Vec::new(),
                entry_of: HashMap::new(),
            },
        }
    }

    pub(crate) fn len(&self) -> usize {
        match self {
            Self::Distinct(states) => states.len(),
            Self::ByView { entries, .. } => entries.len(),
        }
    }

    pub(crate) fn get(&self, index: usize) -> Option<&State> {
        match self {
            Self::Distinct(states) => states.get(index),
            Self::ByView { entries, .. } => entries.get(index),
        }
    }

    pub(crate) fn list(&self) -> Vec<&State> {
        match self {
            Self::Distinct(states) => states.iter().collect(),
            Self::ByView { entries, .. } => entries.iter().collect(),
        }
    }

    /// The view value of `state`, or `None` without a `VIEW`, where the state itself
    /// tells it from the others.
    pub(crate) fn view_value(
        &self,
        state: &State,
        vars: &[Arc<str>],
        defs: &Definitions,
    ) -> Result<Option<Value>, EvalError> {
        match self {
            Self::Distinct(_) => Ok(None),
            Self::ByView { view, .. } => view.value(state, vars, defs).map(Some),
        }
    }

    /// Whether `state`, whose [`FoundStates::view_value`] is `view_value`, was found.
    pub(crate) fn contains(&self, state: &State, view_value: Option<&Value>) -> bool {
        match self {
            Self::Distinct(states) => states.position(state).is_some(),
            Self::ByView { entry_of, .. } => {
                view_value.is_some_and(|value| entry_of.contains_key(value))
            }
        }
    }

    /// The index of `state`, or `None` when it was not found or a `VIEW` tells the states apart.
    pub(crate) fn position(&self, state: &State) -> Option<usize> {
        match self {
            Self::Distinct(states) => states.position(state),
            Self::ByView { .. } => None,
        }
    }

    /// Adds `state` to the search: its index and whether it is new. The index is that
    /// of an equal state already found or, under a `VIEW`, of the first state found
    /// with the same view. The view is evaluated unless `view_value` is known.
    pub(crate) fn insert(
        &mut self,
        state: State,
        view_value: Option<Value>,
        vars: &[Arc<str>],
        defs: &Definitions,
    ) -> Result<(usize, bool), EvalError> {
        match self {
            Self::Distinct(states) => Ok(states.insert(state)),
            Self::ByView {
                view,
                entries,
                entry_of,
            } => {
                let value = match view_value {
                    Some(value) => value,
                    None => view.value(&state, vars, defs)?,
                };
                if let Some(&index) = entry_of.get(&value) {
                    return Ok((index, false));
                }
                let index = entries.len();
                entry_of.insert(value, index);
                entries.push(state);
                Ok((index, true))
            }
        }
    }

    /// Whether a state has more than one entry.
    pub(crate) fn repeats_a_state(&self) -> bool {
        match self {
            Self::Distinct(_) => false,
            Self::ByView { entries, .. } => {
                let mut seen = HashSet::with_capacity(entries.len());
                !entries.iter().all(|state| seen.insert(state))
            }
        }
    }
}
