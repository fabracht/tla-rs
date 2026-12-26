use std::fmt;
use std::sync::Arc;

use crate::ast::{Env, Value};
use crate::diagnostic::find_similar;
use crate::span::Span;

use super::Definitions;

#[derive(Debug, Clone)]
pub enum EvalError {
    UndefinedVar {
        name: Arc<str>,
        suggestion: Option<Arc<str>>,
        span: Option<Span>,
    },
    TypeMismatch {
        expected: &'static str,
        got: Value,
        context: Option<&'static str>,
        span: Option<Span>,
    },
    DivisionByZero {
        span: Option<Span>,
    },
    EmptyChoose {
        span: Option<Span>,
    },
    DomainError {
        message: String,
        span: Option<Span>,
    },
    NotEnumerable {
        var: Arc<str>,
        source: String,
        span: Option<Span>,
    },
    /// A comparison of values TLC cannot compare, such as an integer with a string.
    Incomparable {
        message: String,
        span: Option<Span>,
    },
    /// A question about a set or function built from an infinite set that only its
    /// elements could answer.
    Undecided {
        message: String,
        span: Option<Span>,
    },
    AssertionFailed {
        message: String,
        span: Option<Span>,
    },
    Unparsed {
        message: String,
        span: Option<Span>,
    },
}

impl EvalError {
    pub fn not_enumerable(var: Arc<str>, source: String) -> Self {
        Self::NotEnumerable {
            var: crate::substitution::InstanceAbstraction::written_variable(&var).into(),
            source,
            span: None,
        }
    }

    pub fn short_description(&self) -> String {
        match self {
            Self::UndefinedVar { name, .. } => format!(
                "undefined variable `{}`",
                crate::substitution::InstanceAbstraction::written_variable(name)
            ),
            Self::TypeMismatch { expected, got, .. } => {
                format!("expected {}, got {}", expected, value_type_name(got))
            }
            Self::DivisionByZero { .. } => "division by zero".to_string(),
            Self::EmptyChoose { .. } => "CHOOSE found no satisfying value".to_string(),
            Self::DomainError { message, .. } => message.clone(),
            Self::NotEnumerable { source, .. } => source.clone(),
            Self::Incomparable { message, .. } | Self::Undecided { message, .. } => message.clone(),
            Self::AssertionFailed { message, .. } => format!("Assertion failed: {message}"),
            Self::Unparsed { message, .. } => message.clone(),
        }
    }

    /// The error for a use of a definition that did not parse.
    pub fn unparsed(unparsed: &crate::ast::UnparsedDefinition) -> Self {
        Self::Unparsed {
            message: unparsed.to_string(),
            span: None,
        }
    }

    /// The error for an instance `name` that was not loaded: the parse failure of
    /// its `name == INSTANCE ...` definition, when that did not parse.
    pub fn missing_instance(name: &str, defs: &Definitions, kind: &str) -> Self {
        match crate::ast::unparsed_definition(defs, name) {
            Some(unparsed) => Self::unparsed(unparsed),
            None => Self::domain_error(format!(
                "{kind} {} not found",
                crate::ast::instance_display(name)
            )),
        }
    }

    /// The error of reading `name` (or `name'`) unbound: the error a deferred
    /// operator argument or `LET` definition holds under that name
    /// ([`super::global_state::with_deferred_errors`]), otherwise an undefined
    /// variable.
    pub fn undefined_var(name: Arc<str>) -> Self {
        if let Some(held) = super::global_state::deferred_error(name.trim_end_matches('\'')) {
            return held;
        }
        Self::UndefinedVar {
            name,
            suggestion: None,
            span: None,
        }
    }

    /// [`Self::undefined_var`], suggesting a similar name bound in `env` or `defs`.
    pub fn undefined_var_with_env(name: Arc<str>, env: &Env, defs: &Definitions) -> Self {
        if let Some(held) = super::global_state::deferred_error(name.trim_end_matches('\'')) {
            return held;
        }
        let written = crate::ast::written_name(&name);
        let candidates: Vec<std::borrow::Cow<str>> = env
            .keys()
            .chain(defs.keys())
            .filter(|candidate| {
                !crate::substitution::InstanceAbstraction::is_fresh_variable(candidate)
                    && !crate::ast::is_local_key(candidate)
            })
            .map(|candidate| crate::ast::written_name(candidate))
            .filter(|candidate| *candidate != written)
            .collect();
        let suggestion = find_similar(&written, candidates.iter().map(AsRef::as_ref), 2)
            .map(|found| crate::substitution::InstanceAbstraction::written_variable(found).into());
        Self::UndefinedVar {
            name,
            suggestion,
            span: None,
        }
    }

    pub fn type_mismatch(expected: &'static str, got: Value) -> Self {
        Self::TypeMismatch {
            expected,
            got,
            context: None,
            span: None,
        }
    }

    pub fn type_mismatch_ctx(expected: &'static str, got: Value, context: &'static str) -> Self {
        Self::TypeMismatch {
            expected,
            got,
            context: Some(context),
            span: None,
        }
    }

    pub fn division_by_zero() -> Self {
        Self::DivisionByZero { span: None }
    }

    pub fn empty_choose() -> Self {
        Self::EmptyChoose { span: None }
    }

    pub fn domain_error(msg: impl Into<String>) -> Self {
        Self::DomainError {
            message: msg.into(),
            span: None,
        }
    }

    pub fn incomparable(message: impl Into<String>) -> Self {
        Self::Incomparable {
            message: message.into(),
            span: None,
        }
    }

    pub fn with_span(mut self, span: Span) -> Self {
        match &mut self {
            Self::UndefinedVar { span: s, .. }
            | Self::TypeMismatch { span: s, .. }
            | Self::DivisionByZero { span: s }
            | Self::EmptyChoose { span: s }
            | Self::DomainError { span: s, .. }
            | Self::NotEnumerable { span: s, .. }
            | Self::Incomparable { span: s, .. }
            | Self::AssertionFailed { span: s, .. }
            | Self::Undecided { span: s, .. }
            | Self::Unparsed { span: s, .. } => *s = Some(span),
        }
        self
    }

    pub fn span(&self) -> Option<Span> {
        match self {
            Self::UndefinedVar { span, .. }
            | Self::TypeMismatch { span, .. }
            | Self::DivisionByZero { span }
            | Self::EmptyChoose { span }
            | Self::DomainError { span, .. }
            | Self::NotEnumerable { span, .. }
            | Self::Incomparable { span, .. }
            | Self::AssertionFailed { span, .. }
            | Self::Undecided { span, .. }
            | Self::Unparsed { span, .. } => *span,
        }
    }
}

impl fmt::Display for EvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UndefinedVar {
                name, suggestion, ..
            } => {
                write!(
                    f,
                    "undefined variable '{}'",
                    crate::substitution::InstanceAbstraction::written_variable(name)
                )?;
                if let Some(s) = suggestion {
                    write!(f, ", did you mean '{s}'?")?;
                }
                Ok(())
            }
            Self::TypeMismatch {
                expected,
                got,
                context,
                ..
            } => {
                write!(
                    f,
                    "type mismatch: expected {expected}, got {}",
                    value_type_name(got)
                )?;
                if let Some(ctx) = context {
                    write!(f, " in {ctx}")?;
                }
                Ok(())
            }
            Self::DivisionByZero { .. } => write!(f, "division by zero"),
            Self::EmptyChoose { .. } => write!(f, "CHOOSE found no matching value"),
            Self::DomainError { message, .. }
            | Self::Incomparable { message, .. }
            | Self::Undecided { message, .. }
            | Self::Unparsed { message, .. } => write!(f, "{message}"),
            Self::AssertionFailed { message, .. } => write!(f, "Assertion failed: {message}"),
            Self::NotEnumerable { var, source, .. } => write!(
                f,
                "cannot enumerate the values of {var}: the only source for it is {source}"
            ),
        }
    }
}

impl std::error::Error for EvalError {}

pub(crate) type Result<T> = std::result::Result<T, EvalError>;

pub(crate) fn value_type_name(val: &Value) -> &'static str {
    match val {
        Value::Bool(_) => "Bool",
        Value::Int(_) => "Int",
        Value::Str(_) => "Str",
        Value::Model(_) => "ModelValue",
        Value::Set(_) | Value::IntSet(_) | Value::InfiniteSet(_) | Value::LazySet(_) => "Set",
        Value::Fn(_) | Value::LazyFn(_) => "Function",
        Value::Record(_) => "Record",
        Value::Tuple(_) => "Sequence",
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_name_kept_apart_from_another_is_suggested_as_written() {
        let suggested = |name: &str| {
            let bound = [(Arc::from("count$$0"), Value::Int(1))];
            let error = EvalError::undefined_var_with_env(
                Arc::from(name),
                &bound.into_iter().collect(),
                &Definitions::new(),
            );
            match error {
                EvalError::UndefinedVar { suggestion, .. } => suggestion,
                _ => None,
            }
        };
        assert_eq!(suggested("cont").as_deref(), Some("count"));
        assert_eq!(suggested("count"), None);
    }
}
