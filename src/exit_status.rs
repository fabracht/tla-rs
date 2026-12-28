use crate::checker::{CheckResult, CheckStats, InvariantState, PrepareSpecError};
use crate::config::ConfigError;
use crate::eval::EvalError;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExitStatus {
    Success,
    Failure,
    ViolationAssumption,
    ViolationPostcondition,
    ViolationDeadlock,
    ViolationSafety,
    ViolationLiveness,
    ViolationAssert,
    FailureSpecEval,
    FailureSafetyEval,
    ErrorSpecParse,
    ErrorConfigParse,
    Error,
}

impl ExitStatus {
    pub fn code(self) -> u8 {
        match self {
            ExitStatus::Success => 0,
            ExitStatus::Failure => 1,
            ExitStatus::ViolationAssumption | ExitStatus::ViolationPostcondition => 10,
            ExitStatus::ViolationDeadlock => 11,
            ExitStatus::ViolationSafety => 12,
            ExitStatus::ViolationLiveness => 13,
            ExitStatus::ViolationAssert => 14,
            ExitStatus::FailureSpecEval => 75,
            ExitStatus::FailureSafetyEval => 76,
            ExitStatus::ErrorSpecParse => 150,
            ExitStatus::ErrorConfigParse => 151,
            ExitStatus::Error => 255,
        }
    }

    fn of_violations(stats: &CheckStats) -> Option<Self> {
        match (
            stats.violation_count,
            stats.violations_by_invariant.is_empty(),
        ) {
            (0, _) => None,
            (_, false) => Some(ExitStatus::ViolationSafety),
            (_, true) => Some(ExitStatus::ViolationLiveness),
        }
    }

    fn of_eval_error(error: &EvalError, otherwise: Self) -> Self {
        match error {
            EvalError::Unparsed { .. } => ExitStatus::ErrorSpecParse,
            _ => otherwise,
        }
    }

    fn of_limit(stats: &CheckStats, quick_mode: bool) -> Self {
        match Self::of_violations(stats) {
            Some(status) => status,
            None if quick_mode => ExitStatus::Success,
            None => ExitStatus::Failure,
        }
    }
}

impl CheckResult {
    pub fn exit_status(&self, quick_mode: bool) -> ExitStatus {
        match self {
            CheckResult::Ok(stats) => {
                ExitStatus::of_violations(stats).unwrap_or(ExitStatus::Success)
            }
            CheckResult::PostconditionFailure(..) => ExitStatus::ViolationPostcondition,
            CheckResult::InvariantViolation(..) => ExitStatus::ViolationSafety,
            CheckResult::RefinementViolation(..)
            | CheckResult::LivenessViolation(..)
            | CheckResult::PropertyViolation(..) => ExitStatus::ViolationLiveness,
            CheckResult::Deadlock(..) => ExitStatus::ViolationDeadlock,
            CheckResult::NextError(EvalError::AssertionFailed { .. }, ..)
            | CheckResult::SuccessorError(_, EvalError::AssertionFailed { .. }, ..)
            | CheckResult::InvariantError(
                EvalError::AssertionFailed { .. },
                ..,
                InvariantState::Excluded,
                _,
            ) => ExitStatus::ViolationAssert,
            CheckResult::InvariantError(error, .., InvariantState::Explored, _) => {
                ExitStatus::of_eval_error(error, ExitStatus::FailureSafetyEval)
            }
            CheckResult::InitError(error, _)
            | CheckResult::NextError(error, ..)
            | CheckResult::SuccessorError(_, error, ..)
            | CheckResult::InvariantError(error, ..) => {
                ExitStatus::of_eval_error(error, ExitStatus::FailureSpecEval)
            }
            CheckResult::LivenessError(error, _) => {
                ExitStatus::of_eval_error(&error.error, ExitStatus::Error)
            }
            CheckResult::NoInitialStates => ExitStatus::Error,
            CheckResult::MaxStatesExceeded { stats, .. } => ExitStatus::of_limit(stats, quick_mode),
            CheckResult::MaxDepthExceeded { stats, .. } | CheckResult::MaxTimeExceeded(stats) => {
                ExitStatus::of_limit(stats, false)
            }
            CheckResult::PrepareError(error) => error.exit_status(),
        }
    }
}

impl PrepareSpecError {
    pub fn exit_status(&self) -> ExitStatus {
        match self {
            PrepareSpecError::AssumeViolation(_) => ExitStatus::ViolationAssumption,
            PrepareSpecError::AssumeError(_, error) => {
                ExitStatus::of_eval_error(error, ExitStatus::ViolationAssumption)
            }
            PrepareSpecError::InstanceError(error) => {
                ExitStatus::of_eval_error(error, ExitStatus::FailureSpecEval)
            }
            PrepareSpecError::ModuleParse(_) => ExitStatus::ErrorSpecParse,
            PrepareSpecError::MissingConstants(_)
            | PrepareSpecError::RefinementConfigError(_)
            | PrepareSpecError::LivenessProperty(_)
            | PrepareSpecError::ConstantSubstitution(_)
            | PrepareSpecError::FalseConstant(_)
            | PrepareSpecError::MissingInit => ExitStatus::ErrorConfigParse,
            PrepareSpecError::InvalidSymmetry(..)
            | PrepareSpecError::NonModelValueSymmetry(..)
            | PrepareSpecError::ConstantPostcondition(_) => ExitStatus::Error,
        }
    }
}

impl ConfigError {
    pub fn exit_status(&self) -> ExitStatus {
        match self {
            ConfigError::UnparsedDefinition(_) => ExitStatus::ErrorSpecParse,
            ConfigError::Invalid(_) => ExitStatus::ErrorConfigParse,
            ConfigError::Postcondition(_) => ExitStatus::Error,
        }
    }
}
