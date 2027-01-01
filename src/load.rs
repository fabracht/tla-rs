use std::path::{Path, PathBuf};
use std::sync::Arc;

use crate::Source;
use crate::ast::{Env, Spec, Value};
use crate::checker::{CheckerConfig, LivenessEngine};
use crate::config::{
    apply_config, is_replaced_set, legacy_temporal_warning, override_operators,
    override_operators_without_cfg, parse_cfg,
};
use crate::parser::parse_root;
use crate::source::{read_module, read_text};
use crate::span::{Span, Spanned};

pub struct Prepared {
    pub spec: Spec,
    pub source: Source,
    pub domains: Env,
    pub spec_path: PathBuf,
    pub checker_config: CheckerConfig,
    pub warnings: Vec<Spanned<String>>,
}

#[derive(Debug)]
pub enum PrepareError {
    Io(String),
    Parse { message: String, span: Option<Span> },
    Config(String),
}

impl std::fmt::Display for PrepareError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            PrepareError::Io(m) | PrepareError::Config(m) => write!(f, "{}", m),
            PrepareError::Parse { message, .. } => write!(f, "{}", message),
        }
    }
}

impl std::error::Error for PrepareError {}

pub fn prepare_from_path(
    spec_path: &Path,
    config_path: Option<&Path>,
    constants: &[(Arc<str>, Value)],
) -> Result<Prepared, PrepareError> {
    prepare_from_path_with_engine(spec_path, config_path, constants, LivenessEngine::default())
}

/// [`prepare_from_path`] for a chosen liveness engine, which decides how the cfg's
/// `PROPERTY` definitions are classified.
pub fn prepare_from_path_with_engine(
    spec_path: &Path,
    config_path: Option<&Path>,
    constants: &[(Arc<str>, Value)],
    liveness_engine: LivenessEngine,
) -> Result<Prepared, PrepareError> {
    let contents = read_module(spec_path)
        .map_err(|e| PrepareError::Io(format!("failed to read {}: {}", spec_path.display(), e)))?;
    let source = Source::new(spec_path.display().to_string(), contents.clone());

    let (mut spec, parse_warnings) = parse_root(&contents).map_err(|err| PrepareError::Parse {
        message: err.message.clone(),
        span: err.span,
    })?;
    let module_parses = crate::modules::SharedModuleParses::begin();
    let (mut warnings, merged) =
        crate::modules::merge_root_declarations(&mut spec, spec_path, parse_warnings);
    merged.map_err(|message| PrepareError::Parse {
        message,
        span: None,
    })?;
    warnings.extend(
        spec.unparsed_extended_definitions()
            .map(|unparsed| Spanned::new(unparsed.to_string(), Span::default())),
    );

    let mut domains = Env::new();
    let mut checker_config = CheckerConfig {
        spec_path: Some(spec_path.to_path_buf()),
        quiet: true,
        liveness_engine,
        ..CheckerConfig::default()
    };

    let auto_cfg = spec_path.with_extension("cfg");
    let cfg_path = match config_path {
        Some(p) => Some(p.to_path_buf()),
        None if auto_cfg.exists() => Some(auto_cfg),
        _ => None,
    };

    if let Some(cfg) = cfg_path {
        let cfg_contents = read_text(&cfg).map_err(|e| {
            PrepareError::Config(format!("failed to read cfg {}: {}", cfg.display(), e))
        })?;
        let cfg_parsed = parse_cfg(&cfg_contents)
            .map_err(|e| PrepareError::Config(format!("cfg parse error: {}", e)))?;
        spec = override_operators(&cfg_parsed, spec, &contents, Some(spec_path), constants)
            .map_err(|e| PrepareError::Config(format!("cfg apply error: {}", e)))?;
        let cfg_warnings = apply_config(
            &cfg_parsed,
            &mut spec,
            &mut domains,
            &mut checker_config,
            constants,
            &[],
            false,
        )
        .map_err(|e| PrepareError::Config(format!("cfg apply error: {}", e)))?;
        warnings.extend(
            cfg_warnings
                .into_iter()
                .map(|w| Spanned::new(w, Span::default())),
        );
    } else {
        spec = override_operators_without_cfg(spec, &contents, Some(spec_path), constants)
            .map_err(PrepareError::Config)?;
    }

    for (name, value) in constants {
        if !is_replaced_set(&spec, name) {
            domains.insert(name.clone(), value.clone());
        }
    }

    if checker_config.check_liveness {
        warnings.extend(
            crate::config::read_module_specifications(&mut spec, &checker_config)
                .into_iter()
                .map(|warning| Spanned::new(warning, Span::default())),
        );
    }
    if let Some(message) = legacy_temporal_warning(&spec, checker_config.check_liveness) {
        warnings.push(Spanned::new(message, Span::default()));
    }
    drop(module_parses);

    Ok(Prepared {
        spec,
        source,
        domains,
        spec_path: spec_path.to_path_buf(),
        checker_config,
        warnings,
    })
}
