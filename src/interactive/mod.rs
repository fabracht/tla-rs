mod input;
mod present;
mod render;
mod repl;
mod serialize;
mod state;

pub use present::run_presentation;

use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use crossterm::{
    event::{DisableMouseCapture, EnableMouseCapture},
    execute,
    terminal::{EnterAlternateScreen, LeaveAlternateScreen, disable_raw_mode, enable_raw_mode},
};
use ratatui::{Terminal, backend::CrosstermBackend};

use crate::ast::{Env, Spec, TransitionWithGuards};
use crate::checker;
use crate::diagnostic::Diagnostic;
use crate::eval::{init_states, make_primed_names, next_states, next_states_with_guards};

use self::input::{AppContext, run_app, run_replay_app};
use self::serialize::json_to_state;
use self::state::ExplorerState;

pub fn run_interactive(
    spec: &Spec,
    domains: &Env,
    checks_deadlock: bool,
    spec_path: &str,
) -> io::Result<()> {
    let spec_path_buf = PathBuf::from(spec_path);
    let (mut env, defs) =
        checker::prepare_spec(spec, domains, checks_deadlock, Some(&spec_path_buf), false)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidInput, e.describe(spec)))?;

    let init_expr = spec.init.as_ref().ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "interactive mode requires Init definition",
        )
    })?;
    let next_expr = spec.next.as_ref().ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "interactive mode requires Next definition",
        )
    })?;

    let initial_states = match init_states(init_expr, &spec.vars, &env, &defs) {
        Ok(states) => states,
        Err(e) => {
            let diag = crate::checker::eval_error_to_diagnostic(&e)
                .with_note("error occurred while evaluating Init");
            eprintln!("{}", diag.render_simple());
            return Ok(());
        }
    };

    let Some(initial) = initial_states.into_iter().next() else {
        let mut diag = Diagnostic::error("no initial states found");
        let missing: Vec<&str> = spec
            .unassigned_constants(domains)
            .into_iter()
            .map(|c| c.as_ref())
            .collect();
        if !missing.is_empty() {
            diag = diag
                .with_note(format!("missing constants: {}", missing.join(", ")))
                .with_help("provide values with --constant NAME=VALUE");
        } else {
            diag = diag.with_help("verify Init predicate can be satisfied");
        }
        eprintln!("{}", diag.render_simple());
        return Ok(());
    };

    let primed_vars = make_primed_names(&spec.vars);
    let initial_actions = match next_states(
        next_expr,
        &initial,
        &spec.vars,
        &primed_vars,
        &mut env,
        &defs,
    ) {
        Ok(actions) => actions,
        Err(e) => {
            let diag = crate::checker::eval_error_to_diagnostic(&e)
                .with_note("error occurred while evaluating Next");
            eprintln!("{}", diag.render_simple());
            return Ok(());
        }
    };

    let initial_actions_with_guards = match next_states_with_guards(
        next_expr,
        &initial,
        &spec.vars,
        &primed_vars,
        &mut env,
        &defs,
    ) {
        Ok(guards) => guards,
        Err(_) => initial_actions
            .iter()
            .map(|t| TransitionWithGuards {
                transition: t.clone(),
                guards: Vec::new(),
                parameter_bindings: Vec::new(),
            })
            .collect(),
    };

    let mut explorer = ExplorerState::new(
        initial.clone(),
        initial_actions.clone(),
        initial_actions_with_guards.clone(),
    );

    enable_raw_mode()?;
    let mut stdout = io::stdout();
    execute!(stdout, EnterAlternateScreen, EnableMouseCapture)?;
    let backend = CrosstermBackend::new(stdout);
    let mut terminal = Terminal::new(backend)?;

    let mut app_ctx = AppContext {
        spec,
        env: &mut env,
        defs: &defs,
        initial: &initial,
        initial_actions: &initial_actions,
        initial_actions_with_guards: &initial_actions_with_guards,
    };
    let result = run_app(&mut terminal, &mut explorer, &mut app_ctx);

    disable_raw_mode()?;
    execute!(
        terminal.backend_mut(),
        LeaveAlternateScreen,
        DisableMouseCapture
    )?;
    terminal.show_cursor()?;

    result
}

pub fn run_interactive_replay(
    spec: &Spec,
    domains: &Env,
    checks_deadlock: bool,
    spec_path: &str,
    replay_file: &Path,
) -> io::Result<()> {
    let content = fs::read_to_string(replay_file)?;
    let json: serde_json::Value = serde_json::from_str(&content)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("invalid JSON: {}", e)))?;

    let vars = &spec.vars;
    let trace_arr = json
        .get("trace")
        .and_then(|t| t.as_array())
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "missing trace array"))?;

    if trace_arr.is_empty() {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "empty trace"));
    }

    let violated = json.get("invariant").and_then(|name| name.as_str());
    let violated = violated.or_else(|| json.get("property")?.as_str());

    let mut replay_trace: Vec<(crate::ast::State, Option<Arc<str>>)> = Vec::new();
    for (step, entry) in trace_arr.iter().enumerate() {
        let action = entry.get("action").and_then(|a| a.as_str());
        let action = action.or((step > 0).then_some("step")).map(Arc::from);
        let state = entry
            .get("state")
            .and_then(|s| json_to_state(s, vars))
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "invalid state in trace"))?;
        replay_trace.push((state, action));
    }

    if replay_trace.is_empty() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "no states in trace",
        ));
    }

    let spec_path_buf = PathBuf::from(spec_path);
    let (mut env, defs) =
        checker::prepare_spec(spec, domains, checks_deadlock, Some(&spec_path_buf), false)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidInput, e.describe(spec)))?;

    let next_expr = spec.next.as_ref().ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "replay mode requires Next definition",
        )
    })?;

    let Some(first) = replay_trace.first() else {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "empty replay trace",
        ));
    };
    let (initial, _) = first.clone();
    let primed_vars = make_primed_names(&spec.vars);
    let initial_actions = match next_states(
        next_expr,
        &initial,
        &spec.vars,
        &primed_vars,
        &mut env,
        &defs,
    ) {
        Ok(actions) => actions,
        Err(e) => {
            let diag = crate::checker::eval_error_to_diagnostic(&e)
                .with_note("error occurred while evaluating Next during replay");
            eprintln!("{}", diag.render_simple());
            return Ok(());
        }
    };

    let initial_actions_with_guards = match next_states_with_guards(
        next_expr,
        &initial,
        &spec.vars,
        &primed_vars,
        &mut env,
        &defs,
    ) {
        Ok(guards) => guards,
        Err(_) => initial_actions
            .iter()
            .map(|t| TransitionWithGuards {
                transition: t.clone(),
                guards: Vec::new(),
                parameter_bindings: Vec::new(),
            })
            .collect(),
    };

    let mut explorer = ExplorerState::new(
        initial.clone(),
        initial_actions.clone(),
        initial_actions_with_guards.clone(),
    );
    explorer.replay_mode = true;
    let last_step = replay_trace.len() - 1;
    explorer.replay_trace = replay_trace;
    explorer.replay_position = 0;
    explorer.status_message = Some((
        match violated {
            Some(name) => {
                format!("Replay mode: {name} violation at step {last_step} | [n]ext [p]rev [q]uit")
            }
            None => format!("Replay mode: trace of {last_step} steps | [n]ext [p]rev [q]uit"),
        },
        false,
    ));

    enable_raw_mode()?;
    let mut stdout = io::stdout();
    execute!(stdout, EnterAlternateScreen, EnableMouseCapture)?;
    let backend = CrosstermBackend::new(stdout);
    let mut terminal = Terminal::new(backend)?;

    let result = run_replay_app(&mut terminal, &mut explorer, spec, &mut env, &defs);

    disable_raw_mode()?;
    execute!(
        terminal.backend_mut(),
        LeaveAlternateScreen,
        DisableMouseCapture
    )?;
    terminal.show_cursor()?;

    result
}
