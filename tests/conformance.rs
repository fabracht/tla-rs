//! TLC conformance gate.
//!
//! Every case under `tests/conformance/<corpus>/specs` has a TLC run recorded in
//! `tests/conformance/<corpus>/specs/tlc/<id>.out` (`scripts/conformance-oracle.sh`
//! re-derives them with a local TLC). This test needs no Java: it runs the built `tla`
//! binary on each case and compares the outcome with the recorded one.
//!
//! `unconfirmed.txt` lists the cases whose record a local TLC did not reproduce: they are
//! not run. `expected_failures.json` lists every case that is known to differ, with what tla-rs
//! reports today and why. The gate fails when a case outside the list differs
//! (a regression), when a listed case now agrees (remove its entry in the same change)
//! and when a listed case differs in a new way (update the entry, and its reason).
//! An entry marked `flaky` may agree or differ: it is for cases whose outcome depends on
//! timing or on the memory cap.
//! At most four cases run at once, and a case is stopped at 60 s or 1 GiB of memory.
//!
//! `TLA_CONFORMANCE_REPORT=<file>` writes every case's expected and observed outcome.

use std::collections::BTreeMap;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use serde_json::{Value as Json, json};

const CASE_TIMEOUT: Duration = Duration::from_secs(60);
const POLL_INTERVAL: Duration = Duration::from_millis(5);
const MEMORY_POLL_INTERVAL: Duration = Duration::from_millis(250);
const MEMORY_LIMIT_KIB: u64 = 1024 * 1024;
const MAX_WORKERS: usize = 4;
const DETAIL_LIMIT: usize = 200;

struct Case {
    id: String,
    spec_dir: PathBuf,
    allow_deadlock: bool,
    expected: String,
}

struct KnownFailure {
    observed: String,
    flaky: bool,
}

struct Observation {
    outcome: String,
    detail: String,
    seconds: f64,
}

fn corpus_dir(corpus: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/conformance")
        .join(corpus)
}

fn tlc_outcome(recorded: &str) -> Option<String> {
    let exit: i64 = recorded
        .lines()
        .next()?
        .strip_prefix("# exit ")?
        .split_whitespace()
        .next()?
        .parse()
        .ok()?;
    Some(match exit {
        0 => {
            let distinct = recorded
                .lines()
                .filter_map(|line| line.split_once(" distinct states found"))
                .filter_map(|(before, _)| before.rsplit(' ').next()?.parse::<u64>().ok())
                .next_back()?;
            format!("pass {distinct}")
        }
        10 => "violation assumption".to_string(),
        11 => "violation deadlock".to_string(),
        12 | 13 => "violation property".to_string(),
        _ => "error".to_string(),
    })
}

fn checker_flags(flags_file: &Path) -> Option<Vec<String>> {
    let Ok(text) = fs::read_to_string(flags_file) else {
        return Some(Vec::new());
    };
    let flags: Vec<String> = text
        .lines()
        .filter(|line| !line.trim_start().starts_with('#'))
        .flat_map(str::split_whitespace)
        .map(str::to_string)
        .collect();
    flags
        .iter()
        .all(|flag| flag == "-deadlock")
        .then_some(flags)
}

fn load_cases(corpus: &str) -> Vec<Case> {
    let spec_dir = corpus_dir(corpus).join("specs");
    let mut ids: Vec<String> = fs::read_dir(&spec_dir)
        .expect("corpus specs readable")
        .filter_map(|entry| {
            let path = entry.ok()?.path();
            (path.extension()? == "cfg").then(|| path.file_stem()?.to_str().map(str::to_string))?
        })
        .collect();
    ids.sort();
    let unconfirmed =
        fs::read_to_string(corpus_dir(corpus).join("unconfirmed.txt")).unwrap_or_default();
    ids.retain(|id| {
        unconfirmed
            .lines()
            .all(|line| line.split_whitespace().next() != Some(id.as_str()))
    });
    ids.into_iter()
        .filter_map(|id| {
            let recorded =
                fs::read_to_string(spec_dir.join("tlc").join(format!("{id}.out"))).ok()?;
            let flags = checker_flags(&spec_dir.join(format!("{id}.flags")))?;
            spec_dir.join(format!("{id}.tla")).is_file().then_some(())?;
            Some(Case {
                expected: tlc_outcome(&recorded)
                    .unwrap_or_else(|| panic!("{id}: TLC output has no outcome")),
                allow_deadlock: !flags.is_empty(),
                spec_dir: spec_dir.clone(),
                id,
            })
        })
        .collect()
}

fn load_known_failures(corpus: &str) -> BTreeMap<String, KnownFailure> {
    let path = corpus_dir(corpus).join("expected_failures.json");
    let text = fs::read_to_string(&path).expect("expected_failures.json readable");
    let entries: Vec<Json> = serde_json::from_str(&text).expect("expected failures are an array");
    entries
        .iter()
        .map(|entry| {
            let field = |name: &str| {
                entry
                    .get(name)
                    .and_then(Json::as_str)
                    .filter(|value| !value.trim().is_empty())
                    .unwrap_or_else(|| panic!("expected failure without `{name}`: {entry}"))
                    .to_string()
            };
            field("reason");
            (
                field("id"),
                KnownFailure {
                    observed: field("observed"),
                    flaky: entry.get("flaky").and_then(Json::as_bool).unwrap_or(false),
                },
            )
        })
        .collect()
}

fn shorten(text: &str) -> String {
    text.split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .chars()
        .take(DETAIL_LIMIT)
        .collect()
}

fn classify(stdout: &str, stderr: &str, seconds: f64) -> Observation {
    let Ok(report) = serde_json::from_str::<Json>(stdout) else {
        return Observation {
            outcome: "error".to_string(),
            detail: shorten(if stdout.trim().is_empty() {
                stderr
            } else {
                stdout
            }),
            seconds,
        };
    };
    let status = report["status"].as_str().unwrap_or("no status");
    let outcome = match status {
        "ok" => match report["stats"]["states_explored"].as_u64() {
            Some(states) => format!("pass {states}"),
            None => "pass".to_string(),
        },
        "assume_violation" | "postcondition_violation" => "violation assumption".to_string(),
        "deadlock" => "violation deadlock".to_string(),
        "invariant_violation"
        | "property_violation"
        | "liveness_violation"
        | "refinement_violation" => "violation property".to_string(),
        "max_states_exceeded" | "max_depth_exceeded" | "max_time_exceeded" => "limit".to_string(),
        _ => "error".to_string(),
    };
    let message = ["error", "property", "invariant_name"]
        .iter()
        .find_map(|field| report[*field].as_str())
        .unwrap_or_default();
    Observation {
        outcome,
        detail: shorten(&format!("{status}: {message}")),
        seconds,
    }
}

fn observe(case: &Case) -> Observation {
    let mut command = Command::new(env!("CARGO_BIN_EXE_tla"));
    command
        .current_dir(&case.spec_dir)
        .arg(format!("{}.tla", case.id))
        .arg("--config")
        .arg(format!("{}.cfg", case.id))
        .arg("--json")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if case.allow_deadlock {
        command.arg("--allow-deadlock");
    }
    let mut child = command
        .spawn()
        .unwrap_or_else(|e| panic!("{}: failed to start tla: {e}", case.id));
    let stdout_reader = read_in_background(child.stdout.take().expect("stdout is piped"));
    let stderr_reader = read_in_background(child.stderr.take().expect("stderr is piped"));
    let started = Instant::now();
    let deadline = started + CASE_TIMEOUT;
    let mut next_memory_poll = started + MEMORY_POLL_INTERVAL;
    let stopped = loop {
        match child.try_wait() {
            Ok(Some(_)) => break None,
            Ok(None) => {}
            Err(_) => break Some("timeout"),
        }
        let now = Instant::now();
        if now >= deadline {
            break Some("timeout");
        }
        if now >= next_memory_poll {
            next_memory_poll = now + MEMORY_POLL_INTERVAL;
            if resident_kib(child.id()).is_some_and(|kib| kib > MEMORY_LIMIT_KIB) {
                break Some("memory");
            }
        }
        std::thread::sleep(POLL_INTERVAL);
    };
    if stopped.is_some() {
        child.kill().ok();
        child.wait().ok();
    }
    let stdout = stdout_reader.join().unwrap_or_default();
    let stderr = stderr_reader.join().unwrap_or_default();
    let seconds = started.elapsed().as_secs_f64();
    match stopped {
        None => classify(&stdout, &stderr, seconds),
        Some(outcome) => Observation {
            outcome: outcome.to_string(),
            detail: format!(
                "stopped at {} s or {} MiB",
                CASE_TIMEOUT.as_secs(),
                MEMORY_LIMIT_KIB / 1024
            ),
            seconds,
        },
    }
}

fn read_in_background(mut pipe: impl Read + Send + 'static) -> std::thread::JoinHandle<String> {
    std::thread::spawn(move || {
        let mut text = String::new();
        pipe.read_to_string(&mut text).ok();
        text
    })
}

fn resident_kib(pid: u32) -> Option<u64> {
    let output = Command::new("ps")
        .args(["-o", "rss=", "-p", &pid.to_string()])
        .output()
        .ok()?;
    String::from_utf8_lossy(&output.stdout).trim().parse().ok()
}

fn observe_all(cases: &[Case]) -> Vec<Observation> {
    let next = AtomicUsize::new(0);
    let observations: Mutex<Vec<Option<Observation>>> =
        Mutex::new(cases.iter().map(|_| None).collect());
    let workers = std::thread::available_parallelism()
        .map_or(1, usize::from)
        .min(MAX_WORKERS);
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some(case) = cases.get(index) else { break };
                    let observation = observe(case);
                    observations.lock().expect("no worker panicked")[index] = Some(observation);
                }
            });
        }
    });
    observations
        .into_inner()
        .expect("no worker panicked")
        .into_iter()
        .map(|observation| observation.expect("every case was observed"))
        .collect()
}

fn check_corpus(corpus: &str) {
    let cases = load_cases(corpus);
    let known = load_known_failures(corpus);
    let observations = observe_all(&cases);

    if let Ok(report_path) = std::env::var("TLA_CONFORMANCE_REPORT") {
        let report: Vec<Json> = cases
            .iter()
            .zip(&observations)
            .map(|(case, observation)| {
                json!({
                    "id": case.id,
                    "tlc": case.expected,
                    "observed": observation.outcome,
                    "detail": observation.detail,
                    "seconds": observation.seconds,
                })
            })
            .collect();
        let text = serde_json::to_string_pretty(&report).expect("report serializes");
        fs::write(&report_path, text).expect("report writable");
    }

    let mut problems: Vec<String> = cases
        .iter()
        .zip(&observations)
        .filter_map(|(case, observation)| {
            let agrees = observation.outcome == case.expected;
            match (known.get(&case.id), agrees) {
                (None, true) => None,
                (None, false) => Some(format!(
                    "{}: REGRESSION: TLC `{}`, tla-rs `{}` ({})",
                    case.id, case.expected, observation.outcome, observation.detail
                )),
                (Some(failure), _) if failure.flaky => None,
                (Some(_), true) => Some(format!(
                    "{}: now agrees with TLC (`{}`): remove its entry from expected_failures.json",
                    case.id, case.expected
                )),
                (Some(failure), false) if failure.observed != observation.outcome => Some(format!(
                    "{}: differs in a new way: TLC `{}`, recorded `{}`, now `{}` ({})",
                    case.id,
                    case.expected,
                    failure.observed,
                    observation.outcome,
                    observation.detail
                )),
                (Some(_), false) => None,
            }
        })
        .collect();
    problems.extend(
        known
            .keys()
            .filter(|id| cases.iter().all(|case| &case.id != *id))
            .map(|id| format!("{id}: listed in expected_failures.json but not a case")),
    );

    let agreeing = cases
        .iter()
        .zip(&observations)
        .filter(|(case, observation)| observation.outcome == case.expected)
        .count();
    assert!(
        problems.is_empty(),
        "{corpus}: {} of {} cases agree with TLC; {} problems:\n{}",
        agreeing,
        cases.len(),
        problems.len(),
        problems.join("\n")
    );
}

#[test]
fn tlx_suite_agrees_with_tlc_outside_the_expected_failures() {
    check_corpus("tlx");
}
