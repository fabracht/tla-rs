# TLC conformance

tla-rs is checked against TLC mechanically: every conformance case carries the outcome a
real TLC run produced, and a test fails when tla-rs stops agreeing with it. The gate shows
where the two differ. Whether tla-rs should change is decided by the rule in
"When tla-rs and TLC differ".

## Authority

1. TLC with `-workers 1` gives the recorded result every case is compared with.
2. Where tla-rs differs from TLC on purpose (sound liveness under `SYMMETRY`, running
   without `INIT`/`NEXT` in the cfg), the case stays in the expected failures with that
   reason. It is never deleted to make the count look better.
3. A recorded TLC answer counts only once a local TLC has reproduced it
   (`scripts/conformance-oracle.sh`). Cases it did not reproduce are listed in the
   corpus's `unconfirmed.txt` and are not run.

## When tla-rs and TLC differ

Ask what the expression means before changing tla-rs to match TLC:

1. **TLA+ or SANY's grammar settles it:** follow that. TLC usually does too.
2. **The meaning is clear and TLC reports an error or gives another result:** keep the
   right answer and document the difference.
3. **The expression has no defined meaning** (a function applied outside its domain,
   integers compared with strings): follow TLC's error, because it usually exposes a
   mistake in the spec.
4. **The behaviour comes from how TLC stores, orders or evaluates things:** do not copy it.
   For example, `0..2` and `{0, 1, 2}` are the same set, so tla-rs treats functions over
   them alike even where TLC does not (#659).

A fix that moves tla-rs toward TLC says which of these applies. A difference that is kept
stays in the expected failures with its reason, and is reported separately from the
failures still to fix.

## Disputing TLC

When 2 or 4 above applies, TLC may have a bug worth reporting. Report it only after the
correct behaviour is proven, in this order:

1. **Reproduce it.** Reduce it to a minimal spec and run it on the TLC version of the
   records and on the latest TLC release. Keep the spec, the cfg, the command and both
   outputs.
2. **Prove what is right.** Cite the definition that settles it: *Specifying Systems*, the
   TLA+ grammar or the standard module. Where it can be tested, add a spec that shows the
   contradiction, such as two values TLC finds equal and then treats differently. An
   argument from what tla-rs does is not proof.
3. **Try to refute it.** Someone who did not find it checks the proof against the source.
   Where no test can show what is right, three independent reviewers judge it from the
   spec and the source, without being told the conclusion, and the majority decides.
4. **Search for it** in the tlaplus/tlaplus issues, open and closed. If it is there, link
   that issue instead of writing a new one.
5. **Draft the report** with the spec, both outputs, the definition and the TLC version.
   Agents stop here: the maintainer decides and files it.

If step 1, 2 or 3 fails, it is not a dispute: record it as unproven and do not change
tla-rs because of it. Once proven, link the upstream issue from the entry's reason. For
example, TLC loading a module written inside a comment is tlaplus/tlaplus#1104.

If a leaderboard counts a proven difference against tla-rs, the same evidence goes there
as a dispute, also filed by the maintainer.

## What is compared

| TLC result | Compared |
|---|---|
| exit 0 | pass, and the number of distinct states |
| exit 10 | assumption violation |
| exit 11 | deadlock |
| exit 12 or 13 | property violation (invariant, action, initial-state or temporal) |
| any other exit | error (the class of the error is not compared) |

Not compared yet: the name of the violated property, the search depth and the length of
the counterexample.

## Corpora

| Corpus | Where | Cases | Source |
|---|---|---|---|
| `tlx` | `tests/conformance/tlx` | 429 run, 15 unconfirmed | the `tests/specs` suite of tlaplus-x/tlx at commit `722968e` (MIT, `tests/conformance/tlx/LICENSE`), with its TLC 2026.10.02 outputs |

The liveness corpus (`tests/liveness_corpus`, `tests/liveness_oracle.rs`) follows the same
rules with its own manifest.

A case is `specs/<id>.tla` with `specs/<id>.cfg` and the TLC record `specs/tlc/<id>.out`.
A `specs/<id>.flags` file holds TLC flags; only `-deadlock` is supported, and a case with
any other flag is not run.

## The gate

`cargo test --test conformance` runs the built `tla` binary on every case, four at a time,
each stopped at 60 s or 1 GiB of memory. `expected_failures.json` lists every case that
differs from TLC, with what tla-rs reports (`observed`), its cause group (`group`) and the
message (`reason`). The gate fails when:

- a case outside the list differs from TLC: a regression;
- a listed case now agrees with TLC: remove its entry in the same change;
- a listed case differs in a new way: the change moved it, so update the entry or fix it.

An entry may carry `"flaky": true` only when its outcome depends on timing or on the
memory cap (a case stopped at the cap on one machine can fail on its own on another).
`TLA_CONFORMANCE_REPORT=<file>` writes every case's expected and observed outcome and its
run time.

## Working a failure

1. Work a root cause, not a single case and not a whole `group`: a group is a symptom
   sorted by error message and can hold several unrelated causes ("state count differs"
   holds at least four).
2. Open or find the issue for the root cause, list the case ids in it, and put its number
   in the `issue` field of those entries.
3. Fix it. The fix removes the entries of the cases that now agree, and adds a regression
   test of its own under `test_cases/`.
4. A case that falls under 2 or 4 of "When tla-rs and TLC differ" is not fixed toward TLC:
   record the evidence in the entry's reason.

## Documented differences

Cases in the group "depends on TLC's value order" pass in TLC only because the spec
asserts which element `CHOOSE` picks. TLC orders strings and model values by when it
first created them (cfg, then module tokens, then run-time strings in evaluation order);
tla-rs orders them by value. TLA+ allows either pick, and reproducing TLC's order would
tie tla-rs to TLC's evaluation order. They stay listed and are not raid work.

The same order decides `CMP81Fold`'s state space: each checker folds a record's fields in
its own order, so an action guarded by such a fold is enabled in tla-rs and not in TLC,
and tla-rs finds 26 times as many distinct states before the violation. It agrees with
TLC, but its debug build takes about 20 s locally and passes the 60 s cap on some CI runs,
which run four cases at once, so its entry is `flaky` (#623).

The case in the group "TLC computes TLCExt!Trace wrong in a CONSTRAINT" passes in TLC
because, in a `CONSTRAINT`, TLC 2026.10 gives `Trace` a path of two or three states past
the second step (TLC also leaves states out in the invariants of a state outside the
`CONSTRAINT`). tla-rs gives the whole path from an initial state.

Cases in the group "runs without INIT or NEXT in the cfg" are errors in TLC because the
cfg names no initial predicate or next-state relation; tla-rs takes the definitions named
`Init` and `Next`. That is a tla-rs feature and stays.

## Adding a corpus

1. Put the specs, cfgs and TLC outputs under `tests/conformance/<name>/specs`, with the
   source's license.
2. Run `scripts/conformance-oracle.sh <name>` with a local TLC; move what it does not
   reproduce to `unconfirmed.txt`.
3. Run the gate with `TLA_CONFORMANCE_REPORT` and write `expected_failures.json` from it.
4. Add a `#[test]` for the corpus in `tests/conformance.rs` and a row to the table above.

Candidates, in order: the FuzzTLA stock preset, tlaplus/Examples, TLC's own regression
suite.
