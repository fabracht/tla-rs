#!/usr/bin/env bash
set -uo pipefail

# Re-derives the recorded TLC outcome of every case of a conformance corpus
# (tests/conformance/<corpus>/specs, recorded in specs/tlc/<id>.out) by running a local
# TLC, and fails if TLC's exit code or distinct state count differs from the record.
# Cases run on a temporary copy of the corpus, four at a time, each with a 1 GiB heap
# and a 120 s limit. Local-only: CI runs tests/conformance.rs against the records.
#
# Usage:
#   TLA2TOOLS=/path/to/tla2tools.jar [COMMUNITY_MODULES=/path/to/CommunityModules-deps.jar] \
#     scripts/conformance-oracle.sh [CORPUS] [CASE_ID...]

run_case() {
  local id="$1" work="$2" classpath="$3"
  local recorded="$work/specs/tlc/$id.out" flags="" recorded_exit recorded_states exit_code states
  local -a flag_args=()
  [ -f "$recorded" ] || return 0
  if grep -q "^$id " "$work/specs/../unconfirmed.txt" 2>/dev/null; then
    return 0
  fi
  if [ -f "$work/specs/$id.flags" ]; then
    flags="$(grep -v '^[[:space:]]*#' "$work/specs/$id.flags" | tr '\n' ' ')"
  fi
  case "$(echo "$flags" | tr -d ' ')" in
    "" | "-deadlock") ;;
    *) return 0 ;;
  esac
  recorded_exit="$(head -1 "$recorded" | sed -n 's/^# exit \([0-9]*\).*/\1/p')"
  recorded_states="$(grep -o '[0-9]* distinct states found' "$recorded" | tail -1 | cut -d' ' -f1)"
  read -r -a flag_args <<<"$flags"
  (cd "$work/specs" && perl -e 'alarm shift; exec @ARGV' 120 \
    java -Xmx1g -XX:+UseParallelGC -cp "$classpath" tlc2.TLC -workers 1 \
    -metadir "$work/meta/$id" -config "$id.cfg" ${flag_args[@]+"${flag_args[@]}"} "$id.tla" >"$work/results/$id.out" 2>&1)
  exit_code=$?
  states="$(grep -o '[0-9]* distinct states found' "$work/results/$id.out" | tail -1 | cut -d' ' -f1)"
  if [ "$exit_code" != "$recorded_exit" ]; then
    echo "DIFF $id: exit $exit_code, recorded $recorded_exit" >"$work/results/$id.verdict"
  elif [ "$exit_code" = 0 ] && [ "$states" != "$recorded_states" ]; then
    echo "DIFF $id: $states distinct states, recorded $recorded_states" >"$work/results/$id.verdict"
  else
    echo "SAME $id" >"$work/results/$id.verdict"
  fi
}

if [ "${1:-}" = "--case" ]; then
  run_case "$2" "$3" "$4"
  exit 0
fi

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CORPUS="${1:-tlx}"
[ "$#" -gt 0 ] && shift
SPECS="$REPO_ROOT/tests/conformance/$CORPUS/specs"

if [ -z "${TLA2TOOLS:-}" ] || [ ! -f "${TLA2TOOLS}" ]; then
  echo "TLA2TOOLS must point to tla2tools.jar."
  exit 2
fi
command -v java >/dev/null 2>&1 || { echo "java not found on PATH"; exit 2; }
[ -d "$SPECS" ] || { echo "no corpus at $SPECS"; exit 2; }

WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
cp -R "$SPECS" "$WORK/specs"
cp "$SPECS/../unconfirmed.txt" "$WORK/unconfirmed.txt" 2>/dev/null
mkdir -p "$WORK/results"

CLASSPATH="$TLA2TOOLS${COMMUNITY_MODULES:+:$COMMUNITY_MODULES}"
if [ "$#" -gt 0 ]; then
  printf '%s\n' "$@"
else
  find "$SPECS" -maxdepth 1 -name '*.cfg' -exec basename {} .cfg \; | sort
fi | xargs -P 4 -I {} "${BASH_SOURCE[0]}" --case {} "$WORK" "$CLASSPATH"

same="$(cat "$WORK"/results/*.verdict 2>/dev/null | grep -c '^SAME')"
cat "$WORK"/results/*.verdict 2>/dev/null | grep '^DIFF'
differing="$(cat "$WORK"/results/*.verdict 2>/dev/null | grep -c '^DIFF')"
echo "TLC agrees with the record on $same cases, differs on $differing"
[ "$differing" = 0 ]
