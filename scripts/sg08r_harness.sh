#!/usr/bin/env bash
# SG-08R harness primitives, sourced by scripts/sg08r_verify.sh and exercised directly by
# scripts/sg08r_lock_controls.sh (which never runs Lean).
#
# Guarantees added in SG-08R (SG08R_CONTRACT §2):
#   * one project-level advisory lock (flock) shared by ALL run tags, held for the whole run;
#     a second verification of this project refuses to start and names the holder;
#   * the run directory is created atomically (`mkdir`, never `mkdir -p`), so two wrappers can
#     never write into the same directory;
#   * every step has a unique name, an exclusively created log file, a recorded argv, run id,
#     wrapper PID, step PID, real exit code and start/end times, and exactly one row in
#     EXIT_CODES.txt (written by the wrapper only).
#
# Env overrides exist only for the non-Lean controls: SG08R_LOCK_FILE, SG08R_LOG_ROOT.

SG08R_LOCK_FILE="${SG08R_LOCK_FILE:-.lake/sg08r_verify.lock}"
SG08R_LOG_ROOT="${SG08R_LOG_ROOT:-logs}"

# sg_lock_acquire <tag>: exclusive project lock; sets SG08R_RUN_ID. Returns 3 when held.
sg_lock_acquire() {
  local tag="$1" dir
  dir="$(dirname "$SG08R_LOCK_FILE")"
  [ -d "$dir" ] || mkdir -p "$dir" || { echo "SG08R: cannot create $dir" >&2; return 3; }
  exec 9>>"$SG08R_LOCK_FILE" || { echo "SG08R: cannot open lock file $SG08R_LOCK_FILE" >&2; return 3; }
  if ! flock -n 9; then
    echo "SG08R: project verification lock $SG08R_LOCK_FILE is held by:" >&2
    sed -n 1,8p "$SG08R_LOCK_FILE" >&2 2>/dev/null || true
    echo "SG08R: refusing to start a second concurrent verification of this project." >&2
    return 3
  fi
  SG08R_RUN_ID="$(date -u +%Y%m%dT%H%M%SZ)-$(printf '%06d' $$)-${tag}"
  export SG08R_RUN_ID
  printf 'holder_pid=%s\nholder_run_id=%s\nholder_tag=%s\nacquired=%s\n' \
    "$$" "$SG08R_RUN_ID" "$tag" "$(date -Is)" > "$SG08R_LOCK_FILE"
  return 0
}

# sg_run_dir <tag>: atomic exclusive creation of the run directory; echoes its path. Returns 4 if
# the directory already exists (no reuse, no `mkdir -p` race).
sg_run_dir() {
  local d="$SG08R_LOG_ROOT/$1"
  if ! mkdir "$d" 2>/dev/null; then
    echo "SG08R: run directory $d already exists (refusing to reuse or merge)" >&2
    return 4
  fi
  printf '%s' "$d"
}

declare -A SG08R_STEP_SEEN=()
SG08R_STEP_ORD=0

# sg_note <text>: annotations never enter EXIT_CODES.txt (only command rows do).
sg_note() { printf '%s\n' "$1" >> "$L/ANNOTATIONS.txt"; }

# sg_step <name> <expected-exit> <cmd...>
sg_step() {
  local name="$1" expected="$2"; shift 2
  local log="$L/$name.log" start end pid rc verdict
  SG08R_STEP_ORD=$((SG08R_STEP_ORD + 1))
  if [ -n "${SG08R_STEP_SEEN[$name]:-}" ]; then
    echo "SG08R: duplicate step name '$name' in one run" >&2; FAIL=1; return 2
  fi
  SG08R_STEP_SEEN[$name]=1
  start="$(date -Is)"
  if ! ( set -o noclobber; : > "$log" ) 2>/dev/null; then
    echo "SG08R: log $log already exists (refusing to overwrite)" >&2; FAIL=1; return 2
  fi
  { printf '$ '; printf '%q ' "$@"; echo; echo "# started $start"; } >> "$log"
  "$@" >> "$log" 2>&1 &
  pid=$!
  wait "$pid"; rc=$?
  end="$(date -Is)"
  printf '# exit=%s expected=%s finished %s\n' "$rc" "$expected" "$end" >> "$log"
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$SG08R_STEP_ORD" "$name" "$(printf '%q ' "$@")" \
    "$SG08R_RUN_ID" "$$" "$pid" "$rc" "$start -> $end" >> "$L/STEP_MANIFEST.tsv"
  verdict=OK
  if [ "$rc" != "$expected" ]; then verdict=UNEXPECTED; FAIL=1; fi
  if [ "$expected" = 0 ] && grep -q -E '(^|: )error' "$log"; then verdict="$verdict+ERROR_IN_LOG"; FAIL=1; fi
  printf '%s exit=%s expected=%s %s\n' "$name" "$rc" "$expected" "$verdict" >> "$L/EXIT_CODES.txt"
}
