#!/usr/bin/env bash
# SG-08R non-Lean controls for the mutex / run-directory / step-log harness.
# Runs entirely in a throw-away temp tree (SG08R_LOCK_FILE / SG08R_LOG_ROOT overrides); it never
# touches the project lock, never runs Lean, and uses a fifo for deterministic hand-over (no
# long sleeps).  Expected failures are checked explicitly and are NOT verification results.
# Usage: scripts/sg08r_lock_controls.sh <output-file>
set -u
cd "$(dirname "$0")/.."
OUT="${1:?output file}"
T="$(mktemp -d)"
FAIL=0
res() { local name="$1" want="$2" got="$3"
  if [ "$want" = "$got" ]; then printf '%-34s expected=%-2s got=%-2s OK\n' "$name" "$want" "$got" >> "$OUT"; else
    printf '%-34s expected=%-2s got=%-2s FAILED\n' "$name" "$want" "$got" >> "$OUT"; FAIL=1; fi }
export SG08R_LOCK_FILE="$T/lock" SG08R_LOG_ROOT="$T/runs"
mkdir -p "$T/runs"
# 1. atomic run directory: second creation of the same tag is refused (rc 4)
bash -c '. scripts/sg08r_harness.sh; sg_run_dir tagA >/dev/null || exit $?; sg_run_dir tagA >/dev/null' ; res "reuse_same_run_dir" 4 $?
# 2. project lock held: a different tag is still refused (rc 3), and the holder is named
mkfifo "$T/fifo"
( . scripts/sg08r_harness.sh; sg_lock_acquire tagHolder >/dev/null 2>&1; echo ready > "$T/fifo"; read -r _ < "$T/fifo" ) &
HOLDER=$!
read -r _ < "$T/fifo"
bash -c '. scripts/sg08r_harness.sh; sg_lock_acquire otherTag' > "$T/held.txt" 2>&1; res "other_tag_while_locked" 3 $?
grep -q 'holder_pid=' "$T/held.txt" && res "lock_refusal_names_holder" yes yes || res "lock_refusal_names_holder" yes no
echo go > "$T/fifo"; wait "$HOLDER"
# 3. after the holder exits the lock is free again
bash -c '. scripts/sg08r_harness.sh; sg_lock_acquire tagAfter' >/dev/null 2>&1; res "lock_released_after_holder" 0 $?
# 4. duplicate step name inside one run is refused (return 2) and sets FAIL
cat > "$T/dup.sh" <<'INNER'
. scripts/sg08r_harness.sh
FAIL=0
L="$(sg_run_dir dupRun)" || exit 4
: > "$L/EXIT_CODES.txt"
sg_step s1 0 true
sg_step s1 0 true; echo "rc_duplicate=$?"
echo "rows=$(grep -c "" "$L/EXIT_CODES.txt")"
INNER
bash "$T/dup.sh" > "$T/dup.txt" 2>&1; grep -q 'rc_duplicate=2' "$T/dup.txt" && res "duplicate_step_name" yes yes || res "duplicate_step_name" yes no
grep -q '^rows=1$' "$T/dup.txt" && res "duplicate_step_no_extra_row" yes yes || res "duplicate_step_no_extra_row" yes no
# 5. a pre-existing step log is never overwritten
cat > "$T/pre.sh" <<'INNER'
. scripts/sg08r_harness.sh
FAIL=0
L="$(sg_run_dir preRun)" || exit 4
: > "$L/EXIT_CODES.txt"
echo '# pre-existing' > "$L/s.log"
sg_step s 0 true; echo "rc_preexisting=$?"
INNER
bash "$T/pre.sh" > "$T/pre.txt" 2>&1; grep -q 'rc_preexisting=2' "$T/pre.txt" && res "preexisting_log_refused" yes yes || res "preexisting_log_refused" yes no
[ "$(grep -c "" "$T/runs/preRun/s.log")" = 1 ] && grep -q '^# pre-existing$' "$T/runs/preRun/s.log" && res "preexisting_log_intact" yes yes || res "preexisting_log_intact" yes no
# 6. step manifest and exit table are written exactly once per step, with PIDs and run id
cat > "$T/ok.sh" <<'INNER'
. scripts/sg08r_harness.sh
FAIL=0
L="$(sg_run_dir okRun)" || exit 4
: > "$L/EXIT_CODES.txt"
sg_lock_acquire okTag >/dev/null 2>&1
sg_step a 0 true
sg_step b 1 false
INNER
bash "$T/ok.sh" > "$T/ok.txt" 2>&1
[ "$(grep -c "" "$T/runs/okRun/EXIT_CODES.txt")" = 2 ] && res "one_exit_row_per_step" yes yes || res "one_exit_row_per_step" yes no
[ "$(grep -c "" "$T/runs/okRun/STEP_MANIFEST.tsv")" = 2 ] && res "one_manifest_row_per_step" yes yes || res "one_manifest_row_per_step" yes no
awk -F'\t' 'NF!=8{bad=1} END{exit bad}' "$T/runs/okRun/STEP_MANIFEST.tsv" && res "manifest_8_fields" yes yes || res "manifest_8_fields" yes no
awk -F'\t' '$1==1 && $6 ~ /^[0-9]+$/ && $4 != "" {ok=1} END{exit !ok}' "$T/runs/okRun/STEP_MANIFEST.tsv" && res "manifest_pids_and_run_id" yes yes || res "manifest_pids_and_run_id" yes no
grep -q '^b exit=1 expected=1 OK$' "$T/runs/okRun/EXIT_CODES.txt" && res "expected_failure_recorded_ok" yes yes || res "expected_failure_recorded_ok" yes no
rm -rf "$T"
printf 'SG08R-LOCK-CONTROLS VERDICT: %s\n' "$([ "$FAIL" = 0 ] && echo PASS || echo FAIL)" >> "$OUT"
[ "$FAIL" = 0 ]
