#!/usr/bin/env bash
# One incremental verification, with the SG08R project lock and exclusive evidence files.
# This receipt is scoped to the supplied command; it is never a full-goal V receipt.
set -u
cd "$(dirname "$0")/.."
TAG="${1:?new run tag}"; shift
test "$#" -gt 0 || exit 2
FAIL=0
. scripts/sg08r_harness.sh
sg_lock_acquire "$TAG" || exit 3
L="$(sg_run_dir "$TAG")" || exit 4
export L
printf 'run_id=%s\nwrapper_pid=%s\nhead=%s\n' "$SG08R_RUN_ID" "$$" "$(git rev-parse HEAD)" > "$L/RUN_INFO.txt"
git status --short > "$L/GIT_STATUS.txt"
date -Is > "$L/STARTED"
: > "$L/EXIT_CODES.txt"
: > "$L/STEP_MANIFEST.tsv"
: > "$L/ANNOTATIONS.txt"
find SingularityLab audit -name '*.lean' -print | sort > "$L/SOURCE_PATHS.txt"
printf '%s\n' SingularityLab.lean lakefile.toml lake-manifest.json lean-toolchain \
  scripts/sg_scoped_verify.sh scripts/sg_scoped_integrity.py scripts/sg08r_harness.sh \
  scripts/sg_abv_source_scan.py scripts/lean_source_scan.py >> "$L/SOURCE_PATHS.txt"
xargs -d '\n' sha256sum < "$L/SOURCE_PATHS.txt" > "$L/sources_pre.sha256"
sg_step command 0 "$@"
xargs -d '\n' sha256sum < "$L/SOURCE_PATHS.txt" > "$L/sources_post.sha256"
date -Is > "$L/FINISHED"
python3 -I scripts/sg_scoped_integrity.py "$L" "logs/$TAG.integrity.json" || FAIL=1
printf 'scoped_command_fail=%s\n' "$FAIL" > "$L/FINAL_VERDICT.txt"
cat "$L/EXIT_CODES.txt" "$L/FINAL_VERDICT.txt"
tail -n 12 "$L/command.log"
exit "$FAIL"
