#!/usr/bin/env bash
# SG-25 dev check wrapper (new file; frozen older sg*_run_logged.sh untouched).
# Usage: scripts/sg25_run_logged.sh <name> <command...>
# Every invocation gets a NEW unique base  logs/sg25_dev/<name>.<UTCstamp>.<pid>  and creates, with
# noclobber, <base>.log (header/footer), <base>.out (stdout), <base>.err (stderr), <base>.exit.
# An existing file for that base is never overwritten (refuse, exit 4).  The recorded exit code is the
# command's own status (stdout/stderr go straight to files; no tee).  pipefail is on.
# Printed to the console: only the exit code, sizes, the first 40 error/sorry/warning lines and the
# last 15 stdout lines (plus last 15 stderr lines when stderr is non-empty).
set -u
set -o pipefail
set -o noclobber
if [ $# -lt 2 ]; then echo "usage: sg25_run_logged.sh <name> <command...>" >&2; exit 2; fi
name="$1"; shift
case "$name" in ""|*/*|.*) echo "sg25_run_logged: bad name '$name'" >&2; exit 2;; esac
root="$(cd "$(dirname "$0")/.." && pwd)"
dir="$root/logs/sg25_dev"
mkdir -p "$dir"
base="$dir/$name.$(date -u +%Y%m%dT%H%M%SZ).$$"
rel="logs/sg25_dev/$(basename "$base")"
for ext in log out err exit; do
  if [ -e "$base.$ext" ]; then echo "[$name] refuse: $rel.$ext exists" >&2; exit 4; fi
done
{
  echo "# command: $*"
  echo "# cwd: $(pwd)"
  echo "# git HEAD: $(git -C "$root" rev-parse HEAD 2>/dev/null || echo NONE)"
  echo "# lean-toolchain: $(cat "$root/lean-toolchain" 2>/dev/null)"
  echo "# start: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "# stdout: $rel.out ; stderr: $rel.err"
} > "$base.log" || { echo "[$name] refuse: cannot create $rel.log" >&2; exit 4; }
: > "$base.out" || exit 4
: > "$base.err" || exit 4
"$@" >> "$base.out" 2>> "$base.err"
rc=$?
{
  echo "# end: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "# exit: $rc"
} >> "$base.log"
echo "$rc" > "$base.exit" || { echo "[$name] refuse: cannot create $rel.exit" >&2; exit 4; }
echo "[$name] exit=$rc log=$rel.{log,out,err,exit} out=$(wc -c < "$base.out")B err=$(wc -c < "$base.err")B"
grep -nE "error|sorry|warning" "$base.out" "$base.err" | head -n 40
tail -n 15 "$base.out"
if [ -s "$base.err" ]; then echo "--- stderr tail ---"; tail -n 15 "$base.err"; fi
exit "$rc"
