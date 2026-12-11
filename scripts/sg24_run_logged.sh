#!/usr/bin/env bash
# SG-24 dev build wrapper (new file, derived from the frozen sg23_run_logged.sh; older scripts untouched).
# Usage: scripts/sg24_run_logged.sh <log-name> <command...>
# Writes logs/sg24_dev/<log-name>.log (header + combined stdout/stderr + footer) and
# logs/sg24_dev/<log-name>.exit.  Refuses to overwrite an existing log (noclobber semantics).
# The recorded exit code is the command's own status (no tee in the pipeline).
set -u
name="$1"; shift
root="$(cd "$(dirname "$0")/.." && pwd)"
dir="$root/logs/sg24_dev"
mkdir -p "$dir"
log="$dir/$name.log"
if [ -e "$log" ]; then echo "[$name] refuse: $log exists" >&2; exit 4; fi
set -o noclobber
{
  echo "# command: $*"
  echo "# cwd: $(pwd)"
  echo "# git HEAD: $(git -C "$root" rev-parse HEAD 2>/dev/null || echo NONE)"
  echo "# lean-toolchain: $(cat "$root/lean-toolchain" 2>/dev/null)"
  echo "# start: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "# ---- output ----"
} > "$log"
set +o noclobber
"$@" >> "$log" 2>&1
rc=$?
{
  echo "# ---- end output ----"
  echo "# end: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "# exit: $rc"
} >> "$log"
echo "$rc" > "$dir/$name.exit"
echo "[$name] exit=$rc log=logs/sg24_dev/$name.log"
exit $rc
