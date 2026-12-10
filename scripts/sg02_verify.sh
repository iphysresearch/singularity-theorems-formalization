#!/usr/bin/env bash
# SG-02 verification run: incremental build (project build cache is NOT cleared), per-module
# elaboration of every module of the import closure, whole-library audit, negative control, scans,
# hashes.  Usage: scripts/sg02_verify.sh <run-tag>
# Exit status is non-zero if any step deviates from its expected exit code, if the sources change
# during the run, or if the run directory already exists.
set -u
cd "$(dirname "$0")/.."
TAG="${1:?run tag}"
L="logs/$TAG"
if [ -e "$L" ]; then echo "refusing to reuse existing run directory $L" >&2; exit 2; fi
mkdir -p "$L"
FAIL=0
SRC="lakefile.toml lake-manifest.json lean-toolchain SingularityLab.lean $(find SingularityLab audit -name '*.lean' | sort | tr '\n' ' ') scripts/sg02_verify.sh scripts/sg02_closure.py scripts/lean_source_scan.py"
{
  printf 'invocation: '; printf '%q ' "$0" "$@"; echo
  echo "pwd=$(pwd -P)"
  echo "git_head=$(git rev-parse HEAD 2>&1)"
  echo "git_branch=$(git branch --show-current 2>&1)"
  echo "git_status_porcelain:"; git status --porcelain
  echo "script_sha256=$(sha256sum scripts/sg02_verify.sh | cut -d' ' -f1)"
} > "$L/RUN_INFO.txt" 2>&1
run() {  # run <name> <expected-exit> <cmd...>: log full output, exact argv, exit code
  local name="$1" expected="$2"; shift 2
  { printf '$ '; printf '%q ' "$@"; echo; echo "# started $(date -Is)"; } > "$L/$name.log"
  "$@" >> "$L/$name.log" 2>&1
  local rc=$?
  echo "# exit=$rc expected=$expected finished $(date -Is)" >> "$L/$name.log"
  local verdict=OK
  if [ "$rc" != "$expected" ]; then verdict=UNEXPECTED; FAIL=1; fi
  echo "$name exit=$rc expected=$expected $verdict" | tee -a "$L/EXIT_CODES.txt"
}
date -Is > "$L/STARTED"
sha256sum $SRC > "$L/sources_pre.sha256" || FAIL=1
{ lean --version; lake --version; } > "$L/versions.txt" 2>&1 || FAIL=1
for p in .lake/packages/*; do echo "$(basename "$p") $(git -C "$p" rev-parse HEAD) dirty=$(git -C "$p" status --porcelain | wc -l)"; done > "$L/package_revs.txt"
python3 -I scripts/sg02_closure.py SingularityLab.lean > "$L/closure.txt" || FAIL=1
run lake_build_nobuild_mathlib 0 lake build --no-build Mathlib
run lake_build 0 lake build SingularityLab
# fresh elaboration of every project module of the closure (imports from the built oleans)
: > "$L/module_elab_summary.txt"
while read -r mod; do
  f="$(echo "$mod" | tr '.' '/').lean"
  run "elab_${mod}" 0 lake env lean -DautoImplicit=false "$f"
  echo "$mod $(tail -n1 "$L/elab_${mod}.log")" >> "$L/module_elab_summary.txt"
done < "$L/closure.txt"
grep -l -E 'error|warning' "$L"/elab_*.log > "$L/elab_with_diagnostics.txt" 2>/dev/null || true
run audit 0 lake env lean -DautoImplicit=false audit/SG02Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit.log" || { echo "audit PASS line missing" | tee -a "$L/EXIT_CODES.txt"; FAIL=1; }
if grep -q 'sorryAx' "$L/audit.log"; then echo "sorryAx in audit log" | tee -a "$L/EXIT_CODES.txt"; FAIL=1; fi
# negative control: without lakefile options (plain lake env lean) the autoImplicit check must FAIL
run autoImplicit_negative_control 1 lake env lean SingularityLab/Env/AutoImplicitOff.lean
run forbidden_scan 0 python3 -I scripts/lean_source_scan.py SingularityLab.lean $(find SingularityLab audit -name '*.lean' | sort)
sha256sum $SRC > "$L/sources_post.sha256" || FAIL=1
if cmp -s "$L/sources_pre.sha256" "$L/sources_post.sha256"; then
  echo "sources unchanged during run" > "$L/SOURCE_IDENTITY.txt"
else
  echo "SOURCES CHANGED DURING RUN" > "$L/SOURCE_IDENTITY.txt"; FAIL=1
fi
find .lake/build/lib -name '*.olean' -path '*SingularityLab*' -exec sha256sum {} + | sort -k2 > "$L/oleans.sha256"
date -Is > "$L/FINISHED"
if [ "$FAIL" = 0 ]; then echo "RUN VERDICT: PASS" | tee "$L/VERDICT.txt"; else echo "RUN VERDICT: FAIL" | tee "$L/VERDICT.txt"; fi
exit "$FAIL"
