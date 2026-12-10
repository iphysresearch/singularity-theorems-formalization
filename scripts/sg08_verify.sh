#!/usr/bin/env bash
# SG-08 verification run (copied from sg07_verify.sh; audit file, regressions and import controls
# re-parametrised): incremental build (project build cache is NOT cleared), module coverage
# (every SingularityLab/**/*.lean is in the root import closure), per-module elaboration of every
# module of the closure, whole-library SG-08 audit (types, elision classification, axiom closures of
# all constants, module-membership dependency check that the SG-08 constants do not use pointwise
# NCC/TCC/full Ricci convergence, the pointwise => average shortcuts, the SG-06 null half-line
# condition or its exit/focusing/HP descendants, complete prints of the new budget predicates),
# regression run of the unchanged SG-07 and SG-06 audits, SG-06/SG-07/SG-08 single-module import
# controls (+ negative controls), the SG-08 identity-script git failure-closed negative control,
# untruncated Chain.noConfusion print, autoImplicit negative control, SG-04 expected failure
# (regression), forbidden-token scan, source identity.
# Usage: scripts/sg08_verify.sh <run-tag>
# Exit status is non-zero if any step deviates from its expected exit code, if any step expected
# to succeed reports an `error`, if an expected failure fails elsewhere than at its target, if the
# sources change during the run, or if the run directory already exists.
set -u
cd "$(dirname "$0")/.."
TAG="${1:?run tag}"
L="logs/$TAG"
if [ -e "$L" ]; then echo "refusing to reuse existing run directory $L" >&2; exit 2; fi
mkdir -p "$L"
FAIL=0
SRC="lakefile.toml lake-manifest.json lean-toolchain SingularityLab.lean $(find SingularityLab audit -name '*.lean' | sort | tr '\n' ' ') scripts/sg08_verify.sh scripts/sg02_closure.py scripts/lean_source_scan.py scripts/gen_types_appendix_sg08.py scripts/sg08_identity.py"
{
  printf 'invocation: '; printf '%q ' "$0" "$@"; echo
  echo "pwd=$(pwd -P)"
  echo "git_head=$(git rev-parse HEAD 2>&1)"
  echo "git_branch=$(git branch --show-current 2>&1)"
  echo "git_status_porcelain:"; git status --porcelain
  echo "script_sha256=$(sha256sum scripts/sg08_verify.sh | cut -d' ' -f1)"
} > "$L/RUN_INFO.txt" 2>&1
note() { echo "$1" | tee -a "$L/EXIT_CODES.txt"; }
run() {  # run <name> <expected-exit> <cmd...>: log full output, exact argv, exit code
  local name="$1" expected="$2"; shift 2
  { printf '$ '; printf '%q ' "$@"; echo; echo "# started $(date -Is)"; } > "$L/$name.log"
  "$@" >> "$L/$name.log" 2>&1
  local rc=$?
  echo "# exit=$rc expected=$expected finished $(date -Is)" >> "$L/$name.log"
  local verdict=OK
  if [ "$rc" != "$expected" ]; then verdict=UNEXPECTED; FAIL=1; fi
  if [ "$expected" = 0 ] && grep -q -E '(^|: )error' "$L/$name.log"; then verdict="$verdict+ERROR_IN_LOG"; FAIL=1; fi
  echo "$name exit=$rc expected=$expected $verdict" | tee -a "$L/EXIT_CODES.txt"
}
date -Is > "$L/STARTED"
sha256sum $SRC > "$L/sources_pre.sha256" || FAIL=1
{ lean --version; lake --version; } > "$L/versions.txt" 2>&1 || FAIL=1
for p in .lake/packages/*; do echo "$(basename "$p") $(git -C "$p" rev-parse HEAD) dirty=$(git -C "$p" status --porcelain | wc -l)"; done > "$L/package_revs.txt"
python3 -I scripts/sg02_closure.py SingularityLab.lean > "$L/closure.txt" || FAIL=1
# module coverage: the closure (minus the root) must be exactly the set of library source files
grep -v '^SingularityLab$' "$L/closure.txt" | sort > "$L/closure_modules.txt"
find SingularityLab -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort > "$L/source_modules.txt"
if cmp -s "$L/closure_modules.txt" "$L/source_modules.txt"; then
  note "module_coverage $(wc -l < "$L/closure_modules.txt") modules OK"
else
  note "module_coverage MISMATCH"; diff "$L/closure_modules.txt" "$L/source_modules.txt" >> "$L/EXIT_CODES.txt"; FAIL=1
fi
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
note "elab_logs_with_error_or_warning $(wc -l < "$L/elab_with_diagnostics.txt")"
if [ -s "$L/elab_with_diagnostics.txt" ]; then FAIL=1; fi
run audit 0 lake env lean -DautoImplicit=false audit/SG08Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit.log" && grep -q '^SG-ELISIONS' "$L/audit.log" && grep -q '^SG-DEP PASS' "$L/audit.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit.log" || { note "audit PASS/ELISIONS/DEP line missing"; FAIL=1; }
if grep -q 'sorryAx' "$L/audit.log"; then note "sorryAx in audit log"; FAIL=1; fi
# regression: the unchanged SG-06 audit file (incl. its SG-06 dependency check) still passes on the
# SG-07 library (earlier audit regressions were run in sg06_run2 / sg05_run1 and are not repeated)
run audit_sg07_regression 0 lake env lean -DautoImplicit=false audit/SG07Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg07_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg07_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg07_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg07_regression.log" || { note "SG-07 audit regression PASS line missing"; FAIL=1; }
run audit_sg06_regression 0 lake env lean -DautoImplicit=false audit/SG06Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg06_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg06_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg06_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg06_regression.log" || { note "SG-06 audit regression PASS line missing"; FAIL=1; }
# single-module import control (SG-06 regression): importing only MatrixODE.TidalVanish exposes the SG-04 theorem
run import_control 0 lake env lean -DautoImplicit=false audit/SG06ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control.log" || { note "import control PASS line missing"; FAIL=1; }
run import_negative_control 1 lake env lean -DautoImplicit=false audit/SG06ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control.log")" = 1 ] \
   && grep -q '^audit/SG06ImportNegative.lean:10:8: error(lean.unknownIdentifier): Unknown identifier `SingularityLab.MatrixODE.tidal_eq_zero_of_index_avg`' "$L/import_negative_control.log"; then
  note "import_negative_control fails at its target OK"
else note "import_negative_control fails elsewhere"; FAIL=1; fi
# SG-07 single-module import control: importing only Geometry.PlaneWaveAverage exposes both averaged
# conditions of the controlP plane wave without PlaneWaveControls
run import_control_sg07 0 lake env lean -DautoImplicit=false audit/SG07ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg07.log" || { note "SG-07 import control PASS line missing"; FAIL=1; }
run import_negative_control_sg07 1 lake env lean -DautoImplicit=false audit/SG07ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg07.log")" = 1 ] \
   && grep -q '^audit/SG07ImportNegative.lean:10:8: error(lean.unknownIdentifier): Unknown identifier `SingularityLab.Geometry.PlaneWave.planeWave_curvature_pair_strictness`' "$L/import_negative_control_sg07.log"; then
  note "import_negative_control_sg07 fails at its target OK"
else note "import_negative_control_sg07 fails elsewhere"; FAIL=1; fi
run import_control_sg08 0 lake env lean -DautoImplicit=false audit/SG08ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg08.log" || { note "SG-08 import control PASS line missing"; FAIL=1; }
run import_negative_control_sg08 1 lake env lean -DautoImplicit=false audit/SG08ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg08.log")" = 1 ] \
   && grep -q 'error(lean.unknownIdentifier): Unknown identifier `SingularityLab.Geometry.LorentzSpacetime.TrappedSurfaceFiniteBudget`' "$L/import_negative_control_sg08.log"; then
  note "import_negative_control_sg08 fails at its target OK"
else note "import_negative_control_sg08 fails elsewhere"; FAIL=1; fi
run identity_git_negative_control 0 python3 -I scripts/sg08_identity.py --git-negative-control
grep -q '^GIT-NEGATIVE-CONTROL VERDICT: PASS' "$L/identity_git_negative_control.log" || { note "identity git failure-closed negative control missing"; FAIL=1; }
run chain_noConfusion 0 lake env lean -DautoImplicit=false audit/SG04ChainNoConfusion.lean
if grep -q '⋯' "$L/chain_noConfusion.log"; then note "elision left in Chain.noConfusion print"; FAIL=1; else note "chain_noConfusion no elision OK"; fi
# negative control: without lakefile options (plain lake env lean) the autoImplicit check must FAIL
run autoImplicit_negative_control 1 lake env lean SingularityLab/Env/AutoImplicitOff.lean
# the control file has two independent checks (option guard at line 13, `#guard_msgs` at line 26):
# exactly these two errors are expected, nothing else
if [ "$(grep -c -E '(^|: )error' "$L/autoImplicit_negative_control.log")" = 2 ] \
   && grep -q '^SingularityLab/Env/AutoImplicitOff.lean:13:0: error: SingularityLab must be built with autoImplicit = false' "$L/autoImplicit_negative_control.log" \
   && grep -q '^SingularityLab/Env/AutoImplicitOff.lean:26:0: error: .*Docstring on `#guard_msgs` does not match generated message' "$L/autoImplicit_negative_control.log"; then
  note "autoImplicit_negative_control fails at its target OK"
else note "autoImplicit_negative_control fails elsewhere"; FAIL=1; fi
# SG-04 expected failure (regression; an interface check only: Minkowski's trapping data are not
# formalised, so this is not an independence result): stuck exactly at the genericity goal
run expected_failure_generic 1 lake env lean -DautoImplicit=false audit/SG04ExpectedFailure.lean
if [ "$(grep -c -E '(^|: )error' "$L/expected_failure_generic.log")" = 1 ] && grep -q '⊢ minkowskiSpacetime.CausalGeneric' "$L/expected_failure_generic.log"; then
  note "expected_failure_generic fails at its target OK"
else note "expected_failure_generic fails elsewhere"; FAIL=1; fi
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
