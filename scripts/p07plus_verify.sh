#!/usr/bin/env bash
# P-07+ verification run (new file, derived from the frozen sg29r_verify.sh which stays unchanged).
# Primary audit: audit/SG3107Audit.lean (the P-07+ audit; the file name SG<digits>Audit.lean is required by the
# frozen SG-08R structure checker, which resolves the audit source only by that pattern) (whole library + P-07+ dependency check + private-constant control +
# splicing/premise audit of the two P-07+ general targets + witness-unclosed certificate); expected-type harness:
# audit/P07PlusExpected.lean (registered at C1 e622c20 before any P-07+ proof).  The SG-29R audit and harness become regressions
# next to SG-29 … SG-06; the SG-28 import positive/negative controls stay; identity against the sealed
# SG-30 delivery head SG30_D=823bebe (SG-29R R_D=e7ab0d9 as second visibility reference); the run refuses to start unless
# HEAD == V and records HEAD == V again at the end.  Mutex / run directory / step logs / closing sections
# unchanged from SG-08R.
#
# Usage: scripts/sg31_verify.sh <run-tag> <V (40 hex)>
set -u
cd "$(dirname "$0")/.."
TAG="${1:?run tag}"
V="${2:?verified commit (40 hex)}"
FAIL=0
case "$V" in
  [0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f]) ;;
  *) echo "sg31_verify: V must be an explicit 40-hex SHA, got '$V'" >&2; exit 5;;
esac
HEAD_PRE="$(git rev-parse HEAD)"
if [ "$HEAD_PRE" != "$V" ]; then echo "sg31_verify: HEAD $HEAD_PRE != V $V; refusing to start" >&2; exit 5; fi
. scripts/sg08r_harness.sh
sg_lock_acquire "$TAG" || exit 3
L="$(sg_run_dir "$TAG")" || exit 4
note() { sg_note "$1"; }
run() { sg_step "$@"; }
SRC="lakefile.toml lake-manifest.json lean-toolchain CAS_NONE SingularityLab.lean $(find SingularityLab audit -name '*.lean' | sort | tr '\n' ' ') CLAUDE.md scripts/sg08r_harness.sh scripts/sg08r_integrity.py scripts/sg02_closure.py scripts/lean_source_scan.py scripts/gen_types_appendix_sg11.py scripts/sg09_identity.py scripts/sg10_identity.py scripts/sg11_identity.py scripts/sg11_review_diffs.sh scripts/sg11_package.py scripts/sg11_outer.py scripts/sg11r_review_diffs.sh scripts/sg11r_package.py scripts/sg11r_outer.py scripts/gen_types_appendix_sg11r.py scripts/sg11r_identity.py scripts/sg11r_verify.sh scripts/sg12_verify.sh scripts/sg12_identity.py scripts/sg12_review_diffs.sh scripts/sg12_package.py scripts/sg12_outer.py scripts/gen_types_appendix_sg12.py scripts/sg12_autosave.py scripts/sg13_verify.sh scripts/sg13_identity.py scripts/sg13_review_diffs.sh scripts/sg13_package.py scripts/sg13_outer.py scripts/gen_types_appendix_sg13.py scripts/sg13_autosave.py scripts/sg14_verify.sh scripts/sg14_identity.py scripts/sg14_autosave.py scripts/sg14_review_diffs.sh scripts/sg14_package.py scripts/sg14_outer.py scripts/gen_types_appendix_sg14.py scripts/sg15_verify.sh scripts/sg15_identity.py scripts/sg15_autosave.py scripts/sg15_review_diffs.sh scripts/sg15_package.py scripts/sg15_outer.py scripts/gen_types_appendix_sg15.py scripts/sg16_verify.sh scripts/sg16_identity.py scripts/sg16_autosave.py scripts/sg16_review_diffs.sh scripts/sg16_package.py scripts/sg16_outer.py scripts/gen_types_appendix_sg16.py scripts/sg17_verify.sh scripts/sg17_identity.py scripts/sg17_autosave.py scripts/sg17_review_diffs.sh scripts/sg17_package.py scripts/sg17_outer.py scripts/gen_types_appendix_sg17.py scripts/sg18_verify.sh scripts/sg18_identity.py scripts/sg18_autosave.py scripts/sg18_review_diffs.sh scripts/sg18_package.py scripts/sg18_outer.py scripts/gen_types_appendix_sg18.py scripts/sg19_verify.sh scripts/sg19_identity.py scripts/sg19_autosave.py scripts/sg19_review_diffs.sh scripts/sg19_package.py scripts/sg19_outer.py scripts/gen_types_appendix_sg19.py scripts/sg20_verify.sh scripts/sg20_identity.py scripts/sg20_autosave.py scripts/sg20_review_diffs.sh scripts/sg20_package.py scripts/sg20_outer.py scripts/gen_types_appendix_sg20.py scripts/sg20_run_logged.sh scripts/sg20_omitted_logs.py scripts/sg21_verify.sh scripts/sg21_identity.py scripts/sg21_autosave.py scripts/sg21_review_diffs.sh scripts/sg21_package.py scripts/sg21_outer.py scripts/gen_types_appendix_sg21.py scripts/sg21_run_logged.sh scripts/sg21_gen_audit.py scripts/sg21_omitted_logs.py scripts/sg22_verify.sh scripts/sg22_identity.py scripts/sg22_autosave.py scripts/sg22_review_diffs.sh scripts/sg22_package.py scripts/sg22_outer.py scripts/gen_types_appendix_sg22.py scripts/sg22_run_logged.sh scripts/sg22_gen_audit.py scripts/sg22_omitted_logs.py scripts/sg22_guard.py scripts/sg23_verify.sh scripts/sg23_identity.py scripts/sg23_autosave.py scripts/sg23_review_diffs.sh scripts/sg23_package.py scripts/sg23_outer.py scripts/gen_types_appendix_sg23.py scripts/sg23_run_logged.sh scripts/sg23_gen_audit.py scripts/sg23_omitted_logs.py scripts/sg23_guard.py scripts/sg24_verify.sh scripts/sg24_identity.py scripts/sg24_autosave.py scripts/sg24_review_diffs.sh scripts/sg24_package.py scripts/sg24_outer.py scripts/gen_types_appendix_sg24.py scripts/sg24_run_logged.sh scripts/sg24_gen_audit.py scripts/sg24_omitted_logs.py scripts/sg24_guard.py scripts/sg25_verify.sh scripts/sg25_identity.py scripts/sg25_autosave.py scripts/sg25_review_diffs.sh scripts/sg25_package.py scripts/sg25_outer.py scripts/gen_types_appendix_sg25.py scripts/sg25_run_logged.sh scripts/sg25_gen_audit.py scripts/sg25_omitted_logs.py scripts/sg25_guard.py scripts/sg26_verify.sh scripts/sg26_identity.py scripts/sg26_autosave.py scripts/sg26_review_diffs.sh scripts/sg26_package.py scripts/sg26_outer.py scripts/gen_types_appendix_sg26.py scripts/sg26_run_logged.sh scripts/sg26_gen_audit.py scripts/sg26_omitted_logs.py scripts/sg26_guard.py scripts/sg27_verify.sh scripts/sg27_identity.py scripts/sg27_autosave.py scripts/sg27_review_diffs.sh scripts/sg27_package.py scripts/sg27_outer.py scripts/gen_types_appendix_sg27.py scripts/sg27_run_logged.sh scripts/sg27_gen_audit.py scripts/sg27_omitted_logs.py scripts/sg27_guard.py scripts/sg28_verify.sh scripts/sg28_identity.py scripts/sg28_autosave.py scripts/sg28_review_diffs.sh scripts/sg28_package.py scripts/sg28_outer.py scripts/gen_types_appendix_sg28.py scripts/sg28_run_logged.sh scripts/sg28_gen_audit.py scripts/sg28_omitted_logs.py scripts/sg28_guard.py scripts/sg29_verify.sh scripts/sg29_identity.py scripts/sg29_autosave.py scripts/sg29_review_diffs.sh scripts/sg29_package.py scripts/sg29_outer.py scripts/gen_types_appendix_sg29.py scripts/sg29_run_logged.sh scripts/sg29_gen_audit.py scripts/sg29_omitted_logs.py scripts/sg29_guard.py scripts/sg30_run_logged.sh scripts/sg30_guard.py scripts/sg30_autosave.py scripts/sg30_gen_audit.py scripts/sg30_verify.sh scripts/sg30_identity.py scripts/sg30_package.py scripts/sg30_outer.py scripts/sg30_review_diffs.sh scripts/gen_types_appendix_sg30.py scripts/sg30_omitted_logs.py scripts/sg30_paths.py scripts/sg31_run_logged.sh scripts/sg31_guard.py scripts/sg31_autosave.py scripts/p07plus_gen_audit.py scripts/p07plus_verify.sh scripts/sg29r_gen_audit.py scripts/sg29r_verify.sh scripts/sg29r_identity.py scripts/sg29r_package.py scripts/sg29r_outer.py scripts/sg29r_review_diffs.sh scripts/gen_types_appendix_sg29r.py scripts/sg29r_omitted_logs.py scripts/sg29r_paths.py scripts/sg31_gen_audit.py scripts/sg31_verify.sh scripts/sg31_identity.py scripts/sg31_package.py scripts/sg31_outer.py scripts/sg31_review_diffs.sh scripts/gen_types_appendix_sg31.py scripts/sg31_omitted_logs.py scripts/sg31_paths.py logs/sg30_run1/audit.log logs/sg29r_run1/audit.log logs/sg29_run3/audit.log logs/sg28_run2/audit.log logs/sg27_run3/audit.log logs/sg26_run1/audit.log logs/sg25_run1/audit.log logs/sg24_run2/audit.log logs/sg23_run4/audit.log logs/sg22_run1/audit.log logs/sg21_run2/audit.log logs/sg20_run2/audit.log logs/sg19_run1/audit.log logs/sg18_run2/audit.log"
SRC="${SRC/CAS_NONE /}"
{
  printf 'invocation: '; printf '%q ' "$0" "$@"; echo
  echo "pwd=$(pwd -P)"
  echo "run_id=$SG08R_RUN_ID"
  echo "wrapper_pid=$$"
  echo "git_head=$(git rev-parse HEAD 2>&1)"
  echo "verified_commit_V=$V"
  echo "git_branch=$(git branch --show-current 2>&1)"
  echo "git_status_porcelain:"; git status --porcelain
  echo "script_sha256=$(sha256sum scripts/sg31_verify.sh scripts/sg08r_harness.sh | tr '\n' ' ')"
} > "$L/RUN_INFO.txt" 2>&1
: > "$L/EXIT_CODES.txt"; : > "$L/STEP_MANIFEST.tsv"; : > "$L/ANNOTATIONS.txt"
date -Is > "$L/STARTED"
sha256sum $SRC > "$L/sources_pre.sha256" || FAIL=1
{ lean --version; lake --version; } > "$L/versions.txt" 2>&1 || FAIL=1
for p in .lake/packages/*; do echo "$(basename "$p") $(git -C "$p" rev-parse HEAD) dirty=$(git -C "$p" status --porcelain | wc -l)"; done > "$L/package_revs.txt"
python3 -I scripts/sg02_closure.py SingularityLab.lean > "$L/closure.txt" || FAIL=1
grep -v '^SingularityLab$' "$L/closure.txt" | sort > "$L/closure_modules.txt"
find SingularityLab -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort > "$L/source_modules.txt"
if cmp -s "$L/closure_modules.txt" "$L/source_modules.txt"; then
  note "module_coverage $(wc -l < "$L/closure_modules.txt") modules OK"
else
  note "module_coverage MISMATCH"; diff "$L/closure_modules.txt" "$L/source_modules.txt" >> "$L/ANNOTATIONS.txt"; FAIL=1
fi
run lake_build_nobuild_mathlib 0 lake build --no-build Mathlib
run lake_build 0 lake build SingularityLab
: > "$L/module_elab_summary.txt"
while read -r mod; do
  f="$(echo "$mod" | tr '.' '/').lean"
  run "elab_${mod}" 0 lake env lean -DautoImplicit=false "$f"
  echo "$mod $(tail -n1 "$L/elab_${mod}.log")" >> "$L/module_elab_summary.txt"
done < "$L/closure.txt"
grep -l -E 'error|warning' "$L"/elab_*.log > "$L/elab_with_diagnostics.txt" 2>/dev/null || true
note "elab_logs_with_error_or_warning $(wc -l < "$L/elab_with_diagnostics.txt")"
if [ -s "$L/elab_with_diagnostics.txt" ]; then FAIL=1; fi
# primary audit: the SG-31 audit (whole library, full-constant + SG-31 dependency tiers + premise inputs)
run audit 0 lake env lean -DautoImplicit=false audit/SG3107Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit.log" && grep -q '^SG-ELISIONS' "$L/audit.log" && grep -q '^SG-DEP PASS' "$L/audit.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit.log" && grep -q '^SG-REG-INPUT PASS' "$L/audit.log" || { note "SG-31 audit PASS/ELISIONS/DEP/REG-INPUT line missing"; FAIL=1; }
if grep -q 'sorryAx' "$L/audit.log"; then note "sorryAx in audit log"; FAIL=1; fi
# expected-type harness: the 16 SG-31 types registered at C1 before any proof, closed by production theorems
run expected_types 0 lake env lean -DautoImplicit=false audit/P07PlusExpected.lean
# identity against the sealed SG-30 delivery head SG30_D=823bebe (explicit V, never HEAD)
run identity 0 python3 -I scripts/sg31_identity.py logs/sg30_run1/audit.log "$L/audit.log" "$V" logs/sg29r_run1/audit.log
grep -q '^IDENTITY VERDICT: PASS' "$L/identity.log" || { note "SG-31 identity verdict missing"; FAIL=1; }
# regressions: the unchanged SG-29R audit and harness still pass
run audit_sg29r_regression 0 lake env lean -DautoImplicit=false audit/SG29RAudit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg29r_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg29r_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg29r_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg29r_regression.log" && grep -q '^SG-REG-INPUT PASS' "$L/audit_sg29r_regression.log" || { note "SG-29R audit regression PASS line missing"; FAIL=1; }
run expected_types_sg29r_regression 0 lake env lean -DautoImplicit=false audit/SG29RExpected.lean
# regressions: the unchanged SG-29 audit (incl. its dependency tiers and regularity inputs) and harness still pass
run audit_sg29_regression 0 lake env lean -DautoImplicit=false audit/SG29Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg29_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg29_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg29_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg29_regression.log" && grep -q '^SG-REG-INPUT PASS' "$L/audit_sg29_regression.log" || { note "SG-29 audit regression PASS line missing"; FAIL=1; }
run expected_types_sg29_regression 0 lake env lean -DautoImplicit=false audit/SG29Expected.lean
# regressions: the unchanged SG-28 audit (incl. its dependency tiers and regularity inputs) and harness still pass
run audit_sg28_regression 0 lake env lean -DautoImplicit=false audit/SG28Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg28_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg28_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg28_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg28_regression.log" && grep -q '^SG-REG-INPUT PASS' "$L/audit_sg28_regression.log" || { note "SG-28 audit regression PASS line missing"; FAIL=1; }
run expected_types_sg28_regression 0 lake env lean -DautoImplicit=false audit/SG28Expected.lean
# regressions: the unchanged SG-27 audit (incl. its dependency tiers and regularity inputs) and harness still pass
run audit_sg27_regression 0 lake env lean -DautoImplicit=false audit/SG27Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg27_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg27_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg27_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg27_regression.log" && grep -q '^SG-REG-INPUT PASS' "$L/audit_sg27_regression.log" || { note "SG-27 audit regression PASS line missing"; FAIL=1; }
run expected_types_sg27_regression 0 lake env lean -DautoImplicit=false audit/SG27Expected.lean
# regressions: the unchanged SG-26 audit (incl. its dependency tiers and regularity inputs) and harness still pass
run audit_sg26_regression 0 lake env lean -DautoImplicit=false audit/SG26Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg26_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg26_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg26_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg26_regression.log" && grep -q '^SG-REG-INPUT PASS' "$L/audit_sg26_regression.log" || { note "SG-26 audit regression PASS line missing"; FAIL=1; }
run expected_types_sg26_regression 0 lake env lean -DautoImplicit=false audit/SG26Expected.lean
# regressions: the unchanged SG-25 audit (incl. its dependency tiers and regularity inputs) and harness still pass
run audit_sg25_regression 0 lake env lean -DautoImplicit=false audit/SG25Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg25_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg25_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg25_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg25_regression.log" && grep -q '^SG-REG-INPUT PASS' "$L/audit_sg25_regression.log" || { note "SG-25 audit regression PASS line missing"; FAIL=1; }
run expected_types_sg25_regression 0 lake env lean -DautoImplicit=false audit/SG25Expected.lean
# regressions: the unchanged SG-24 audit (incl. its dependency tiers and regularity inputs) and harness still pass
run audit_sg24_regression 0 lake env lean -DautoImplicit=false audit/SG24Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg24_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg24_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg24_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg24_regression.log" && grep -q '^SG-REG-INPUT PASS' "$L/audit_sg24_regression.log" || { note "SG-24 audit regression PASS line missing"; FAIL=1; }
run expected_types_sg24_regression 0 lake env lean -DautoImplicit=false audit/SG24Expected.lean
# regressions: the unchanged SG-23 audit (incl. its dependency tiers and regularity inputs) and harness still pass
run audit_sg23_regression 0 lake env lean -DautoImplicit=false audit/SG23Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg23_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg23_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg23_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg23_regression.log" && grep -q '^SG-REG-INPUT PASS' "$L/audit_sg23_regression.log" || { note "SG-23 audit regression PASS line missing"; FAIL=1; }
run expected_types_sg23_regression 0 lake env lean -DautoImplicit=false audit/SG23Expected.lean
# regressions: the unchanged SG-22 audit (incl. its dependency tiers and regularity inputs) and harness still pass
run audit_sg22_regression 0 lake env lean -DautoImplicit=false audit/SG22Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg22_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg22_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg22_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg22_regression.log" && grep -q '^SG-REG-INPUT PASS' "$L/audit_sg22_regression.log" || { note "SG-22 audit regression PASS line missing"; FAIL=1; }
run expected_types_sg22_regression 0 lake env lean -DautoImplicit=false audit/SG22Expected.lean
# regressions: the unchanged SG-21 audit (incl. its dependency tiers and regularity inputs) and harness still pass
run audit_sg21_regression 0 lake env lean -DautoImplicit=false audit/SG21Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg21_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg21_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg21_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg21_regression.log" && grep -q '^SG-REG-INPUT PASS' "$L/audit_sg21_regression.log" || { note "SG-21 audit regression PASS line missing"; FAIL=1; }
run expected_types_sg21_regression 0 lake env lean -DautoImplicit=false audit/SG21Expected.lean
# regressions: the unchanged SG-20 audit (incl. its dependency tiers and regularity inputs) and harness still pass
run audit_sg20_regression 0 lake env lean -DautoImplicit=false audit/SG20Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg20_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg20_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg20_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg20_regression.log" && grep -q '^SG-REG-INPUT PASS' "$L/audit_sg20_regression.log" || { note "SG-20 audit regression PASS line missing"; FAIL=1; }
run expected_types_sg20_regression 0 lake env lean -DautoImplicit=false audit/SG20Expected.lean
# regressions: the unchanged SG-19 audit (incl. its dependency tiers and regularity inputs) and harness still pass
run audit_sg19_regression 0 lake env lean -DautoImplicit=false audit/SG19Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg19_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg19_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg19_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg19_regression.log" && grep -q '^SG-REG-INPUT PASS' "$L/audit_sg19_regression.log" || { note "SG-19 audit regression PASS line missing"; FAIL=1; }
run expected_types_sg19_regression 0 lake env lean -DautoImplicit=false audit/SG19Expected.lean
# regressions: the unchanged SG-18 audit (incl. its dependency tiers and regularity inputs) and harness still pass
run audit_sg18_regression 0 lake env lean -DautoImplicit=false audit/SG18Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg18_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg18_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg18_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg18_regression.log" && grep -q '^SG-REG-INPUT PASS' "$L/audit_sg18_regression.log" || { note "SG-18 audit regression PASS line missing"; FAIL=1; }
run expected_types_sg18_regression 0 lake env lean -DautoImplicit=false audit/SG18Expected.lean
# regressions: the unchanged SG-17 audit (incl. its dependency tiers and regularity inputs) and harness still pass
run audit_sg17_regression 0 lake env lean -DautoImplicit=false audit/SG17Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg17_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg17_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg17_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg17_regression.log" && grep -q '^SG-REG-INPUT PASS' "$L/audit_sg17_regression.log" || { note "SG-17 audit regression PASS line missing"; FAIL=1; }
run expected_types_sg17_regression 0 lake env lean -DautoImplicit=false audit/SG17Expected.lean
# regressions: the unchanged SG-16 audit and expected-type harness still pass
run audit_sg16_regression 0 lake env lean -DautoImplicit=false audit/SG16Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg16_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg16_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg16_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg16_regression.log" || { note "SG-16 audit regression PASS line missing"; FAIL=1; }
run expected_types_sg16_regression 0 lake env lean -DautoImplicit=false audit/SG16Expected.lean
# regressions: the unchanged SG-15 audit and expected-type harness still pass
run audit_sg15_regression 0 lake env lean -DautoImplicit=false audit/SG15Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg15_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg15_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg15_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg15_regression.log" || { note "SG-15 audit regression PASS line missing"; FAIL=1; }
run expected_types_sg15_regression 0 lake env lean -DautoImplicit=false audit/SG15Expected.lean
# regressions: the unchanged SG-14 audit and expected-type harness still pass
run audit_sg14_regression 0 lake env lean -DautoImplicit=false audit/SG14Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg14_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg14_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg14_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg14_regression.log" || { note "SG-14 audit regression PASS line missing"; FAIL=1; }
run expected_types_sg14_regression 0 lake env lean -DautoImplicit=false audit/SG14Expected.lean
# regressions: the unchanged SG-13 audit and expected-type harness still pass
run audit_sg13_regression 0 lake env lean -DautoImplicit=false audit/SG13Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg13_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg13_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg13_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg13_regression.log" || { note "SG-13 audit regression PASS line missing"; FAIL=1; }
run expected_types_sg13_regression 0 lake env lean -DautoImplicit=false audit/SG13Expected.lean
# regressions: the unchanged SG-12 audit and expected-type harness still pass
run audit_sg12_regression 0 lake env lean -DautoImplicit=false audit/SG12Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg12_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg12_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg12_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg12_regression.log" || { note "SG-12 audit regression PASS line missing"; FAIL=1; }
run expected_types_sg12_regression 0 lake env lean -DautoImplicit=false audit/SG12Expected.lean
# regressions: the unchanged SG-11R audit and expected-type harness still pass
run audit_sg11r_regression 0 lake env lean -DautoImplicit=false audit/SG11RAudit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg11r_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg11r_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg11r_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg11r_regression.log" || { note "SG-11R audit regression PASS line missing"; FAIL=1; }
run expected_types_sg11r_regression 0 lake env lean -DautoImplicit=false audit/SG11RExpected.lean
# regressions: the unchanged SG-11, SG-10, SG-09, SG-08, SG-07 and SG-06 audit files still pass
run audit_sg11_regression 0 lake env lean -DautoImplicit=false audit/SG11Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg11_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg11_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg11_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg11_regression.log" || { note "SG-11 audit regression PASS line missing"; FAIL=1; }
run audit_sg10_regression 0 lake env lean -DautoImplicit=false audit/SG10Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg10_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg10_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg10_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg10_regression.log" || { note "SG-10 audit regression PASS line missing"; FAIL=1; }
# regression: the unchanged SG-09 audit file still passes on the SG-11 library
run audit_sg09_regression 0 lake env lean -DautoImplicit=false audit/SG09Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg09_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg09_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg09_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg09_regression.log" || { note "SG-09 audit regression PASS line missing"; FAIL=1; }
run audit_sg08_regression 0 lake env lean -DautoImplicit=false audit/SG08Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg08_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg08_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg08_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg08_regression.log" || { note "SG-08 audit regression PASS line missing"; FAIL=1; }
run audit_sg07_regression 0 lake env lean -DautoImplicit=false audit/SG07Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg07_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg07_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg07_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg07_regression.log" || { note "SG-07 audit regression PASS line missing"; FAIL=1; }
run audit_sg06_regression 0 lake env lean -DautoImplicit=false audit/SG06Audit.lean
grep -q '^SG-AUDIT PASS' "$L/audit_sg06_regression.log" && grep -q '^SG-AUDIT-LOCAL PASS' "$L/audit_sg06_regression.log" && grep -q '^SG-DEP PASS' "$L/audit_sg06_regression.log" && grep -q '^SG-DEP-PRIVATE PASS' "$L/audit_sg06_regression.log" || { note "SG-06 audit regression PASS line missing"; FAIL=1; }
# single-module import control (SG-06 regression)
run import_control 0 lake env lean -DautoImplicit=false audit/SG06ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control.log" || { note "import control PASS line missing"; FAIL=1; }
run import_negative_control 1 lake env lean -DautoImplicit=false audit/SG06ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control.log")" = 1 ] \
   && grep -q '^audit/SG06ImportNegative.lean:10:8: error(lean.unknownIdentifier): Unknown identifier `SingularityLab.MatrixODE.tidal_eq_zero_of_index_avg`' "$L/import_negative_control.log"; then
  note "import_negative_control fails at its target OK"
else note "import_negative_control fails elsewhere"; FAIL=1; fi
run import_control_sg07 0 lake env lean -DautoImplicit=false audit/SG07ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg07.log" || { note "SG-07 import control PASS line missing"; FAIL=1; }
run import_negative_control_sg07 1 lake env lean -DautoImplicit=false audit/SG07ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg07.log")" = 1 ] \
   && grep -q 'error(lean.unknownIdentifier): Unknown identifier `SingularityLab.Geometry.PlaneWave.planeWave_curvature_pair_strictness`' "$L/import_negative_control_sg07.log"; then
  note "import_negative_control_sg07 fails at its target OK"
else note "import_negative_control_sg07 fails elsewhere"; FAIL=1; fi
run import_control_sg08 0 lake env lean -DautoImplicit=false audit/SG08ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg08.log" || { note "SG-08 import control PASS line missing"; FAIL=1; }
run import_negative_control_sg08 1 lake env lean -DautoImplicit=false audit/SG08ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg08.log")" = 1 ] \
   && grep -q 'error(lean.unknownIdentifier): Unknown identifier `SingularityLab.Geometry.LorentzSpacetime.TrappedSurfaceFiniteBudget`' "$L/import_negative_control_sg08.log"; then
  note "import_negative_control_sg08 fails at its target OK"
else note "import_negative_control_sg08 fails elsewhere"; FAIL=1; fi
# SG-09 single-module import control: importing only Geometry.PointPlateauBudget exposes the
# point-source budget, the real point-cone exit and the branch roots, but not the unified root
run import_control_sg09 0 lake env lean -DautoImplicit=false audit/SG09ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg09.log" || { note "SG-09 import control PASS line missing"; FAIL=1; }
run import_negative_control_sg09 1 lake env lean -DautoImplicit=false audit/SG09ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg09.log")" = 1 ] \
   && grep -q 'error(lean.unknownIdentifier): Unknown constant `SingularityLab.Geometry.LorentzSpacetime.HPFiniteBudgetTrappingCondition`' "$L/import_negative_control_sg09.log"; then
  note "import_negative_control_sg09 fails at its target OK"
else note "import_negative_control_sg09 fails elsewhere"; FAIL=1; fi
# SG-10 single-module import control: importing only Geometry.MatterConvergence exposes the independent matter averages and their equivalence, but not the matter budget trigger module
run import_control_sg10 0 lake env lean -DautoImplicit=false audit/SG10ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg10.log" || { note "SG-10 import control PASS line missing"; FAIL=1; }
run import_negative_control_sg10 1 lake env lean -DautoImplicit=false audit/SG10ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg10.log")" = 1 ] && grep -qE 'error[(]lean[.]unknownIdentifier[)]: Unknown (identifier|constant) .*NullMatterPlateauAverage' "$L/import_negative_control_sg10.log"; then
  note "import_negative_control_sg10 fails at its target OK"
else note "import_negative_control_sg10 fails elsewhere"; FAIL=1; fi
# SG-24 import control (regression): importing only Geometry.C2ConjMain exposes the general SG-24 core but no control-proof/bridge-proof/plane-wave/old-non-maximality/flow/exp/HP module (C1/input-definition modules disclosed)
run import_control_sg24 0 lake env lean -DautoImplicit=false audit/SG24ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg24.log" || { note "SG-24 import control PASS line missing"; FAIL=1; }
run import_negative_control_sg24 1 lake env lean -DautoImplicit=false audit/SG24ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg24.log")" = 1 ] && grep -qE 'error[(]lean[.]unknownIdentifier[)]: Unknown (identifier|constant) .*controlPWConjugate' "$L/import_negative_control_sg24.log"; then
  note "import_negative_control_sg24 fails at its target OK"
else note "import_negative_control_sg24 fails elsewhere"; FAIL=1; fi
# SG-25 import control (regression): importing only Geometry.C2NullMain exposes the general SG-25 core but no control-proof/plane-wave/old-null-non-maximality/flow/exp/HP module (C1/input-definition modules disclosed)
run import_control_sg25 0 lake env lean -DautoImplicit=false audit/SG25ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg25.log" || { note "SG-25 import control PASS line missing"; FAIL=1; }
run import_negative_control_sg25 1 lake env lean -DautoImplicit=false audit/SG25ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg25.log")" = 1 ] && grep -qE 'error[(]lean[.]unknownIdentifier[)]: Unknown (identifier|constant) .*controlPWNullConjugate' "$L/import_negative_control_sg25.log"; then
  note "import_negative_control_sg25 fails at its target OK"
else note "import_negative_control_sg25 fails elsewhere"; FAIL=1; fi
# SG-26 import control (regression): importing only Geometry.C2ExpRadial exposes the general SG-26 core but no control-proof/plane-wave/old-smooth-exp/normal/flow/HP module (C1/input-definition modules disclosed)
run import_control_sg26 0 lake env lean -DautoImplicit=false audit/SG26ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg26.log" || { note "SG-26 import control PASS line missing"; FAIL=1; }
run import_negative_control_sg26 1 lake env lean -DautoImplicit=false audit/SG26ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg26.log")" = 1 ] && grep -qE 'error[(]lean[.]unknownIdentifier[)]: Unknown (identifier|constant) .*controlPWExpKernel' "$L/import_negative_control_sg26.log"; then
  note "import_negative_control_sg26 fails at its target OK"
else note "import_negative_control_sg26 fails elsewhere"; FAIL=1; fi
# SG-29 import control: importing only the SG-29 general modules exposes the general SG-29 core but no
# SG-29 control target/proof, no SG-28 control, no old-smooth causal/normal/exp/flow/HP module
run import_control_sg29 0 lake env lean -DautoImplicit=false audit/SG29ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg29.log" || { note "SG-29 import control PASS line missing"; FAIL=1; }
run import_negative_control_sg29 1 lake env lean -DautoImplicit=false audit/SG29ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg29.log")" = 1 ] && grep -qE 'error[(]lean[.]unknownIdentifier[)]: Unknown (identifier|constant) .*ControlSHTLSplice' "$L/import_negative_control_sg29.log"; then
  note "import_negative_control_sg29 fails at its target OK"
else note "import_negative_control_sg29 fails elsewhere"; FAIL=1; fi
# SG-28 import control (regression; SG-29R closeout: omitted by all three SG-29 runs): importing only Geometry.SG28Root exposes the general SG-28 core but no SG-28 control target/proof, no SG-27 control, no old-smooth causal/normal/exp/flow/HP module
run import_control_sg28 0 lake env lean -DautoImplicit=false audit/SG28ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg28.log" || { note "SG-28 import control PASS line missing"; FAIL=1; }
run import_negative_control_sg28 1 lake env lean -DautoImplicit=false audit/SG28ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg28.log")" = 1 ] && grep -qE 'error[(]lean[.]unknownIdentifier[)]: Unknown (identifier|constant) .*ControlSHNullCorner' "$L/import_negative_control_sg28.log"; then
  note "import_negative_control_sg28 fails at its target OK"
else note "import_negative_control_sg28 fails elsewhere"; FAIL=1; fi
# SG-27 import control (regression): importing only Geometry.C2CausalMain exposes but no control-proof/old-smooth-causal/normal/exp/flow/HP module (C1/input-definition modules disclosed)
run import_control_sg27 0 lake env lean -DautoImplicit=false audit/SG27ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg27.log" || { note "SG-27 import control PASS line missing"; FAIL=1; }
run import_negative_control_sg27 1 lake env lean -DautoImplicit=false audit/SG27ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg27.log")" = 1 ] && grep -qE 'error[(]lean[.]unknownIdentifier[)]: Unknown (identifier|constant) .*controlHalfCorner' "$L/import_negative_control_sg27.log"; then
  note "import_negative_control_sg27 fails at its target OK"
else note "import_negative_control_sg27 fails elsewhere"; FAIL=1; fi
# SG-23 import control (regression): importing only Geometry.C2RadialTime exposes the general SG-23 core but no control-proof/bridge/flow/exp/HP module
run import_control_sg23 0 lake env lean -DautoImplicit=false audit/SG23ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg23.log" || { note "SG-23 import control PASS line missing"; FAIL=1; }
run import_negative_control_sg23 1 lake env lean -DautoImplicit=false audit/SG23ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg23.log")" = 1 ] && grep -qE 'error[(]lean[.]unknownIdentifier[)]: Unknown (identifier|constant) .*control_planeWave' "$L/import_negative_control_sg23.log"; then
  note "import_negative_control_sg23 fails at its target OK"
else note "import_negative_control_sg23 fails elsewhere"; FAIL=1; fi
run import_control_sg22 0 lake env lean -DautoImplicit=false audit/SG22ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg22.log" || { note "SG-22 import control PASS line missing"; FAIL=1; }
run import_negative_control_sg22 1 lake env lean -DautoImplicit=false audit/SG22ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg22.log")" = 1 ] && grep -qE 'error[(]lean[.]unknownIdentifier[)]: Unknown (identifier|constant) .*TwoChart[.]control_compactT' "$L/import_negative_control_sg22.log"; then
  note "import_negative_control_sg22 fails at its target OK"
else note "import_negative_control_sg22 fails elsewhere"; FAIL=1; fi
# SG-21 import control (regression): importing only Geometry.C2PhaseMain exposes the general SG-21 core but no control/target/bridge/flow/exp/HP module
run import_control_sg21 0 lake env lean -DautoImplicit=false audit/SG21ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg21.log" || { note "SG-21 import control PASS line missing"; FAIL=1; }
run import_negative_control_sg21 1 lake env lean -DautoImplicit=false audit/SG21ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg21.log")" = 1 ] && grep -qE 'error[(]lean[.]unknownIdentifier[)]: Unknown (identifier|constant) .*TwoChart[.]control_velocity' "$L/import_negative_control_sg21.log"; then
  note "import_negative_control_sg21 fails at its target OK"
else note "import_negative_control_sg21 fails elsewhere"; FAIL=1; fi
run import_control_sg20 0 lake env lean -DautoImplicit=false audit/SG20ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg20.log" || { note "SG-20 import control PASS line missing"; FAIL=1; }
run import_negative_control_sg20 1 lake env lean -DautoImplicit=false audit/SG20ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg20.log")" = 1 ] && grep -qE 'error[(]lean[.]unknownIdentifier[)]: Unknown (identifier|constant) .*LorentzSpacetime[.]toC2_alongBridge' "$L/import_negative_control_sg20.log"; then
  note "import_negative_control_sg20 fails at its target OK"
else note "import_negative_control_sg20 fails elsewhere"; FAIL=1; fi
run import_control_sg19 0 lake env lean -DautoImplicit=false audit/SG19ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg19.log" || { note "SG-19 import control PASS line missing"; FAIL=1; }
run import_negative_control_sg19 1 lake env lean -DautoImplicit=false audit/SG19ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg19.log")" = 1 ] && grep -qE 'error[(]lean[.]unknownIdentifier[)]: Unknown (identifier|constant) .*LorentzSpacetime[.]toC2' "$L/import_negative_control_sg19.log"; then
  note "import_negative_control_sg19 fails at its target OK"
else note "import_negative_control_sg19 fails elsewhere"; FAIL=1; fi
run import_control_sg18 0 lake env lean -DautoImplicit=false audit/SG18ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg18.log" || { note "SG-18 import control PASS line missing"; FAIL=1; }
run import_negative_control_sg18 1 lake env lean -DautoImplicit=false audit/SG18ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg18.log")" = 1 ] && grep -qE 'error[(]lean[.]unknownIdentifier[)]: Unknown (identifier|constant) .*ChartMap[.]toC3' "$L/import_negative_control_sg18.log"; then
  note "import_negative_control_sg18 fails at its target OK"
else note "import_negative_control_sg18 fails elsewhere"; FAIL=1; fi
run import_control_sg17 0 lake env lean -DautoImplicit=false audit/SG17ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg17.log" || { note "SG-17 import control PASS line missing"; FAIL=1; }
run import_negative_control_sg17 1 lake env lean -DautoImplicit=false audit/SG17ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg17.log")" = 1 ] && grep -qE 'error[(]lean[.]unknownIdentifier[)]: Unknown (identifier|constant) .*isGeodesic_toC2_iff' "$L/import_negative_control_sg17.log"; then
  note "import_negative_control_sg17 fails at its target OK"
else note "import_negative_control_sg17 fails elsewhere"; FAIL=1; fi
run import_control_sg16 0 lake env lean -DautoImplicit=false audit/SG16ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg16.log" || { note "SG-16 import control PASS line missing"; FAIL=1; }
run import_negative_control_sg16 1 lake env lean -DautoImplicit=false audit/SG16ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg16.log")" = 1 ] && grep -qE 'error[(]lean[.]unknownIdentifier[)]: Unknown (identifier|constant) .*new_iff_ricci_integrals' "$L/import_negative_control_sg16.log"; then
  note "import_negative_control_sg16 fails at its target OK"
else note "import_negative_control_sg16 fails elsewhere"; FAIL=1; fi
run import_control_sg15 0 lake env lean -DautoImplicit=false audit/SG15ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg15.log" || { note "SG-15 import control PASS line missing"; FAIL=1; }
run import_negative_control_sg15 1 lake env lean -DautoImplicit=false audit/SG15ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg15.log")" = 1 ] && grep -qE 'error[(]lean[.]unknownIdentifier[)]: Unknown (identifier|constant) .*hawking_penrose_matterSEC' "$L/import_negative_control_sg15.log"; then
  note "import_negative_control_sg15 fails at its target OK"
else note "import_negative_control_sg15 fails elsewhere"; FAIL=1; fi
run import_control_sg14 0 lake env lean -DautoImplicit=false audit/SG14ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg14.log" || { note "SG-14 import control PASS line missing"; FAIL=1; }
run import_negative_control_sg14 1 lake env lean -DautoImplicit=false audit/SG14ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg14.log")" = 1 ] && grep -qE 'error[(]lean[.]unknownIdentifier[)]: Unknown (identifier|constant) .*CosmicFlrw[.]exp_not_TPA' "$L/import_negative_control_sg14.log"; then
  note "import_negative_control_sg14 fails at its target OK"
else note "import_negative_control_sg14 fails elsewhere"; FAIL=1; fi
run import_control_sg13 0 lake env lean -DautoImplicit=false audit/SG13ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg13.log" || { note "SG-13 import control PASS line missing"; FAIL=1; }
run import_negative_control_sg13 1 lake env lean -DautoImplicit=false audit/SG13ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg13.log")" = 1 ] && grep -qE 'error[(]lean[.]unknownIdentifier[)]: Unknown (identifier|constant) .*Flrw[.]hpTrappingCondition' "$L/import_negative_control_sg13.log"; then
  note "import_negative_control_sg13 fails at its target OK"
else note "import_negative_control_sg13 fails elsewhere"; FAIL=1; fi
run import_control_sg12 0 lake env lean -DautoImplicit=false audit/SG12ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg12.log" || { note "SG-12 import control PASS line missing"; FAIL=1; }
run import_negative_control_sg12 1 lake env lean -DautoImplicit=false audit/SG12ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg12.log")" = 1 ] && grep -qE 'error[(]lean[.]unknownIdentifier[)]: Unknown (identifier|constant) .*pw_isReconvergingDir_via_area' "$L/import_negative_control_sg12.log"; then
  note "import_negative_control_sg12 fails at its target OK"
else note "import_negative_control_sg12 fails elsewhere"; FAIL=1; fi
run import_control_sg11r 0 lake env lean -DautoImplicit=false audit/SG11RImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg11r.log" || { note "SG-11R import control PASS line missing"; FAIL=1; }
run import_negative_control_sg11r 1 lake env lean -DautoImplicit=false audit/SG11RImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg11r.log")" = 1 ] && grep -qE 'error[(]lean[.]unknownIdentifier[)]: Unknown (identifier|constant) .*phiU_scalarStress_conjugate' "$L/import_negative_control_sg11r.log"; then
  note "import_negative_control_sg11r fails at its target OK"
else note "import_negative_control_sg11r fails elsewhere"; FAIL=1; fi
run import_control_sg11 0 lake env lean -DautoImplicit=false audit/SG11ImportControl.lean
grep -q '^SG-IMPORT PASS' "$L/import_control_sg11.log" || { note "SG-11 import control PASS line missing"; FAIL=1; }
run import_negative_control_sg11 1 lake env lean -DautoImplicit=false audit/SG11ImportNegative.lean
if [ "$(grep -c -E '(^|: )error' "$L/import_negative_control_sg11.log")" = 1 ] && grep -qE 'error[(]lean[.]unknownIdentifier[)]: Unknown (identifier|constant) .*hawking_penrose_scalar' "$L/import_negative_control_sg11.log"; then
  note "import_negative_control_sg11 fails at its target OK"
else note "import_negative_control_sg11 fails elsewhere"; FAIL=1; fi
run identity_git_negative_control 0 python3 -I scripts/sg31_identity.py --git-negative-control
grep -q '^GIT-NEGATIVE-CONTROL VERDICT: PASS' "$L/identity_git_negative_control.log" || { note "identity git failure-closed negative control missing"; FAIL=1; }
run chain_noConfusion 0 lake env lean -DautoImplicit=false audit/SG04ChainNoConfusion.lean
if grep -q '⋯' "$L/chain_noConfusion.log"; then note "elision left in Chain.noConfusion print"; FAIL=1; else note "chain_noConfusion no elision OK"; fi
run autoImplicit_negative_control 1 lake env lean SingularityLab/Env/AutoImplicitOff.lean
if [ "$(grep -c -E '(^|: )error' "$L/autoImplicit_negative_control.log")" = 2 ] \
   && grep -q '^SingularityLab/Env/AutoImplicitOff.lean:13:0: error: SingularityLab must be built with autoImplicit = false' "$L/autoImplicit_negative_control.log" \
   && grep -q '^SingularityLab/Env/AutoImplicitOff.lean:26:0: error: .*Docstring on `#guard_msgs` does not match generated message' "$L/autoImplicit_negative_control.log"; then
  note "autoImplicit_negative_control fails at its target OK"
else note "autoImplicit_negative_control fails elsewhere"; FAIL=1; fi
run expected_failure_generic 1 lake env lean -DautoImplicit=false audit/SG04ExpectedFailure.lean
if [ "$(grep -c -E '(^|: )error' "$L/expected_failure_generic.log")" = 1 ] && grep -q '⊢ minkowskiSpacetime.CausalGeneric' "$L/expected_failure_generic.log"; then
  note "expected_failure_generic fails at its target OK"
else note "expected_failure_generic fails elsewhere"; FAIL=1; fi
run forbidden_scan 0 python3 -I scripts/lean_source_scan.py SingularityLab.lean $(find SingularityLab audit -name '*.lean' | sort)
sha256sum $SRC > "$L/sources_post.sha256" || FAIL=1
HEAD_POST="$(git rev-parse HEAD)"
if [ "$HEAD_POST" = "$V" ]; then note "head_frozen HEAD == V at start and end ($V)"; else note "HEAD CHANGED DURING RUN: $HEAD_PRE -> $HEAD_POST (V $V)"; FAIL=1; fi
if cmp -s "$L/sources_pre.sha256" "$L/sources_post.sha256"; then
  echo "sources unchanged during run" > "$L/SOURCE_IDENTITY.txt"
else
  echo "SOURCES CHANGED DURING RUN" > "$L/SOURCE_IDENTITY.txt"; FAIL=1
fi
find .lake/build/lib -name '*.olean' -path '*SingularityLab*' -exec sha256sum {} + | sort -k2 > "$L/oleans.sha256"
date -Is > "$L/FINISHED"
if [ "$FAIL" = 0 ]; then echo "RUN VERDICT: PASS" > "$L/VERDICT.txt"; else echo "RUN VERDICT: FAIL" > "$L/VERDICT.txt"; fi
# --- structural postcheck: read-only, on the CLOSED run, report written outside it ----------------
STRUCT=0
python3 -I scripts/sg08r_integrity.py . "$L" --report "logs/$TAG.integrity.json" \
  > "$L/STRUCTURE_CHECK.txt" 2>&1 || STRUCT=$?
{
  echo "run_verdict=$(cat "$L/VERDICT.txt")"
  echo "structure_check_exit=$STRUCT"
  echo "structure_check_report=logs/$TAG.integrity.json"
  if [ "$FAIL" = 0 ] && [ "$STRUCT" = 0 ]; then
    echo "FINAL VERDICT: PASS (steps + structure)"
  else
    echo "FINAL VERDICT: FAIL (steps rc=$FAIL, structure rc=$STRUCT)"
  fi
} > "$L/FINAL_VERDICT.txt"
cat "$L/FINAL_VERDICT.txt"
if [ "$FAIL" != 0 ] || [ "$STRUCT" != 0 ]; then exit 1; fi
exit 0
