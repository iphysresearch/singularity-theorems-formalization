#!/usr/bin/env bash
# Final isolated validation. Invoke only after the G1/G2/G3 and D1/D2/D3 mathematics and
# independent review have actually passed. This script binds the tracked semantic
# receipt, but does not infer mathematical readiness from its prose.
# Usage: bash scripts/sg_tidal_extended_final_verify.sh TAG V40 READINESS_REPORT
# No old SG36 BASE/count/olean-identity is reused. No network or lake update.
set -u
set -o pipefail
cd "$(dirname "$0")/.." || exit 2
TAG="${1:?new exclusive run tag}"
V="${2:?explicit source commit, 40 lowercase hex}"
READY="${3:?tracked independent original-scope readiness report at V}"
[[ "$TAG" =~ ^[A-Za-z0-9][A-Za-z0-9_.-]*$ ]] || exit 5
[[ "$V" =~ ^[0-9a-f]{40}$ ]] || exit 5
PROJECT="$(pwd -P)"
[ "$#" = 3 ] || { echo "exactly three arguments required; isolated directory is fixed" >&2; exit 5; }
ISO="$PROJECT/.lake/tidal-extended-final-isolated-$TAG"
[ "$(realpath -e "$PROJECT/.lake")" = "$PROJECT/.lake" ] || { echo "project .lake must be a physical local directory" >&2; exit 5; }
SUPPORT=scripts/sg_tidal_extended_final_support.py
INTEGRITY=scripts/sg_tidal_extended_final_integrity.py
[ "$(git rev-parse HEAD)" = "$V" ] || { echo "HEAD is not V" >&2; exit 5; }
[ ! -e "$ISO" ] || { echo "isolated path already exists" >&2; exit 4; }
# New fixed consumer/validator names are installed, independently reviewed, and committed at V before invocation.
[ -f "$SUPPORT" ] && [ -f "$INTEGRITY" ] || exit 5
FAIL=0
COMPLETE=0
# Harness overrides are reserved for historical NON-Lean lock controls.
SG08R_LOCK_FILE=.lake/sg08r_verify.lock
SG08R_LOG_ROOT=logs
# Process-local import paths must come from the isolated Lake project.
unset LEAN_PATH LEAN_SRC_PATH
. scripts/sg08r_harness.sh
sg_lock_acquire "$TAG" || exit 3
L="$(sg_run_dir "$TAG")" || exit 4
export L
: > "$L/EXIT_CODES.txt"
: > "$L/STEP_MANIFEST.tsv"
: > "$L/ANNOTATIONS.txt"
date -Is > "$L/STARTED"
{
  printf 'run_id=%s\nwrapper_pid=%s\n' "$SG08R_RUN_ID" "$$"
  printf 'verified_commit_V=%s\ngit_head=%s\n' "$V" "$(git rev-parse HEAD)"
  printf 'project=%s\nisolated_dir=%s\nreadiness_report=%s\n' "$PROJECT" "$ISO" "$READY"
  printf 'invocation: '; printf '%q ' "$0" "$@"; echo
  printf 'mathematical_gate=invoking_root_has_accepted_G1_G2_G3_D1_D2_D3_math_and_independent_review\n'
} > "$L/RUN_INFO.txt"
# Always close even a failed prefix, keeping every real failure and output.
# No second Lean process is started by this trap or the structural checker.
finalize() {
  local main_rc="$?" structural_rc=0 final_rc=1
  trap - EXIT
  if [ "$main_rc" != 0 ]; then FAIL=1; fi
  python3 -I "$SUPPORT" snapshot "$PROJECT" "$V" "$L" sources_post.sha256 \
    > "$L/CLOSING_SOURCE_SNAPSHOT.txt" 2>&1 || FAIL=1
  if [ -d "$ISO/tree/.git" ]; then
    python3 -I "$SUPPORT" snapshot "$ISO/tree" "$V" "$L" iso_sources_post.sha256 \
      > "$L/CLOSING_ISO_SNAPSHOT.txt" 2>&1 || FAIL=1
  fi
  date -Is > "$L/FINISHED"
  printf 'main_rc=%s\nsteps_fail=%s\ncomplete_step_list=%s\n' \
    "$main_rc" "$FAIL" "$COMPLETE" > "$L/RUN_VERDICT.txt"
  # Both the read-only JSON report and its stdout are OUTSIDE the closed run.
  ( set -o noclobber
    python3 -I "$INTEGRITY" "$PROJECT" "$L" "logs/$TAG.integrity.json" \
      > "logs/$TAG.integrity.stdout.txt" 2>&1
  ) || structural_rc=$?
  if [ "$FAIL" = 0 ] && [ "$COMPLETE" = 1 ] && [ "$structural_rc" = 0 ]; then final_rc=0; fi
  printf 'steps_fail=%s\nstructure_check_exit=%s\nfinal_rc=%s\n' \
    "$FAIL" "$structural_rc" "$final_rc" > "$L/FINAL_VERDICT.txt"
  cat "$L/FINAL_VERDICT.txt"
  exit "$final_rc"
}
trap finalize EXIT
# Stop immediately after any bad prerequisite. In particular, a failed
# --no-build Mathlib gate MUST NOT be followed by a command that rebuilds it.
run() {
  sg_step "$1" 0 "${@:2}"
  if [ "$FAIL" != 0 ]; then exit 1; fi
}
iso() { python3 -I "$SUPPORT" iso "$ISO" "$@"; }
run source_binding_pre python3 -I "$SUPPORT" bind_pre "$PROJECT" "$V" "$L" "$READY"
run toolchain_pre python3 -I "$SUPPORT" toolchain pre "$PROJECT" "$L"
run lexical_scan python3 -I "$SUPPORT" lexical "$PROJECT"
run iso_clone python3 -I "$SUPPORT" clone "$PROJECT" "$ISO" "$V"
run iso_packages python3 -I "$SUPPORT" packages "$PROJECT" "$ISO" "$L"
run iso_binding_pre python3 -I "$SUPPORT" assert_binding "$ISO/tree" "$V" "$L" iso_sources_pre.sha256
run iso_nobuild_mathlib python3 -I "$SUPPORT" iso "$ISO" lake build --no-build Mathlib
run iso_cold_state python3 -I "$SUPPORT" cold "$ISO"
run iso_lake_build python3 -I "$SUPPORT" iso "$ISO" lake build SingularityLab
run iso_build_facts python3 -I "$SUPPORT" build_facts "$ISO" "$L"
run iso_primary_check python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/C2HP1970PrimaryCheck.lean
run iso_primary_dependencies python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/C2HP1970PrimaryDependencyCheck.lean
run iso_a3_repair python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/C2A3RepairCheck.lean
run iso_goal_witness python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/P07PlusGoalWitnessCheck.lean
run iso_bounce_goal python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/BounceWindowGoalCheck.lean
run iso_tidal_consumer python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/TidalFinalGoalCheck.lean
run iso_tidal_dependencies python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/TidalFinalDependencies.lean
run iso_borde_consumer python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/Borde1987Check.lean
run iso_homothety_consumer python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/HomothetyFamilyCheck.lean
run iso_homothety_dependencies python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/HomothetyDependencies.lean
run iso_normal_consumer python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/NormalRayCheck.lean
run iso_normal_dependencies python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/NormalRayDependencies.lean
run iso_kr_cauchy_consumer python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/KRCauchyCheck.lean
run iso_kr_cauchy_dependencies python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/KRCauchyDependencies.lean
run iso_normal_literature_consumer python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/NormalLiteratureCheck.lean
run iso_normal_literature_dependencies python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/NormalLiteratureDependencies.lean
run iso_he_envelope_consumer python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/HEEnvelopeCheck.lean
run iso_he_envelope_dependencies python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/HEEnvelopeDependencies.lean
run iso_extended_root_dependencies python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/TidalExtendedRootDependencies.lean
run iso_extended_root_dependencies_facts python3 -I "$SUPPORT" root_dependencies_facts "$ISO" "$L"
run iso_global_audit python3 -I "$SUPPORT" iso "$ISO" lake env lean -DautoImplicit=false audit/SingularityLabAudit.lean
run iso_global_audit_facts python3 -I "$SUPPORT" global_audit_facts "$L"
# These immutable historical NEGATIVE fixtures are bound at V and remain outside
# the production source scan. Each wrapper returns 0 ONLY after a real nonzero
# command exit, the exact mathematical/audit/kernel failure reason, and no
# infrastructure failure. Full raw stdout/stderr and JSON are retained.
run neg_null_chord python3 -I "$SUPPORT" negative null_chord "$ISO" "$L"
run neg_weighted python3 -I "$SUPPORT" negative weighted "$ISO" "$L"
run neg_false_dep python3 -I "$SUPPORT" negative false_dep "$ISO" "$L"
run neg_sorry_axiom python3 -I "$SUPPORT" negative sorry_axiom "$ISO" "$L"
run neg_kernel_build python3 -I "$SUPPORT" negkernel_build "$ISO"
run neg_kernel_check python3 -I "$SUPPORT" negative kernel_check "$ISO" "$L"
# This is the actual fresh replay of the ENTIRE imported root closure,
# including the locked Mathlib dependencies. There is no module shortcut.
run iso_leanchecker_fresh python3 -I "$SUPPORT" iso "$ISO" lake env leanchecker --fresh SingularityLab
run iso_tree_clean python3 -I "$SUPPORT" tree_clean "$ISO" "$V"
run source_binding_end python3 -I "$SUPPORT" assert_binding "$PROJECT" "$V" "$L" sources_end.sha256
run iso_binding_end python3 -I "$SUPPORT" assert_binding "$ISO/tree" "$V" "$L" iso_sources_end.sha256
run dependencies_end python3 -I "$SUPPORT" dependencies_end "$PROJECT" "$ISO" "$L"
run toolchain_end python3 -I "$SUPPORT" toolchain post "$PROJECT" "$L"
COMPLETE=1
exit 0
