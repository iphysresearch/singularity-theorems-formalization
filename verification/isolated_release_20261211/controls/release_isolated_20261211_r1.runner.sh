#!/usr/bin/env bash
set -u
set -o pipefail
cd /home/disk/lean-work/Prove2Me-SingularityLab || exit 2
TAG=release_isolated_20261211_r1
FAIL=0
COMPLETE=0
unset LEAN_PATH LEAN_SRC_PATH
. scripts/sg08r_harness.sh
sg_lock_acquire "$TAG" || exit 3
L="$(sg_run_dir "$TAG")" || exit 4
SUPPORT=release/publish_20261211/tools/release_isolated_verify_support.py
ISO="$(pwd -P)/.lake/release-final-isolated-20261211_r1"
printf 'run_id=%s\nwrapper_pid=%s\nrelease_commit=71bfd054da07a745863f0e1afdb08415dc7d9966\nisolated=%s\n' "$SG08R_RUN_ID" "$$" "$ISO" > "$L/RUN_INFO.txt"
: > "$L/EXIT_CODES.txt"
: > "$L/STEP_MANIFEST.tsv"
: > "$L/ANNOTATIONS.txt"
date -Is > "$L/STARTED"
finish() {
 local main_rc="$?" integrity_rc=1
 trap - EXIT
 if [ "$main_rc" != 0 ]; then FAIL=1; fi
 date -Is > "$L/FINISHED"
 printf 'complete=%s\nfail=%s\n' "$COMPLETE" "$FAIL" > "$L/RUN_VERDICT.txt"
 if [ "$COMPLETE" = 1 ] && [ "$FAIL" = 0 ]; then
   python3 -I "$SUPPORT" integrity > "logs/$TAG.integrity.stdout.txt" 2>&1
   integrity_rc="$?"
 fi
 printf 'steps_fail=%s\ncomplete=%s\nintegrity_rc=%s\n' "$FAIL" "$COMPLETE" "$integrity_rc" > "$L/FINAL_VERDICT.txt"
 cat "$L/FINAL_VERDICT.txt"
 if [ "$FAIL" != 0 ] || [ "$COMPLETE" != 1 ] || [ "$integrity_rc" != 0 ]; then exit 1; fi
 exit 0
}
trap finish EXIT
run() {
 sg_step "$1" 0 "${@:2}"
 if [ "$FAIL" != 0 ]; then exit 1; fi
}
run source_binding_pre python3 -I "$SUPPORT" bind_pre
run toolchain_pre python3 -I "$SUPPORT" toolchain pre
run iso_clone python3 -I "$SUPPORT" clone
run iso_packages python3 -I "$SUPPORT" packages
run iso_binding_pre python3 -I "$SUPPORT" binding iso_sources_pre.sha256
run iso_nobuild_mathlib python3 -I "$SUPPORT" iso lake build --no-build Mathlib
run iso_cold_state python3 -I "$SUPPORT" cold
run iso_lake_build python3 -I "$SUPPORT" iso lake build SingularityLab
run iso_build_facts python3 -I "$SUPPORT" build_facts
run iso_lexical_scan python3 -I "$SUPPORT" iso python3 -I scripts/sg_abv_source_scan.py
run iso_extended_root_dependencies python3 -I "$SUPPORT" iso lake env lean -DautoImplicit=false audit/TidalExtendedRootDependencies.lean
run iso_extended_root_dependencies_facts python3 -I "$SUPPORT" root_dependencies_facts
run iso_global_audit python3 -I "$SUPPORT" iso lake env lean -DautoImplicit=false audit/SingularityLabAudit.lean
run iso_global_audit_facts python3 -I "$SUPPORT" global_audit_facts
run iso_inventory python3 -I "$SUPPORT" iso lake env lean -DautoImplicit=false --root="$ISO" "$ISO/tools/ExtractReleaseInventory.lean"
run iso_inventory_facts python3 -I "$SUPPORT" inventory_facts
run iso_leanchecker_fresh python3 -I "$SUPPORT" iso lake env leanchecker --fresh SingularityLab
run iso_tree_clean python3 -I "$SUPPORT" tree_clean
run source_binding_end python3 -I "$SUPPORT" source_end
run iso_binding_end python3 -I "$SUPPORT" binding iso_sources_end.sha256
run dependencies_end python3 -I "$SUPPORT" dependencies_end
run toolchain_end python3 -I "$SUPPORT" toolchain post
COMPLETE=1
exit 0
