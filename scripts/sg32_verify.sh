#!/usr/bin/env bash
# SG-32 main-line verification run (new file, derived from scripts/sg32p0_verify.sh).  In an isolated
# clone with no project build products it checks everything the SG-32 main line adds: clean build of
# the library (325 modules), zero-warning elaboration of the three SG-32 modules, the binding check
# (C1 targets closed by type ascription, definitional binding, dependency binding, declaration/axiom
# table), per-module kernel replay of the SG-32 modules, olean identity of every pre-existing module
# against the SG32-P0 run sg32p0_run1, the negative controls, and a fresh kernel replay of the WHOLE
# closure of the new root (`leanchecker --fresh SingularityLab`, which contains the SG32-P0 and
# SG-32 modules; Mathlib included).  Mutex, run directory, step logs and closing sections follow
# SG-08R (scripts/sg08r_harness.sh, unchanged); the structure check is scripts/sg32_integrity.py
# (report outside the run directory).
#
# Usage: scripts/sg32_verify.sh <run-tag> <V (40 hex)>
set -u
cd "$(dirname "$0")/.."
TAG="${1:?run tag}"
V="${2:?verified commit (40 hex)}"
FAIL=0
case "$V" in
  [0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f]) ;;
  *) echo "sg32_verify: V must be an explicit 40-hex SHA, got '$V'" >&2; exit 5;;
esac
BASE=0958696c09dcc6a4d887508b20f5a47bd9c657c0      # SG32-P0 N record commit (main-line start)
C1=1825724644619962c070aa80e5fcdc4e819247b1        # SG32 C1 registration commit
REF_OLEANS=logs/sg32p0_run1/oleans.sha256
ISO="/home/disk/lean-work/SingularityLab-SG32-isolated-$TAG"
HEAD_PRE="$(git rev-parse HEAD)"
if [ "$HEAD_PRE" != "$V" ]; then echo "sg32_verify: HEAD $HEAD_PRE != V $V; refusing to start" >&2; exit 5; fi
. scripts/sg08r_harness.sh
sg_lock_acquire "$TAG" || exit 3
L="$(sg_run_dir "$TAG")" || exit 4
run() { sg_step "$@"; }
S=scripts/sg32_steps.sh
XF=scripts/sg32_expect_fail.sh
SRC="lakefile.toml lake-manifest.json lean-toolchain SingularityLab.lean $(find SingularityLab -name '*.lean' | sort | tr '\n' ' ') audit/SG32Check.lean $(ls review/sg32/negctl/*.lean | tr '\n' ' ') CLAUDE.md scripts/sg08r_harness.sh scripts/lean_source_scan.py scripts/sg32_verify.sh scripts/sg32_steps.sh scripts/sg32_expect_fail.sh scripts/sg32_integrity.py $REF_OLEANS"
{
  printf 'invocation: '; printf '%q ' "$0" "$@"; echo
  echo "pwd=$(pwd -P)"
  echo "run_id=$SG08R_RUN_ID"
  echo "wrapper_pid=$$"
  echo "git_head=$(git rev-parse HEAD 2>&1)"
  echo "verified_commit_V=$V"
  echo "base_commit=$BASE"
  echo "c1_commit=$C1"
  echo "isolated_dir=$ISO"
  echo "reference_oleans=$REF_OLEANS"
  echo "git_branch=$(git branch --show-current 2>&1)"
  echo "git_status_porcelain:"; git status --porcelain
  echo "script_sha256=$(sha256sum scripts/sg32_verify.sh scripts/sg32_steps.sh scripts/sg32_expect_fail.sh scripts/sg32_integrity.py scripts/sg08r_harness.sh | tr '\n' ' ')"
} > "$L/RUN_INFO.txt" 2>&1
: > "$L/EXIT_CODES.txt"; : > "$L/STEP_MANIFEST.tsv"; : > "$L/ANNOTATIONS.txt"
date -Is > "$L/STARTED"
sha256sum $SRC > "$L/sources_pre.sha256" || FAIL=1
{ lean --version; lake --version; } > "$L/versions.txt" 2>&1 || FAIL=1

# --- project-side identity and scope -------------------------------------------------------------
run head_is_v 0 $S head_is_v "$V"
run c1_unchanged 0 $S c1_unchanged "$C1" "$V"
run lean_scope 0 $S lean_scope "$BASE" "$V"
run source_binding 0 $S source_binding "$V"
run lexical_scan 0 python3 -I scripts/lean_source_scan.py SingularityLab/Geometry/SG32Spec.lean SingularityLab/Geometry/SG32Bridge.lean SingularityLab/Geometry/SG32Ctl.lean audit/SG32Check.lean SingularityLab.lean
run raw_scan 0 $S raw_scan

# --- isolated clone: clean build, elaboration, binding check, kernel replay ------------------------
run iso_clone 0 $S iso_clone "$ISO" "$V"
run iso_packages 0 $S iso_packages "$ISO"
run iso_nobuild_mathlib 0 $S iso "$ISO" lake build --no-build Mathlib
run iso_lake_build 0 $S iso "$ISO" lake build SingularityLab
run iso_build_facts 0 $S build_facts "$L/iso_lake_build.log"
run iso_elab_spec 0 $S iso "$ISO" lake env lean -DautoImplicit=false SingularityLab/Geometry/SG32Spec.lean
run iso_elab_bridge 0 $S iso "$ISO" lake env lean -DautoImplicit=false SingularityLab/Geometry/SG32Bridge.lean
run iso_elab_ctl 0 $S iso "$ISO" lake env lean -DautoImplicit=false SingularityLab/Geometry/SG32Ctl.lean
run iso_bind_check 0 $S iso "$ISO" lake env lean -DautoImplicit=false audit/SG32Check.lean
run iso_leanchecker_spec 0 $S iso "$ISO" lake env leanchecker SingularityLab.Geometry.SG32Spec
run iso_leanchecker_bridge 0 $S iso "$ISO" lake env leanchecker SingularityLab.Geometry.SG32Bridge
run iso_leanchecker_ctl 0 $S iso "$ISO" lake env leanchecker SingularityLab.Geometry.SG32Ctl
run iso_olean_identity 0 $S olean_identity "$ISO" "$REF_OLEANS"

# --- negative controls (each must fail, for the stated reason) -------------------------------------
run neg_wrong_sign 0 $XF "$L/negout_wrong_sign.txt" 'SG32NegWrongSign\.lean:7:55: [e]rror: unsolved goals' $S iso "$ISO" lake env lean -DautoImplicit=false review/sg32/negctl/SG32NegWrongSign.lean
run neg_early_focal 0 $XF "$L/negout_early_focal.txt" 'SG32NegEarlyFocal\.lean:8:25: [e]rror: unsolved goals' $S iso "$ISO" lake env lean -DautoImplicit=false review/sg32/negctl/SG32NegEarlyFocal.lean
run neg_false_dep 0 $XF "$L/negout_false_dep.txt" 'SG32-NEGDEP false edge not reached' $S iso "$ISO" lake env lean -DautoImplicit=false review/sg32/negctl/SG32NegFalseDep.lean
run neg_sorry_axiom 0 $XF "$L/negout_sorry_axiom.txt" 'SG32-NEGAX nonstandard axiom: \[sorryAx\]' $S iso "$ISO" lake env lean -DautoImplicit=false review/sg32/negctl/SG32NegSorryAxiom.lean
run neg_kernel_build 0 $S negkernel_build "$ISO"
run neg_kernel_check 0 $XF "$L/negout_kernel_check.txt" "\(kernel\) declaration type mismatch, 'SG32Neg\.bad'" $S negkernel_check "$ISO"

# --- fresh kernel replay of the whole closure of the NEW root (SG32-P0 + SG-32 modules, Mathlib) ---
run iso_leanchecker_fresh 0 $S iso "$ISO" lake env leanchecker --fresh SingularityLab

# --- closing identity ------------------------------------------------------------------------------
run iso_tree_clean 0 $S iso_tree_clean "$ISO" "$V"
run head_end 0 $S head_is_v "$V"

sha256sum $SRC > "$L/sources_post.sha256" || FAIL=1
if cmp -s "$L/sources_pre.sha256" "$L/sources_post.sha256"; then
  echo "SOURCES UNCHANGED DURING RUN" > "$L/SOURCE_IDENTITY.txt"
else
  echo "SOURCES CHANGED DURING RUN" > "$L/SOURCE_IDENTITY.txt"; FAIL=1
fi
cp "$ISO/oleans.sha256" "$L/oleans.sha256" 2>/dev/null || FAIL=1
date -Is > "$L/FINISHED"
if [ "$FAIL" = 0 ]; then echo "RUN VERDICT: PASS" > "$L/VERDICT.txt"; else echo "RUN VERDICT: FAIL" > "$L/VERDICT.txt"; fi
# --- structural postcheck: read-only, on the CLOSED run, report written outside it ----------------
STRUCT=0
python3 -I scripts/sg32_integrity.py . "$L" --report "logs/$TAG.integrity.json" \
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
