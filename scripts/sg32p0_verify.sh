#!/usr/bin/env bash
# SG-32 P0 verification run (new file).  Bounded P0 run: it does not repeat the SG-31 whole-library
# formal audit (that evidence is reused: SG31-R sg31r_iso_run1 olean table + `leanchecker --fresh`
# over the whole SG-31 closure); instead it checks, in an isolated clone with no project build
# products, everything the P0 change adds: clean build of the library (322 modules), zero-warning
# elaboration of the two P0 modules, the binding check (12 targets closed by type ascription, bundle
# exactness, dependency binding, declaration/axiom table), per-module kernel replay of the P0
# modules in fresh processes, olean identity of every pre-existing module against SG31-R, and the
# positive/negative controls.  Mutex, run directory, step logs and closing sections follow SG-08R
# (scripts/sg08r_harness.sh, unchanged); the structure check is the P0 checker
# scripts/sg32p0_integrity.py (report outside the run directory).
#
# Usage: scripts/sg32p0_verify.sh <run-tag> <V (40 hex)>
set -u
cd "$(dirname "$0")/.."
TAG="${1:?run tag}"
V="${2:?verified commit (40 hex)}"
FAIL=0
case "$V" in
  [0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f]) ;;
  *) echo "sg32p0_verify: V must be an explicit 40-hex SHA, got '$V'" >&2; exit 5;;
esac
BASE=8acae19a49915030307544ce854389d554b4b00e      # SG31-R record commit (P0 start)
C1=dc6884891036364db2d8c96147cc62df0c80b599        # C1-P0 registration commit
REF_OLEANS=review/sg31r/runs/sg31r_iso_run1/oleans.sha256
ISO="/home/disk/lean-work/SingularityLab-SG32P0-isolated-$TAG"
HEAD_PRE="$(git rev-parse HEAD)"
if [ "$HEAD_PRE" != "$V" ]; then echo "sg32p0_verify: HEAD $HEAD_PRE != V $V; refusing to start" >&2; exit 5; fi
. scripts/sg08r_harness.sh
sg_lock_acquire "$TAG" || exit 3
L="$(sg_run_dir "$TAG")" || exit 4
run() { sg_step "$@"; }
S=scripts/sg32p0_steps.sh
XF=scripts/sg32p0_expect_fail.sh
SRC="lakefile.toml lake-manifest.json lean-toolchain SingularityLab.lean $(find SingularityLab -name '*.lean' | sort | tr '\n' ' ') audit/SG32P0Check.lean $(ls review/sg32p0/negctl/*.lean | tr '\n' ' ') CLAUDE.md scripts/sg08r_harness.sh scripts/lean_source_scan.py scripts/sg32p0_verify.sh scripts/sg32p0_steps.sh scripts/sg32p0_expect_fail.sh scripts/sg32p0_integrity.py $REF_OLEANS"
{
  printf 'invocation: '; printf '%q ' "$0" "$@"; echo
  echo "pwd=$(pwd -P)"
  echo "run_id=$SG08R_RUN_ID"
  echo "wrapper_pid=$$"
  echo "git_head=$(git rev-parse HEAD 2>&1)"
  echo "verified_commit_V=$V"
  echo "base_commit=$BASE"
  echo "c1_p0_commit=$C1"
  echo "isolated_dir=$ISO"
  echo "reference_oleans=$REF_OLEANS"
  echo "git_branch=$(git branch --show-current 2>&1)"
  echo "git_status_porcelain:"; git status --porcelain
  echo "script_sha256=$(sha256sum scripts/sg32p0_verify.sh scripts/sg32p0_steps.sh scripts/sg32p0_expect_fail.sh scripts/sg32p0_integrity.py scripts/sg08r_harness.sh | tr '\n' ' ')"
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
run lexical_scan 0 python3 -I scripts/lean_source_scan.py SingularityLab/Geometry/SG32P0Spec.lean SingularityLab/Geometry/SG32P0Ctl.lean audit/SG32P0Check.lean SingularityLab.lean
run raw_scan 0 $S raw_scan

# --- isolated clone: clean build, elaboration, binding check, kernel replay ------------------------
run iso_clone 0 $S iso_clone "$ISO" "$V"
run iso_packages 0 $S iso_packages "$ISO"
run iso_nobuild_mathlib 0 $S iso "$ISO" lake build --no-build Mathlib
run iso_lake_build 0 $S iso "$ISO" lake build SingularityLab
run iso_build_facts 0 $S build_facts "$L/iso_lake_build.log"
run iso_elab_spec 0 $S iso "$ISO" lake env lean -DautoImplicit=false SingularityLab/Geometry/SG32P0Spec.lean
run iso_elab_ctl 0 $S iso "$ISO" lake env lean -DautoImplicit=false SingularityLab/Geometry/SG32P0Ctl.lean
run iso_bind_check 0 $S iso "$ISO" lake env lean -DautoImplicit=false audit/SG32P0Check.lean
run iso_leanchecker_spec 0 $S iso "$ISO" lake env leanchecker SingularityLab.Geometry.SG32P0Spec
run iso_leanchecker_ctl 0 $S iso "$ISO" lake env leanchecker SingularityLab.Geometry.SG32P0Ctl
run iso_olean_identity 0 $S olean_identity "$ISO" "$REF_OLEANS"

# --- negative controls (each must fail, for the stated reason) -------------------------------------
run neg_wrong_theta 0 $XF "$L/negout_wrong_theta.txt" 'P0NegWrongTheta\.lean:[0-9]+:[0-9]+: [e]rror: unsolved goals' $S iso "$ISO" lake env lean -DautoImplicit=false review/sg32p0/negctl/P0NegWrongTheta.lean
run neg_early_reconverging 0 $XF "$L/negout_early_reconverging.txt" 'P0NegEarlyReconverging\.lean:11:4: [e]rror: Application type mismatch' $S iso "$ISO" lake env lean -DautoImplicit=false review/sg32p0/negctl/P0NegEarlyReconverging.lean
run neg_false_dep 0 $XF "$L/negout_false_dep.txt" 'SG32P0-NEGDEP false edge not reached' $S iso "$ISO" lake env lean -DautoImplicit=false review/sg32p0/negctl/P0NegFalseDep.lean
run neg_sorry_axiom 0 $XF "$L/negout_sorry_axiom.txt" 'SG32P0-NEGAX nonstandard axiom: \[sorryAx\]' $S iso "$ISO" lake env lean -DautoImplicit=false review/sg32p0/negctl/P0NegSorryAxiom.lean
run neg_kernel_build 0 $S negkernel_build "$ISO"
run neg_kernel_check 0 $XF "$L/negout_kernel_check.txt" "\(kernel\) declaration type mismatch, 'SG32P0Neg\.bad'" $S negkernel_check "$ISO"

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
python3 -I scripts/sg32p0_integrity.py . "$L" --report "logs/$TAG.integrity.json" \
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
