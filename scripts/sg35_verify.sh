#!/usr/bin/env bash
# SG-35 verification run (new file, derived from scripts/sg34_verify.sh).  In an isolated clone with
# no project build products it checks everything SG-35 adds: clean build of the library (339
# modules), zero-warning elaboration of the six SG-35 modules, the binding check (C1 targets closed
# by type ascription, definitional and same-object binding, dependency and independence binding,
# declaration/axiom table with the four listed helper definitions), per-module kernel replay of the
# SG-35 modules, olean identity of every pre-existing module against the SG34 run sg34_run1, the
# negative controls, and a fresh kernel replay of the WHOLE closure of the new root
# (`leanchecker --fresh SingularityLab`, which contains the SG-35 modules; Mathlib included).
# Mutex, run directory, step logs and closing sections follow SG-08R (scripts/sg08r_harness.sh,
# unchanged); the structure check is scripts/sg35_integrity.py (report outside the run directory).
# Run from the SG-35 worktree (.claude/worktrees/sg35-q2a); the isolated clone is taken from it.
#
# Usage: scripts/sg35_verify.sh <run-tag> <V (40 hex)>
set -u
cd "$(dirname "$0")/.."
TAG="${1:?run tag}"
V="${2:?verified commit (40 hex)}"
FAIL=0
case "$V" in
  [0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f]) ;;
  *) echo "sg35_verify: V must be an explicit 40-hex SHA, got '$V'" >&2; exit 5;;
esac
BASE=282fac33f677ffe31c4c7ad8eddaf3e9807518ff      # SG34 N record commit (final SG34; SG35 start)
C1=324ca6289292acb552b7e161ff62bdbc2ad44192        # SG35 C1 registration commit
REF_OLEANS=logs/sg34_run1/oleans.sha256
ISO="/home/disk/lean-work/SingularityLab-SG35-isolated-$TAG"
HEAD_PRE="$(git rev-parse HEAD)"
if [ "$HEAD_PRE" != "$V" ]; then echo "sg35_verify: HEAD $HEAD_PRE != V $V; refusing to start" >&2; exit 5; fi
. scripts/sg08r_harness.sh
sg_lock_acquire "$TAG" || exit 3
L="$(sg_run_dir "$TAG")" || exit 4
run() { sg_step "$@"; }
S=scripts/sg35_steps.sh
XF=scripts/sg35_expect_fail.sh
SRC="lakefile.toml lake-manifest.json lean-toolchain SingularityLab.lean $(find SingularityLab -name '*.lean' | sort | tr '\n' ' ') audit/SG35Check.lean $(ls review/sg35/negctl/*.lean | tr '\n' ' ') CLAUDE.md scripts/sg08r_harness.sh scripts/lean_source_scan.py scripts/sg35_verify.sh scripts/sg35_steps.sh scripts/sg35_expect_fail.sh scripts/sg35_integrity.py $REF_OLEANS"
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
  echo "script_sha256=$(sha256sum scripts/sg35_verify.sh scripts/sg35_steps.sh scripts/sg35_expect_fail.sh scripts/sg35_integrity.py scripts/sg08r_harness.sh | tr '\n' ' ')"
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
run lexical_scan 0 python3 -I scripts/lean_source_scan.py SingularityLab/Geometry/SG35Spec.lean SingularityLab/Geometry/SG35Chart.lean SingularityLab/Geometry/SG35Head.lean SingularityLab/Geometry/SG35Bridge.lean SingularityLab/Geometry/SG35Ctl.lean SingularityLab/Geometry/SG35CtlConsumer.lean audit/SG35Check.lean SingularityLab.lean
run raw_scan 0 $S raw_scan

# --- isolated clone: clean build, elaboration, binding check, kernel replay ------------------------
run iso_clone 0 $S iso_clone "$ISO" "$V"
run iso_packages 0 $S iso_packages "$ISO"
run iso_nobuild_mathlib 0 $S iso "$ISO" lake build --no-build Mathlib
run iso_lake_build 0 $S iso "$ISO" lake build SingularityLab
run iso_build_facts 0 $S build_facts "$L/iso_lake_build.log"
run iso_elab_spec 0 $S iso "$ISO" lake env lean -DautoImplicit=false SingularityLab/Geometry/SG35Spec.lean
run iso_elab_chart 0 $S iso "$ISO" lake env lean -DautoImplicit=false SingularityLab/Geometry/SG35Chart.lean
run iso_elab_head 0 $S iso "$ISO" lake env lean -DautoImplicit=false SingularityLab/Geometry/SG35Head.lean
run iso_elab_bridge 0 $S iso "$ISO" lake env lean -DautoImplicit=false SingularityLab/Geometry/SG35Bridge.lean
run iso_elab_ctl 0 $S iso "$ISO" lake env lean -DautoImplicit=false SingularityLab/Geometry/SG35Ctl.lean
run iso_elab_consumer 0 $S iso "$ISO" lake env lean -DautoImplicit=false SingularityLab/Geometry/SG35CtlConsumer.lean
run iso_bind_check 0 $S iso "$ISO" lake env lean -DautoImplicit=false audit/SG35Check.lean
run iso_leanchecker_spec 0 $S iso "$ISO" lake env leanchecker SingularityLab.Geometry.SG35Spec
run iso_leanchecker_chart 0 $S iso "$ISO" lake env leanchecker SingularityLab.Geometry.SG35Chart
run iso_leanchecker_head 0 $S iso "$ISO" lake env leanchecker SingularityLab.Geometry.SG35Head
run iso_leanchecker_bridge 0 $S iso "$ISO" lake env leanchecker SingularityLab.Geometry.SG35Bridge
run iso_leanchecker_ctl 0 $S iso "$ISO" lake env leanchecker SingularityLab.Geometry.SG35Ctl
run iso_leanchecker_consumer 0 $S iso "$ISO" lake env leanchecker SingularityLab.Geometry.SG35CtlConsumer
run iso_olean_identity 0 $S olean_identity "$ISO" "$REF_OLEANS"

# --- negative controls (each must fail, for the stated reason) -------------------------------------
run neg_boundary_sign 0 $XF "$L/negout_boundary_sign.txt" 'SG35NegBoundarySign\.lean:11:49: [e]rror: unsolved goals' $S iso "$ISO" lake env lean -DautoImplicit=false review/sg35/negctl/SG35NegBoundarySign.lean
run neg_normalization 0 $XF "$L/negout_normalization.txt" 'SG35NegNormalization\.lean:10:53: [e]rror: unsolved goals' $S iso "$ISO" lake env lean -DautoImplicit=false review/sg35/negctl/SG35NegNormalization.lean
run neg_endpoint 0 $XF "$L/negout_endpoint.txt" 'SG35NegEndpoint\.lean:8:38: [e]rror: unsolved goals' $S iso "$ISO" lake env lean -DautoImplicit=false review/sg35/negctl/SG35NegEndpoint.lean
run neg_junction 0 $XF "$L/negout_junction.txt" 'SG35NegJunction\.lean:9:70: [e]rror: unsolved goals' $S iso "$ISO" lake env lean -DautoImplicit=false review/sg35/negctl/SG35NegJunction.lean
run neg_false_dep 0 $XF "$L/negout_false_dep.txt" 'SG35-NEGDEP false edge not reached' $S iso "$ISO" lake env lean -DautoImplicit=false review/sg35/negctl/SG35NegFalseDep.lean
run neg_sorry_axiom 0 $XF "$L/negout_sorry_axiom.txt" 'SG35-NEGAX nonstandard axiom: \[sorryAx\]' $S iso "$ISO" lake env lean -DautoImplicit=false review/sg35/negctl/SG35NegSorryAxiom.lean
run neg_kernel_build 0 $S negkernel_build "$ISO"
run neg_kernel_check 0 $XF "$L/negout_kernel_check.txt" "\(kernel\) declaration type mismatch, 'SG35Neg\.bad'" $S negkernel_check "$ISO"

# --- fresh kernel replay of the whole closure of the NEW root (incl. the SG-35 modules, Mathlib) ---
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
python3 -I scripts/sg35_integrity.py . "$L" --report "logs/$TAG.integrity.json" \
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
