#!/usr/bin/env bash
# SG-36 verification run (new file, derived from scripts/sg35_verify.sh).  In an isolated clone with
# no project build products it checks everything SG-36 adds: clean build of the library (345
# modules), zero-warning elaboration of the eight SG-36 modules, the binding check (C1b targets closed
# by type ascription, definitional and same-object binding, dependency and independence binding,
# declaration/axiom table with the six listed helper definitions), per-module kernel replay of the
# SG-36 modules, olean identity of every pre-existing module against the SG35 run sg35_run1, the
# negative controls, and a fresh kernel replay of the WHOLE closure of the new root
# (`leanchecker --fresh SingularityLab`, which contains the SG-36 modules; Mathlib included).
# Mutex, run directory, step logs and closing sections follow SG-08R (scripts/sg08r_harness.sh,
# unchanged); the structure check is scripts/sg36_integrity.py (report outside the run directory).
# Run from the SG-35 worktree (.claude/worktrees/sg35-q2a) where SG-36 lives; the isolated clone is taken from it.
#
# Usage: scripts/sg36_verify.sh <run-tag> <V (40 hex)>
set -u
cd "$(dirname "$0")/.."
TAG="${1:?run tag}"
V="${2:?verified commit (40 hex)}"
FAIL=0
case "$V" in
  [0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f]) ;;
  *) echo "sg36_verify: V must be an explicit 40-hex SHA, got '$V'" >&2; exit 5;;
esac
BASE=14315c9adb30081953fe20cb314aa48135057255      # SG35 N record commit (final SG35; SG36 start)
C1=58d623bf528a6c254a545787b9c9a2a9f2d3a327        # SG36 C1 registration commit
C1B=9ae4964d518cf2199a2e96e8b7e69d9fb0606ebd       # SG36 C1b' (amended C1b file, review M1 wording)
REF_OLEANS=logs/sg35_run1/oleans.sha256
ISO="/home/disk/lean-work/SingularityLab-SG36-isolated-$TAG"
HEAD_PRE="$(git rev-parse HEAD)"
if [ "$HEAD_PRE" != "$V" ]; then echo "sg36_verify: HEAD $HEAD_PRE != V $V; refusing to start" >&2; exit 5; fi
. scripts/sg08r_harness.sh
sg_lock_acquire "$TAG" || exit 3
L="$(sg_run_dir "$TAG")" || exit 4
run() { sg_step "$@"; }
S=scripts/sg36_steps.sh
XF=scripts/sg36_expect_fail.sh
SRC="lakefile.toml lake-manifest.json lean-toolchain SingularityLab.lean $(find SingularityLab -name '*.lean' | sort | tr '\n' ' ') audit/SG36Check.lean $(ls review/sg36/negctl/*.lean | tr '\n' ' ') CLAUDE.md scripts/sg08r_harness.sh scripts/lean_source_scan.py scripts/sg36_verify.sh scripts/sg36_steps.sh scripts/sg36_expect_fail.sh scripts/sg36_integrity.py $REF_OLEANS"
{
  printf 'invocation: '; printf '%q ' "$0" "$@"; echo
  echo "pwd=$(pwd -P)"
  echo "run_id=$SG08R_RUN_ID"
  echo "wrapper_pid=$$"
  echo "git_head=$(git rev-parse HEAD 2>&1)"
  echo "verified_commit_V=$V"
  echo "base_commit=$BASE"
  echo "c1_commit=$C1"
echo "c1b_commit=$C1B"
  echo "isolated_dir=$ISO"
  echo "reference_oleans=$REF_OLEANS"
  echo "git_branch=$(git branch --show-current 2>&1)"
  echo "git_status_porcelain:"; git status --porcelain
  echo "script_sha256=$(sha256sum scripts/sg36_verify.sh scripts/sg36_steps.sh scripts/sg36_expect_fail.sh scripts/sg36_integrity.py scripts/sg08r_harness.sh | tr '\n' ' ')"
} > "$L/RUN_INFO.txt" 2>&1
: > "$L/EXIT_CODES.txt"; : > "$L/STEP_MANIFEST.tsv"; : > "$L/ANNOTATIONS.txt"
date -Is > "$L/STARTED"
sha256sum $SRC > "$L/sources_pre.sha256" || FAIL=1
{ lean --version; lake --version; } > "$L/versions.txt" 2>&1 || FAIL=1

# --- project-side identity and scope -------------------------------------------------------------
run head_is_v 0 $S head_is_v "$V"
run c1_unchanged 0 $S c1_unchanged "$C1" "$C1B" "$V"
run lean_scope 0 $S lean_scope "$BASE" "$V"
run source_binding 0 $S source_binding "$V"
run lexical_scan 0 python3 -I scripts/lean_source_scan.py SingularityLab/Geometry/SG36Spec.lean SingularityLab/Geometry/SG36SpecB.lean SingularityLab/Geometry/SG36SpecC.lean SingularityLab/Geometry/SG36Ctl.lean SingularityLab/Geometry/SG36Main.lean SingularityLab/Geometry/SG36MainB.lean SingularityLab/Geometry/SG36MainC.lean SingularityLab/Geometry/SG36CtlConsumer.lean audit/SG36Check.lean SingularityLab.lean
run raw_scan 0 $S raw_scan

# --- isolated clone: clean build, elaboration, binding check, kernel replay ------------------------
run iso_clone 0 $S iso_clone "$ISO" "$V"
run iso_packages 0 $S iso_packages "$ISO"
run iso_nobuild_mathlib 0 $S iso "$ISO" lake build --no-build Mathlib
run iso_lake_build 0 $S iso "$ISO" lake build SingularityLab
run iso_build_facts 0 $S build_facts "$L/iso_lake_build.log"
run iso_elab_spec 0 $S iso "$ISO" lake env lean -DautoImplicit=false SingularityLab/Geometry/SG36Spec.lean
run iso_elab_specB 0 $S iso "$ISO" lake env lean -DautoImplicit=false SingularityLab/Geometry/SG36SpecB.lean
run iso_elab_specC 0 $S iso "$ISO" lake env lean -DautoImplicit=false SingularityLab/Geometry/SG36SpecC.lean
run iso_elab_main 0 $S iso "$ISO" lake env lean -DautoImplicit=false SingularityLab/Geometry/SG36Main.lean
run iso_elab_mainB 0 $S iso "$ISO" lake env lean -DautoImplicit=false SingularityLab/Geometry/SG36MainB.lean
run iso_elab_mainC 0 $S iso "$ISO" lake env lean -DautoImplicit=false SingularityLab/Geometry/SG36MainC.lean
run iso_elab_ctl 0 $S iso "$ISO" lake env lean -DautoImplicit=false SingularityLab/Geometry/SG36Ctl.lean
run iso_elab_consumer 0 $S iso "$ISO" lake env lean -DautoImplicit=false SingularityLab/Geometry/SG36CtlConsumer.lean
run iso_bind_check 0 $S iso "$ISO" lake env lean -DautoImplicit=false audit/SG36Check.lean
run iso_leanchecker_spec 0 $S iso "$ISO" lake env leanchecker SingularityLab.Geometry.SG36Spec
run iso_leanchecker_specB 0 $S iso "$ISO" lake env leanchecker SingularityLab.Geometry.SG36SpecB
run iso_leanchecker_specC 0 $S iso "$ISO" lake env leanchecker SingularityLab.Geometry.SG36SpecC
run iso_leanchecker_main 0 $S iso "$ISO" lake env leanchecker SingularityLab.Geometry.SG36Main
run iso_leanchecker_mainB 0 $S iso "$ISO" lake env leanchecker SingularityLab.Geometry.SG36MainB
run iso_leanchecker_mainC 0 $S iso "$ISO" lake env leanchecker SingularityLab.Geometry.SG36MainC
run iso_leanchecker_ctl 0 $S iso "$ISO" lake env leanchecker SingularityLab.Geometry.SG36Ctl
run iso_leanchecker_consumer 0 $S iso "$ISO" lake env leanchecker SingularityLab.Geometry.SG36CtlConsumer
run iso_olean_identity 0 $S olean_identity "$ISO" "$REF_OLEANS"

# --- negative controls (each must fail, for the stated reason) -------------------------------------
run neg_null_chord 0 $XF "$L/negout_null_chord.txt" 'SG36NegNullChord\.lean:12:87: [e]rror: unsolved goals' $S iso "$ISO" lake env lean -DautoImplicit=false review/sg36/negctl/SG36NegNullChord.lean
run neg_weighted 0 $XF "$L/negout_weighted.txt" 'SG36NegWeighted\.lean:24:64: [e]rror: unsolved goals' $S iso "$ISO" lake env lean -DautoImplicit=false review/sg36/negctl/SG36NegWeighted.lean
run neg_false_dep 0 $XF "$L/negout_false_dep.txt" 'SG36-NEGDEP false edge not reached' $S iso "$ISO" lake env lean -DautoImplicit=false review/sg36/negctl/SG36NegFalseDep.lean
run neg_sorry_axiom 0 $XF "$L/negout_sorry_axiom.txt" 'SG36-NEGAX nonstandard axiom: \[sorryAx\]' $S iso "$ISO" lake env lean -DautoImplicit=false review/sg36/negctl/SG36NegSorryAxiom.lean
run neg_kernel_build 0 $S negkernel_build "$ISO"
run neg_kernel_check 0 $XF "$L/negout_kernel_check.txt" "\(kernel\) declaration type mismatch, 'SG36Neg\.bad'" $S negkernel_check "$ISO"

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
python3 -I scripts/sg36_integrity.py . "$L" --report "logs/$TAG.integrity.json" \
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
