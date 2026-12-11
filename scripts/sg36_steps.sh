#!/usr/bin/env bash
# SG-36 verification step helpers (new file, derived from scripts/sg35_steps.sh).
# Called only through sg_step by scripts/sg36_verify.sh; every subcommand prints its facts and exits non-zero on a violated check.
# Subcommands run from the project root unless they say otherwise; `iso` runs a command inside the
# isolated clone <ISO>/tree.  Nothing here writes into the project tree.
set -u
set -o pipefail
sub="${1:?subcommand}"; shift
SG_LEAN="SingularityLab/Geometry/SG36Spec.lean SingularityLab/Geometry/SG36SpecB.lean SingularityLab/Geometry/SG36SpecC.lean SingularityLab/Geometry/SG36Ctl.lean SingularityLab/Geometry/SG36Main.lean SingularityLab/Geometry/SG36MainB.lean SingularityLab/Geometry/SG36MainC.lean SingularityLab/Geometry/SG36CtlConsumer.lean audit/SG36Check.lean"
case "$sub" in
  head_is_v)  # <V>
    h="$(git rev-parse HEAD)"; echo "HEAD=$h"; echo "V=$1"
    [ "$h" = "$1" ] || { echo "HEAD-IS-V: NO"; exit 1; }
    if ! git diff --quiet HEAD -- || ! git diff --cached --quiet; then
      echo "TRACKED CHANGES PRESENT"; git status --porcelain --untracked-files=no; exit 1
    fi
    echo "HEAD-IS-V: YES (tracked tree clean)";;
  c1_unchanged)  # <C1> <C1b> <V>
    git merge-base --is-ancestor "$1" "$2" || { echo "C1 is not an ancestor of C1b"; exit 1; }
    git merge-base --is-ancestor "$2" "$3" || { echo "C1b is not an ancestor of V"; exit 1; }
    for f in SingularityLab/Geometry/SG36Spec.lean; do
      a="$(git rev-parse "$1:$f")"; b="$(git rev-parse "$3:$f")"
      echo "$f C1_blob=$a V_blob=$b"
      [ "$a" = "$b" ] || { echo "C1 FILE CHANGED"; exit 1; }
    done
    f=SingularityLab/Geometry/SG36SpecB.lean
    a="$(git rev-parse "$2:$f")"; b="$(git rev-parse "$3:$f")"
    echo "$f C1b_blob=$a V_blob=$b"
    [ "$a" = "$b" ] || { echo "C1b FILE CHANGED"; exit 1; }
    for pf in SingularityLab/Geometry/SG36Ctl.lean SingularityLab/Geometry/SG36Main.lean SingularityLab/Geometry/SG36MainB.lean SingularityLab/Geometry/SG36MainC.lean SingularityLab/Geometry/SG36CtlConsumer.lean; do
      if git cat-file -e "$1:$pf" 2>/dev/null; then echo "proof file $pf already present at C1"; exit 1; fi
      echo "first commit containing $pf: $(git log --diff-filter=A --format='%H %cI' "$3" -- "$pf" | tail -1)"
    done
    echo "C1 commit time: $(git log -1 --format=%cI "$1")"
    echo "C1b commit time: $(git log -1 --format=%cI "$2")"
    echo "C1 UNCHANGED: YES; proof files absent at C1: YES";;
  lean_scope)  # <BASE> <V>: only SG-35 Lean files added, root only gains SG-35 import lines
    git diff --name-status "$1" "$2" -- '*.lean'
    bad="$(git diff --name-status "$1" "$2" -- '*.lean' | grep -vE '^A	(SingularityLab/Geometry/SG36(Spec|SpecB|SpecC|Ctl|Main|MainB|MainC|CtlConsumer)\.lean|audit/SG36Check\.lean|review/sg36/negctl/[A-Za-z0-9]+\.lean)$|^M	SingularityLab\.lean$' || true)"
    [ -z "$bad" ] || { echo "OUT-OF-SCOPE LEAN CHANGE:"; echo "$bad"; exit 1; }
    removed="$(git diff "$1" "$2" -- SingularityLab.lean | grep -cE '^-([^-]|$)' || true)"
    added="$(git diff "$1" "$2" -- SingularityLab.lean | grep -E '^\+([^+]|$)' || true)"
    echo "root removed_lines=$removed"; echo "root added_lines:"; echo "$added"
    other="$(echo "$added" | grep -vE '^\+import SingularityLab\.Geometry\.SG36(Spec|SpecB|SpecC|Ctl|Main|MainB|MainC|CtlConsumer)$' || true)"
    [ "$removed" = 0 ] && [ -z "$other" ] || { echo "ROOT CHANGE IS NOT IMPORT-ONLY"; exit 1; }
    echo "LEAN SCOPE: PASS";;
  source_binding)  # <V>: sha256, blob at V, blob of the working file, path
    st=0
    for f in $SG_LEAN SingularityLab.lean review/sg36/negctl/*.lean; do
      s="$(sha256sum "$f" | cut -d' ' -f1)"; bv="$(git rev-parse "$1:$f")"; bw="$(git hash-object "$f")"
      echo "$s $bv $bw $f"
      [ "$bv" = "$bw" ] || st=1
    done
    [ "$st" = 0 ] && echo "SOURCE BINDING: PASS" || { echo "SOURCE BINDING: MISMATCH"; exit 1; };;
  raw_scan)  # raw (comment-blind) scan of the production SG-36 files for kernel/debug bypass tokens
    if grep -nE 'skipKernelTC|ofReduceBool|debug\.|sorry|admit|native_decide|implemented_by|extern|unsafe' $SG_LEAN; then
      echo "RAW SCAN: FOUND"; exit 1
    fi
    echo "RAW SCAN: CLEAN ($SG_LEAN)";;
  iso_clone)  # <ISO> <V>
    mkdir "$1" || exit 4
    git clone -q --no-hardlinks --no-checkout "$(pwd -P)" "$1/tree" || exit 1
    git -C "$1/tree" checkout -q --detach "$2" || exit 1
    git -C "$1/tree" remote remove origin || exit 1
    h="$(git -C "$1/tree" rev-parse HEAD)"; echo "iso HEAD=$h"
    [ "$h" = "$2" ] || exit 1
    [ ! -e "$1/tree/.lake" ] || { echo ".lake present in the fresh clone"; exit 1; }
    echo "remotes: $(git -C "$1/tree" remote | wc -l)"
    echo "ISO CLONE: PASS";;
  iso_packages)  # <ISO>: copy the fixed dependency cache (read-only on the source), check revs
    mkdir "$1/tree/.lake" || exit 4
    cp -a .lake/packages "$1/tree/.lake/packages" || exit 1
    [ ! -e "$1/tree/.lake/build" ] || { echo "project build products present"; exit 1; }
    python3 -I - "$1/tree" <<'PY'
import json, subprocess, sys, pathlib
t = pathlib.Path(sys.argv[1]); bad = 0
for p in json.loads((t / 'lake-manifest.json').read_text())['packages']:
    d = t / '.lake' / 'packages' / p['name']
    r = subprocess.run(['git', '-C', str(d), 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
    ok = (r == p['rev']); bad += (not ok)
    print(p['name'], r, 'manifest', p['rev'], 'OK' if ok else 'MISMATCH')
print('PACKAGE REVS: ' + ('PASS' if bad == 0 else 'FAIL'))
sys.exit(1 if bad else 0)
PY
    ;;
  iso)  # <ISO> <cmd...>
    d="$1/tree"; shift
    cd "$d" || exit 9
    exec "$@";;
  build_facts)  # <build log>
    log="$1"
    nsl="$(grep -cE 'Built SingularityLab' "$log" || true)"
    nml="$(grep -cE 'Built Mathlib' "$log" || true)"
    nw="$(grep -ciE 'warning' "$log" || true)"
    ok="$(grep -c 'Build completed successfully' "$log" || true)"
    echo "built_SingularityLab_modules=$nsl built_Mathlib_modules=$nml warning_lines=$nw completed=$ok"
    [ "$nsl" = 347 ] && [ "$nml" = 0 ] && [ "$nw" = 0 ] && [ "$ok" = 1 ] || { echo "BUILD FACTS: FAIL"; exit 1; }
    echo "BUILD FACTS: PASS";;
  olean_identity)  # <ISO> <reference oleans.sha256 (SG35 sg35_run1)>
    (cd "$1/tree" && find .lake/build/lib/lean -name '*.olean' -path '*SingularityLab*' -exec sha256sum {} + | sort -k2) > "$1/oleans.sha256" || exit 1
    python3 -I - "$1/oleans.sha256" "$2" <<'PY'
import sys
def load(p):
    d = {}
    for l in open(p):
        h, n = l.rstrip('\n').split('  ', 1); d[n] = h
    return d
new, ref = load(sys.argv[1]), load(sys.argv[2])
root = '.lake/build/lib/lean/SingularityLab.olean'
same = [n for n in ref if n != root and new.get(n) == ref[n]]
diff = [n for n in ref if n != root and new.get(n) != ref[n]]
added = sorted(set(new) - set(ref))
for n in diff: print('DIFFERS', n)
for n in added: print('NEW', new[n], n)
print('root', 'same' if new.get(root) == ref.get(root) else 'changed')
want = ['.lake/build/lib/lean/SingularityLab/Geometry/SG36Ctl.olean',
        '.lake/build/lib/lean/SingularityLab/Geometry/SG36CtlConsumer.olean',
        '.lake/build/lib/lean/SingularityLab/Geometry/SG36Main.olean',
        '.lake/build/lib/lean/SingularityLab/Geometry/SG36MainB.olean',
        '.lake/build/lib/lean/SingularityLab/Geometry/SG36MainC.olean',
        '.lake/build/lib/lean/SingularityLab/Geometry/SG36Spec.olean',
        '.lake/build/lib/lean/SingularityLab/Geometry/SG36SpecB.olean',
        '.lake/build/lib/lean/SingularityLab/Geometry/SG36SpecC.olean']
ok = (not diff) and added == want and len(same) == len(ref) - 1
print(f'OLEAN-IDENTITY {"PASS" if ok else "FAIL"} unchanged={len(same)}/{len(ref) - 1} new={len(added)}')
sys.exit(0 if ok else 1)
PY
    ;;
  negkernel_build)  # <ISO>
    mkdir "$1/negbuild" || exit 4
    cd "$1/tree" || exit 9
    exec lake env lean -o "$1/negbuild/SG36NegKernel.olean" review/sg36/negctl/SG36NegKernel.lean;;
  negkernel_check)  # <ISO>
    cd "$1/tree" || exit 9
    exec lake env bash -c 'LEAN_PATH="$LEAN_PATH:$0" exec leanchecker SG36NegKernel' "$1/negbuild";;
  iso_tree_clean)  # <ISO> <V>
    h="$(git -C "$1/tree" rev-parse HEAD)"; echo "iso HEAD=$h"
    s="$(git -C "$1/tree" status --porcelain)"; echo "iso status lines=$(printf '%s' "$s" | grep -c . || true)"
    [ "$h" = "$2" ] && [ -z "$s" ] || { echo "ISO TREE: CHANGED"; printf '%s\n' "$s" | head; exit 1; }
    echo "ISO TREE: CLEAN AT V";;
  *) echo "unknown subcommand $sub"; exit 2;;
esac
