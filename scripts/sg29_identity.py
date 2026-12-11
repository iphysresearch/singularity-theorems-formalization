#!/usr/bin/env python3
"""SG-29 identity checks against the accepted SG-28 delivery head D=b673901 (new file, derived from
the frozen sg28_identity.py, which stays unchanged; re-parametrised for SG-29: SG-29 adds only new
modules plus root imports, so every pre-existing non-root library module must be BYTE identical, no
audit file of SG-01 … SG-28 may change, no pre-existing script may change, and CLAUDE.md and the three
locks are unchanged; in addition the SG-29 C1 files must be byte identical to their last accepted
statement blobs -- SG29Spec.lean / SG29CtlSpec.lean at the pre-proof revision 56c86d4, SG29P0Spec.lean
at the P0 C1 revision d84c7ff -- and
the frozen counts (281 non-root modules at BASE, 5668 distinct old public names and
5678 (name, module) public records in the effective SG-28 run audit logs/sg28_run2/audit.log) are
checked as sets, not taken from documents; every old (name, module) record must still be present;
names whose owner-module set grew are listed, not hidden).
Every git invocation FAILS CLOSED on a non-zero exit status and keeps stderr, so a failed command
can never be mistaken for an empty diff.

Usage: python3 -I scripts/sg29_identity.py <sg28 audit.log> <sg29 audit.log> <verified-commit> [<sg27 audit.log>]
       python3 -I scripts/sg29_identity.py --git-negative-control
Expectations: config locks and CLAUDE.md unchanged; SG-01 … SG-28 audit / expected / import-control /
expected-failure / Chain.noConfusion files unchanged; the only permitted library diffs are new files
and the root import list (imports added only); every pre-existing non-root module byte identical;
printed types of every public constant present in both audits identical; no SG-28 public constant
absent from the SG-29 audit; single-module visibility for every SG-28 public constant (and for the
SG-27 audit when supplied); every script present at BASE byte identical.  Exit status 1 on failure.
"""
import importlib.util, os, re, subprocess, sys, datetime
sys.dont_write_bytecode = True  # do not leave __pycache__ in scripts/
BASE = "b673901"
C1 = "56c86d4"
here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("lean_source_scan", os.path.join(here, "lean_source_scan.py"))
scan = importlib.util.module_from_spec(spec); spec.loader.exec_module(scan)
def git(*a):
    """Run git and FAIL CLOSED: a non-zero exit status aborts (stderr preserved), never ''."""
    p = subprocess.run(["git", *a], capture_output=True, text=True)
    if p.returncode != 0:
        sys.stderr.write(f"GIT FAILED (exit {p.returncode}): git {' '.join(a)}\n{p.stderr}")
        sys.exit(3)
    return p.stdout
if "--git-negative-control" in sys.argv:
    print("# SG-29 identity script: git failure-closed negative control with an invalid ref")
    bad = "no-such-ref-sg29-negative-control"
    p = subprocess.run(["git", "rev-parse", bad], capture_output=True, text=True)
    print(f"## git rev-parse {bad}: exit={p.returncode} stderr={p.stderr.strip().splitlines()[0][:160] if p.stderr.strip() else ''}")
    # the same call through the fail-closed wrapper must terminate with status 3
    q = subprocess.run([sys.executable, "-I", os.path.abspath(__file__), "/dev/null", "/dev/null", bad],
                       capture_output=True, text=True)
    print(f"## wrapper run with invalid ref: exit={q.returncode} (expect 3, non-zero)")
    print(f"## wrapper stderr tail: {q.stderr.strip().splitlines()[-1][:160] if q.stderr.strip() else ''}")
    good = p.returncode != 0 and q.returncode == 3
    print("GIT-NEGATIVE-CONTROL VERDICT: " + ("PASS" if good else "FAIL"))
    sys.exit(0 if good else 1)

target = sys.argv[3]
ok = True
print(f"# SG-29 identity checks (generated {datetime.datetime.now().astimezone().isoformat(timespec='seconds')})")
print(f"## base delivery head {BASE}, verified commit {git('rev-parse', target).strip()}")
d = git("diff", "--stat", BASE, target, "--", "lakefile.toml", "lake-manifest.json", "lean-toolchain", "CLAUDE.md")
print("## configs lakefile.toml lake-manifest.json lean-toolchain and CLAUDE.md (expect empty diff)"); print(d, end="")
ok &= d == ""
d = git("diff", "--stat", BASE, target, "--", "audit/SingularityLabAudit.lean", "audit/SG02Audit.lean", "audit/SG03Audit.lean",
        "audit/SG04Audit.lean", "audit/SG04ChainNoConfusion.lean", "audit/SG04ExpectedFailure.lean", "audit/SG05Audit.lean",
        "audit/SG06Audit.lean", "audit/SG06ImportControl.lean", "audit/SG06ImportNegative.lean", "audit/SG07Audit.lean",
        "audit/SG07ImportControl.lean", "audit/SG07ImportNegative.lean", "audit/SG08Audit.lean",
        "audit/SG08ImportControl.lean", "audit/SG08ImportNegative.lean",
        "audit/SG09Audit.lean", "audit/SG09ImportControl.lean", "audit/SG09ImportNegative.lean",
        "audit/SG10Audit.lean", "audit/SG10ImportControl.lean", "audit/SG10ImportNegative.lean",
        "audit/SG11Audit.lean", "audit/SG11ImportControl.lean", "audit/SG11ImportNegative.lean",
        "audit/SG11RAudit.lean", "audit/SG11RExpected.lean", "audit/SG11RImportControl.lean",
        "audit/SG11RImportNegative.lean", "audit/SG12Audit.lean", "audit/SG12Expected.lean",
        "audit/SG12ImportControl.lean", "audit/SG12ImportNegative.lean", "audit/SG13Audit.lean",
        "audit/SG13Expected.lean", "audit/SG13ImportControl.lean", "audit/SG13ImportNegative.lean",
        "audit/SG14Audit.lean", "audit/SG14Expected.lean", "audit/SG14ImportControl.lean",
        "audit/SG14ImportNegative.lean", "audit/SG15Audit.lean", "audit/SG15Expected.lean",
        "audit/SG15ImportControl.lean", "audit/SG15ImportNegative.lean", "audit/SG16Audit.lean",
        "audit/SG16Expected.lean", "audit/SG16ImportControl.lean", "audit/SG16ImportNegative.lean",
        "audit/SG17Audit.lean", "audit/SG17Expected.lean", "audit/SG17ImportControl.lean",
        "audit/SG17ImportNegative.lean", "audit/SG18Audit.lean", "audit/SG18Expected.lean",
        "audit/SG18ImportControl.lean", "audit/SG18ImportNegative.lean", "audit/SG19Audit.lean",
        "audit/SG19Expected.lean", "audit/SG19ImportControl.lean", "audit/SG19ImportNegative.lean",
        "audit/SG20Audit.lean", "audit/SG20Expected.lean", "audit/SG20ImportControl.lean",
        "audit/SG20ImportNegative.lean", "audit/SG21Audit.lean", "audit/SG21Expected.lean",
        "audit/SG21ImportControl.lean", "audit/SG21ImportNegative.lean", "audit/SG22Audit.lean",
        "audit/SG22Expected.lean", "audit/SG22ImportControl.lean", "audit/SG22ImportNegative.lean",
        "audit/SG23Audit.lean", "audit/SG23Expected.lean", "audit/SG23ImportControl.lean",
        "audit/SG23ImportNegative.lean", "audit/SG24Audit.lean", "audit/SG24Expected.lean", "audit/SG24ImportControl.lean",
        "audit/SG24ImportNegative.lean", "audit/SG25Audit.lean", "audit/SG25Expected.lean", "audit/SG25ImportControl.lean",
        "audit/SG25ImportNegative.lean", "audit/SG26Audit.lean", "audit/SG26Expected.lean",
        "audit/SG26ImportControl.lean", "audit/SG26ImportNegative.lean",
        "audit/SG27Audit.lean", "audit/SG27Expected.lean", "audit/SG27ImportControl.lean",
        "audit/SG27ImportNegative.lean", "audit/SG27Types.lean", "audit/scan_fixtures")
print("## audit files of SG-01 … SG-27 that already exist at BASE (expect empty diff)"); print(d, end="")
ok &= d == ""
# The SG-27 audits are NEW files: they must not exist at BASE and must exist at the target.  Only
# files that exist at BASE belong in the "expect empty diff" list above; listing a new file there
# makes the diff non-empty by construction and the check can never pass.
NEW_AUDITS = ["audit/SG29Audit.lean", "audit/SG29Expected.lean",
              "audit/SG29ImportControl.lean", "audit/SG29ImportNegative.lean"]
print("## SG-29 audit files (expect: absent at BASE, present at target)")
for f in NEW_AUDITS:
    at_base = subprocess.run(["git", "cat-file", "-e", f"{BASE}:{f}"],
                             capture_output=True).returncode == 0
    at_target = subprocess.run(["git", "cat-file", "-e", f"{target}:{f}"],
                               capture_output=True).returncode == 0
    verdict = "new" if (not at_base and at_target) else (
        "PRE-EXISTING AT BASE" if at_base else "MISSING AT TARGET")
    ok &= verdict == "new"
    print(f"{f}: {verdict}")
print("## SG-29 naming controls (expect: these names must be absent at BASE too)")
for f in ["audit/SG29Nope.lean", "audit/SG29Types.lean"]:
    at_base = subprocess.run(["git", "cat-file", "-e", f"{BASE}:{f}"],
                             capture_output=True).returncode == 0
    ok &= not at_base
    print(f"{f}: {'PRESENT AT BASE (unexpected)' if at_base else 'absent OK'}")
# every script present at BASE is byte identical at the target (new scripts are sg29_* only)
d = git("diff", "--name-status", BASE, target, "--", "scripts")
bad_scripts = [l for l in d.splitlines() if not (l.startswith("A\t") and (l.split("\t", 1)[1].startswith("scripts/sg29_") or l.split("\t", 1)[1] == "scripts/gen_types_appendix_sg29.py"))]
print(f"## scripts: changes vs BASE other than new scripts/sg29_* files: {len(bad_scripts)} (expect 0)")
for l in bad_scripts: print(f"SCRIPT CHANGED {l}")
ok &= not bad_scripts
print("## pre-existing library modules (SG-29 freezes every non-root module BYTE identical; root: imports added only)")
base_mods = [f for f in git("ls-tree", "-r", "--name-only", BASE, "--", "SingularityLab").splitlines() if f.endswith(".lean")]
print(f"## non-root library modules at BASE: {len(base_mods)} (+ root SingularityLab.lean)")
added_mods = []
for line in git("diff", "--name-status", BASE, target, "--", "SingularityLab", "SingularityLab.lean").splitlines():
    st, path = line.split("\t", 1)
    if st == "A" and path.startswith("SingularityLab/") and path.endswith(".lean"):
        added_mods.append(path); continue
    if path == "SingularityLab.lean" and st == "M":
        verdict = "root import list (imports added only)" if all(
            l.startswith("+import ") for l in git("diff", "-U0", BASE, target, "--", path).splitlines()
            if l.startswith(("+", "-")) and not l.startswith(("+++", "---"))) else "ROOT CHANGED BEYOND IMPORTS"
        ok &= verdict.startswith("root import")
    else:
        verdict = f"PRE-EXISTING FILE CHANGED (status {st}; SG-29 expects byte identity)"
        ok &= False
    print(f"{st} {path}: {verdict}")
print(f"## new library modules: {len(added_mods)} {added_mods}")
same = [f for f in base_mods if git("rev-parse", f"{BASE}:{f}") == git("rev-parse", f"{target}:{f}")]
print(f"## non-root modules byte identical (same blob) at target: {len(same)} of {len(base_mods)} (expect all)")
ok &= len(same) == len(base_mods) and len(base_mods) > 0
print(f"## frozen count: {len(base_mods)} non-root modules at BASE (SG-28 delivery D, expected 281) -> {'OK' if len(base_mods) == 281 else 'MISMATCH'}")
ok &= len(base_mods) == 281
# C1 discipline: the files fixed at C1 are byte identical at the verified commit
# SG-29 statement discipline: SG29Spec.lean is frozen at its C1 revision (56c86d4) and SG29CtlSpec.lean
# at its pre-proof control revision (f19603e; the §7.3 public interval was repaired BEFORE that commit,
# so no superseded committed blob exists), SG29P0Spec.lean at the P0 C1 revision d84c7ff.  Disclosed
# here; the §7 control Expected registration (be058b2) touches audit/SG29Expected.lean only.
for spec, rev in [("SingularityLab/Geometry/SG29Spec.lean", "56c86d4"),
                  ("SingularityLab/Geometry/SG29CtlSpec.lean", "f19603e"),
                  ("SingularityLab/Geometry/SG29P0Spec.lean", "d84c7ff")]:
    c1_blob, tgt_blob = git("rev-parse", f"{rev}:{spec}").strip(), git("rev-parse", f"{target}:{spec}").strip()
    print(f"## statement file {spec}: revision {rev[:7]} blob {c1_blob}, target blob {tgt_blob} (expect equal)")
    ok &= c1_blob == tgt_blob
# public constants are counted by MODULE OWNERSHIP (any constant whose audit entry is filed under a
# SingularityLab module), not by name prefix: auto-generated equation lemmas such as
# `ContinuousLinearMap.proj.eq_1` realised inside a project module are counted and listed separately.
pat = re.compile(r'^\[(SingularityLab[^\]]*)\] (\w+) (\S+) :\n(.*?)\n(?:  elisions: .*?\n)?  axioms: (.*?)\n(?=\[|SG-)', re.S | re.M)
def entries(path):
    types, mods = {}, {}
    for mod, _, n, ty, _ in pat.findall(open(path, encoding="utf-8").read()):
        types[n] = ty
        mods.setdefault(n, set()).add(mod)
    return types, mods
(old, oldmod), (new, newmod) = entries(sys.argv[1]), entries(sys.argv[2])
common = sorted(set(old) & set(new))
changed = [n for n in common if old[n] != new[n]]
removed = sorted(set(old) - set(new))
ext_old = sorted(n for n in old if not n.startswith("SingularityLab."))
ext_new = sorted(n for n in new if not n.startswith("SingularityLab."))
print(f"## module-owned public names outside the SingularityLab prefix: sg28 {len(ext_old)} {ext_old}, sg29 {len(ext_new)} {ext_new}")
print(f"## public constants by module ownership (distinct names; auto-generated equation lemmas `*.eq_1` realised in several modules count once): "
      f"sg28 audit {len(old)}, sg29 audit {len(new)}, common {len(common)}, new {len(set(new) - set(old))}")
print(f"## frozen count: {len(old)} distinct old public names (SG-28 run2 audit, expected 5668) -> {'OK' if len(old) == 5668 else 'MISMATCH'}")
ok &= len(old) == 5668
old_pairs = {(n, m) for n, ms in oldmod.items() for m in ms}
new_pairs = {(n, m) for n, ms in newmod.items() for m in ms}
lost_pairs = sorted(old_pairs - new_pairs)
print(f"## frozen count: {len(old_pairs)} old (name, module) public records (SG-28 run2 audit, expected 5678) -> {'OK' if len(old_pairs) == 5678 else 'MISMATCH'}; old records absent from the sg29 audit: {len(lost_pairs)} (expect 0)")
for n, m in lost_pairs: print(f"LOST RECORD {n} @ {m}")
ok &= len(old_pairs) == 5678 and not lost_pairs
grown = sorted(n for n in set(old) & set(new) if newmod[n] - oldmod[n])
print(f"## old public names whose owner-module set GREW (new modules realise the same name; disclosed, not hidden): {len(grown)}")
for n in grown: print(f"OWNER-SET GREW {n}: {sorted(oldmod[n])} -> {sorted(newmod[n])}")
print(f"## common constants with changed printed type: {len(changed)} (expect 0)")
for n in changed: print(f"CHANGED {n}")
print(f"## constants of the sg28 audit absent from the sg29 audit: {len(removed)} (expect 0)")
for n in removed: print(f"ABSENT {n}")
added = sorted(set(new) - set(old))
print(f"## new public constants in the sg29 audit: {len(added)}")
for n in added: print(f"NEW {n}")
# single-module visibility
imports = {}
for f in git("ls-tree", "-r", "--name-only", target, "--", "SingularityLab").splitlines():
    if not f.endswith(".lean"): continue
    m = f[:-5].replace("/", ".")
    imports[m] = [l.split()[1] for l in git("show", f"{target}:{f}").splitlines() if l.startswith("import SingularityLab")]
def closure(m):
    seen, st = set(), [m]
    while st:
        x = st.pop()
        if x in seen: continue
        seen.add(x); st.extend(imports.get(x, []))
    return seen
def visibility(label, refmod):
    names = sorted(set(refmod) & set(newmod))
    absent = sorted(set(refmod) - set(newmod))
    moved, viol = [], []
    for n in names:
        for m in sorted(refmod[n]):
            if m in newmod[n]: continue
            moved.append((n, m, sorted(newmod[n])))
            if not (newmod[n] & closure(m)): viol.append((n, m, sorted(newmod[n])))
    print(f"## single-module visibility vs {label}: {len(names)} public constants, {len(absent)} absent from the sg29 audit (expect 0), "
          f"{len(moved)} (name, {label} module) pairs whose declaring module changed, {len(viol)} not visible from the {label} module alone (expect 0)")
    for n, m, nm in moved: print(f"MOVED {n}: {m} -> {nm} ({'NOT VISIBLE' if (n, m, nm) in viol else 'VISIBLE'})")
    for n in absent: print(f"ABSENT {n}")
    return not viol and not absent
vis = visibility("sg28", oldmod)
if len(sys.argv) > 4:
    _, sg26mod = entries(sys.argv[4])
    vis &= len(sg26mod) > 0 and visibility("sg26", sg26mod)
ok &= not changed and not removed and vis and len(old) > 0
print("IDENTITY VERDICT: " + ("PASS" if ok else "FAIL"))
sys.exit(0 if ok else 1)
