#!/usr/bin/env python3
"""SG-12 identity checks against the SG-11R delivery head d2ad301 (copy of sg11r_identity.py,
re-parametrised for SG-12: SG-12 adds only new modules plus root imports, so every pre-existing
library module must be code identical, no audit file of SG-01 … SG-11R may change, and CLAUDE.md
and the three locks are unchanged).
Every git invocation FAILS CLOSED on a non-zero exit status and keeps stderr, so a failed command
can never be mistaken for an empty diff.

Usage: python3 -I scripts/sg12_identity.py <sg11r audit.log> <sg12 audit.log> <verified-commit> [<sg11 audit.log>]
       python3 -I scripts/sg12_identity.py --git-negative-control
Expectations: config locks and CLAUDE.md unchanged; SG-01 … SG-11R audit / import-control / expected-failure /
Chain.noConfusion files unchanged; the only permitted pre-existing-module diffs are new files and
the root import list (imports added only); printed types of every public constant present in both
audits identical; no SG-11 public constant absent from the SG-11R audit; single-module visibility
for every SG-11 public constant (and for the SG-10 audit when supplied).  Exit status 1 on failure.
"""
import importlib.util, os, re, subprocess, sys, datetime
sys.dont_write_bytecode = True  # do not leave __pycache__ in scripts/
BASE = "d2ad301718b048194024f60a94a5856e4390abfb"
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
    print("# SG-12 identity script: git failure-closed negative control with an invalid ref")
    bad = "no-such-ref-sg12-negative-control"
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
print(f"# SG-12 identity checks (generated {datetime.datetime.now().astimezone().isoformat(timespec='seconds')})")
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
        "audit/SG11RImportNegative.lean", "audit/scan_fixtures")
print("## audit files of SG-01 … SG-11R that already exist at BASE (expect empty diff)"); print(d, end="")
ok &= d == ""
# The SG-12 audits are NEW files: they must not exist at BASE and must exist at the target.  Only
# files that exist at BASE belong in the "expect empty diff" list above; listing a new file there
# makes the diff non-empty by construction and the check can never pass.
NEW_AUDITS = ["audit/SG12Audit.lean", "audit/SG12Expected.lean",
              "audit/SG12ImportControl.lean", "audit/SG12ImportNegative.lean"]
print("## SG-12 audit files (expect: absent at BASE, present at target)")
for f in NEW_AUDITS:
    at_base = subprocess.run(["git", "cat-file", "-e", f"{BASE}:{f}"],
                             capture_output=True).returncode == 0
    at_target = subprocess.run(["git", "cat-file", "-e", f"{target}:{f}"],
                               capture_output=True).returncode == 0
    verdict = "new" if (not at_base and at_target) else (
        "PRE-EXISTING AT BASE" if at_base else "MISSING AT TARGET")
    ok &= verdict == "new"
    print(f"{f}: {verdict}")
print("## SG-12 naming controls (expect: these names must be absent at BASE too)")
for f in ["audit/SG12Nope.lean", "audit/SG12Types.lean"]:
    at_base = subprocess.run(["git", "cat-file", "-e", f"{BASE}:{f}"],
                             capture_output=True).returncode == 0
    ok &= not at_base
    print(f"{f}: {'PRESENT AT BASE (unexpected)' if at_base else 'absent OK'}")
print("## pre-existing library modules modified in SG-12 (code compared with comments/strings blanked; SG-12 expects no code change at all)")
for line in git("diff", "--name-status", BASE, target, "--", "SingularityLab", "SingularityLab.lean").splitlines():
    st, path = line.split("\t", 1)
    if st != "M": continue
    a, b = git("show", f"{BASE}:{path}"), git("show", f"{target}:{path}")
    norm = lambda s: re.sub(r"\s+", " ", scan.blank(s)).strip()
    if path == "SingularityLab.lean":
        verdict = "root import list (imports added only)" if all(
            l.startswith("+import ") for l in git("diff", "-U0", BASE, target, "--", path).splitlines()
            if l.startswith(("+", "-")) and not l.startswith(("+++", "---"))) else "ROOT CHANGED BEYOND IMPORTS"
        ok &= verdict.startswith("root import")
    else:
        verdict = "documentation only (code identical)" if norm(a) == norm(b) else "CODE CHANGED (SG-12 expects none)"
    ok &= not verdict.startswith("CODE CHANGED")
    print(f"M {path}: {verdict}")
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
print(f"## module-owned public names outside the SingularityLab prefix: sg11r {len(ext_old)} {ext_old}, sg12 {len(ext_new)} {ext_new}")
print(f"## public constants by module ownership (distinct names; auto-generated equation lemmas `*.eq_1` realised in several modules count once): "
      f"sg11r audit {len(old)}, sg12 audit {len(new)}, common {len(common)}, new {len(set(new) - set(old))}")
print(f"## common constants with changed printed type: {len(changed)} (expect 0)")
for n in changed: print(f"CHANGED {n}")
print(f"## constants of the sg11r audit absent from the sg12 audit: {len(removed)} (expect 0)")
for n in removed: print(f"ABSENT {n}")
added = sorted(set(new) - set(old))
print(f"## new public constants in the sg12 audit: {len(added)}")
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
    print(f"## single-module visibility vs {label}: {len(names)} public constants, {len(absent)} absent from the sg12 audit (expect 0), "
          f"{len(moved)} (name, {label} module) pairs whose declaring module changed, {len(viol)} not visible from the {label} module alone (expect 0)")
    for n, m, nm in moved: print(f"MOVED {n}: {m} -> {nm} ({'NOT VISIBLE' if (n, m, nm) in viol else 'VISIBLE'})")
    for n in absent: print(f"ABSENT {n}")
    return not viol and not absent
vis = visibility("sg11r", oldmod)
if len(sys.argv) > 4:
    _, sg11mod = entries(sys.argv[4])
    vis &= len(sg11mod) > 0 and visibility("sg11", sg11mod)
ok &= not changed and not removed and vis and len(old) > 0
print("IDENTITY VERDICT: " + ("PASS" if ok else "FAIL"))
sys.exit(0 if ok else 1)
