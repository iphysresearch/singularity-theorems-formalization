#!/usr/bin/env python3
"""SG-31 identity checks against the sealed SG-30 delivery head SG30_D=823bebe6ab01a71b72e49889bcdc3bab8de516b2
(new file, derived from the frozen scripts/sg30_identity.py, which stays unchanged).

SG-31 adds only new modules (SG31Spec, SG31CtlSpec, SG31Generic, SG31Conj, SG31Focus, SG31Budget, SG31Consumer,
SG31Main, SG31Ctl, P07PlusSpec, P07PlusMain) plus root imports, new audit files (SG31Audit, SG31Expected,
SG3107Audit = the P-07+ audit, P07PlusExpected) and new scripts (sg31_*, p07plus_*, gen_types_appendix_sg31.py); every pre-existing non-root library module (including the sealed
SG-29R modules) must be BYTE identical, no audit file present at R_D may change, no pre-existing script may
change, CLAUDE.md and the three locks are unchanged; the SG-31 C1 statement files must be byte identical to
their pre-proof blobs (SG31Spec.lean and P07PlusSpec.lean @ C1 e622c20; SG31CtlSpec.lean was authored after C1 (35d801a) and later trimmed of its pre-registered CtlPWConsumer target, so it is a disclosed post-C1 control file, not a frozen C1 statement file); the frozen counts (308 non-root
modules at SG30_D, 5804 distinct old public names and 5814 (name, module) records in the effective SG-30 run
audit logs/sg30_run1/audit.log) are checked as sets.  The verified commit must be an explicit 40-hex SHA
equal to the current HEAD.  Every git invocation FAILS CLOSED on a non-zero exit status.

Usage: python3 -I scripts/sg31_identity.py <sg30 audit.log> <sg31 audit.log> <V (40 hex)> [<sg29 audit.log>]
       python3 -I scripts/sg31_identity.py --git-negative-control
"""
import importlib.util, os, re, subprocess, sys, datetime
sys.dont_write_bytecode = True  # do not leave __pycache__ in scripts/
BASE = "823bebe6ab01a71b72e49889bcdc3bab8de516b2"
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
    print("# SG-31 identity script: git failure-closed negative control with an invalid ref")
    bad = "no-such-ref-sg31-negative-control"
    p = subprocess.run(["git", "rev-parse", bad], capture_output=True, text=True)
    print(f"## git rev-parse {bad}: exit={p.returncode} stderr={p.stderr.strip().splitlines()[0][:160] if p.stderr.strip() else ''}")
    # the same call through the fail-closed wrapper must terminate with status 3
    q = subprocess.run([sys.executable, "-I", os.path.abspath(__file__), "/dev/null", "/dev/null", "0" * 40],
                       capture_output=True, text=True)
    print(f"## wrapper run with invalid ref: exit={q.returncode} (expect 3, non-zero)")
    print(f"## wrapper stderr tail: {q.stderr.strip().splitlines()[-1][:160] if q.stderr.strip() else ''}")
    good = p.returncode != 0 and q.returncode == 3
    print("GIT-NEGATIVE-CONTROL VERDICT: " + ("PASS" if good else "FAIL"))
    sys.exit(0 if good else 1)

target = sys.argv[3]
ok = True
print(f"# SG-31 identity checks (generated {datetime.datetime.now().astimezone().isoformat(timespec='seconds')})")
if not re.fullmatch(r"[0-9a-f]{40}", target):
    print(f"## verified commit argument {target!r} is not an explicit 40-hex SHA (HEAD/short ids refused)")
    print("IDENTITY VERDICT: FAIL"); sys.exit(1)
resolved = git("rev-parse", "--verify", target + "^{commit}").strip()
head_now = git("rev-parse", "HEAD").strip()
print(f"## base delivery head {BASE}, explicit verified commit V {resolved}, current HEAD {head_now} (expect HEAD == V)")
ok &= resolved == target and head_now == target
d = git("diff", "--stat", BASE, target, "--", "lakefile.toml", "lake-manifest.json", "lean-toolchain", "CLAUDE.md")
print("## configs lakefile.toml lake-manifest.json lean-toolchain and CLAUDE.md (expect empty diff)"); print(d, end="")
ok &= d == ""
base_audit = [f for f in git("ls-tree", "-r", "--name-only", BASE, "--", "audit").splitlines()]
d = git("diff", "--stat", BASE, target, "--", *base_audit)
print(f"## all {len(base_audit)} audit files present at BASE (SG-01 … SG-29R; expect empty diff)"); print(d, end="")
ok &= d == ""
# The SG-27 audits are NEW files: they must not exist at BASE and must exist at the target.  Only
# files that exist at BASE belong in the "expect empty diff" list above; listing a new file there
# makes the diff non-empty by construction and the check can never pass.
NEW_AUDITS = ["audit/SG31Audit.lean", "audit/SG31Expected.lean", "audit/SG3107Audit.lean", "audit/P07PlusExpected.lean"]
print("## SG-31 audit files (expect: absent at BASE, present at target)")
for f in NEW_AUDITS:
    at_base = subprocess.run(["git", "cat-file", "-e", f"{BASE}:{f}"],
                             capture_output=True).returncode == 0
    at_target = subprocess.run(["git", "cat-file", "-e", f"{target}:{f}"],
                               capture_output=True).returncode == 0
    verdict = "new" if (not at_base and at_target) else (
        "PRE-EXISTING AT BASE" if at_base else "MISSING AT TARGET")
    ok &= verdict == "new"
    print(f"{f}: {verdict}")
print("## SG-31 naming controls (expect: these names must be absent at BASE too)")
for f in ["audit/SG31Nope.lean", "audit/SG31Types.lean"]:
    at_base = subprocess.run(["git", "cat-file", "-e", f"{BASE}:{f}"],
                             capture_output=True).returncode == 0
    ok &= not at_base
    print(f"{f}: {'PRESENT AT BASE (unexpected)' if at_base else 'absent OK'}")
# every script present at BASE is byte identical at the target (new scripts are sg31_* only)
d = git("diff", "--name-status", BASE, target, "--", "scripts")
def _new_ok(p): return p.startswith("scripts/sg31_") or p.startswith("scripts/p07plus_") or p == "scripts/gen_types_appendix_sg31.py"
bad_scripts = [l for l in d.splitlines() if not (l.startswith("A\t") and _new_ok(l.split("\t", 1)[1]))]
print(f"## scripts: changes vs BASE other than new scripts/sg31_* files: {len(bad_scripts)} (expect 0)")
for l in bad_scripts: print(f"SCRIPT CHANGED {l}")
ok &= not bad_scripts
print("## pre-existing library modules (SG-31 freezes every non-root module BYTE identical; root: imports added only)")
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
        verdict = f"PRE-EXISTING FILE CHANGED (status {st}; SG-31 expects byte identity)"
        ok &= False
    print(f"{st} {path}: {verdict}")
print(f"## new library modules: {len(added_mods)} {added_mods}")
same = [f for f in base_mods if git("rev-parse", f"{BASE}:{f}") == git("rev-parse", f"{target}:{f}")]
print(f"## non-root modules byte identical (same blob) at target: {len(same)} of {len(base_mods)} (expect all)")
ok &= len(same) == len(base_mods) and len(base_mods) > 0
print(f"## frozen count: {len(base_mods)} non-root modules at BASE (SG-30 delivery SG30_D, expected 308) -> {'OK' if len(base_mods) == 308 else 'MISMATCH'}")
ok &= len(base_mods) == 308
# C1 discipline (SG-31): the SG-31 statement files are byte identical to their pre-proof revision
for spec, rev in [("SingularityLab/Geometry/SG31Spec.lean", "e622c20"),
                  ("SingularityLab/Geometry/P07PlusSpec.lean", "e622c20")]:
    c1_blob, tgt_blob = git("rev-parse", f"{rev}:{spec}").strip(), git("rev-parse", f"{target}:{spec}").strip()
    print(f"## statement file {spec}: revision {rev} blob {c1_blob}, target blob {tgt_blob} (expect equal)")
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
print(f"## module-owned public names outside the SingularityLab prefix: SG-30 {len(ext_old)} {ext_old}, SG-31 {len(ext_new)} {ext_new}")
print(f"## public constants by module ownership (distinct names; auto-generated equation lemmas `*.eq_1` realised in several modules count once): "
      f"SG-30 audit {len(old)}, SG-31 audit {len(new)}, common {len(common)}, new {len(set(new) - set(old))}")
print(f"## frozen count: {len(old)} distinct old public names (SG-30 run1 audit, expected 5804) -> {'OK' if len(old) == 5804 else 'MISMATCH'}")
ok &= len(old) == 5804
old_pairs = {(n, m) for n, ms in oldmod.items() for m in ms}
new_pairs = {(n, m) for n, ms in newmod.items() for m in ms}
lost_pairs = sorted(old_pairs - new_pairs)
print(f"## frozen count: {len(old_pairs)} old (name, module) public records (SG-30 run1 audit, expected 5814) -> {'OK' if len(old_pairs) == 5814 else 'MISMATCH'}; old records absent from the SG-31 audit: {len(lost_pairs)} (expect 0)")
for n, m in lost_pairs: print(f"LOST RECORD {n} @ {m}")
ok &= len(old_pairs) == 5814 and not lost_pairs
grown = sorted(n for n in set(old) & set(new) if newmod[n] - oldmod[n])
print(f"## old public names whose owner-module set GREW (new modules realise the same name; disclosed, not hidden): {len(grown)}")
for n in grown: print(f"OWNER-SET GREW {n}: {sorted(oldmod[n])} -> {sorted(newmod[n])}")
print(f"## common constants with changed printed type: {len(changed)} (expect 0)")
for n in changed: print(f"CHANGED {n}")
print(f"## constants of the SG-30 audit absent from the SG-31 audit: {len(removed)} (expect 0)")
for n in removed: print(f"ABSENT {n}")
added = sorted(set(new) - set(old))
print(f"## new public constants in the SG-31 audit: {len(added)}")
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
    print(f"## single-module visibility vs {label}: {len(names)} public constants, {len(absent)} absent from the sg31 audit (expect 0), "
          f"{len(moved)} (name, {label} module) pairs whose declaring module changed, {len(viol)} not visible from the {label} module alone (expect 0)")
    for n, m, nm in moved: print(f"MOVED {n}: {m} -> {nm} ({'NOT VISIBLE' if (n, m, nm) in viol else 'VISIBLE'})")
    for n in absent: print(f"ABSENT {n}")
    return not viol and not absent
vis = visibility("sg30", oldmod)
if len(sys.argv) > 4:
    _, sg26mod = entries(sys.argv[4])
    vis &= len(sg26mod) > 0 and visibility("sg29", sg26mod)
ok &= not changed and not removed and vis and len(old) > 0
print("IDENTITY VERDICT: " + ("PASS" if ok else "FAIL"))
sys.exit(0 if ok else 1)
