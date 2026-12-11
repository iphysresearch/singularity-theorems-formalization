#!/usr/bin/env python3
"""SG-06 identity checks against the SG-05 delivery head 3659e30.

Usage: python3 -I scripts/sg06_identity.py <sg05 audit.log> <sg06 audit.log> <verified-commit> [<sg04 audit.log>]
Reports: config diffs (expect empty); SG-01 … SG-05 audit files and SG-04 expected-failure /
Chain.noConfusion files (expect unchanged); pre-existing library modules modified in SG-06,
classified as documentation-only (code identical once comments and string literals are blanked)
or code-changed (SG-06: SG-04 proof restored in TidalVanish, SG-05 corollary renamed, EFut proofs
split into curvature-free lemmas) — reported, not failed; printed types of every public constant
present in both audits (expect identical); constants of the SG-05 audit absent from the SG-06
audit (expect none); and **single-module visibility** (SG-05 review §5.1): for every public
constant of the SG-05 audit, declared there in module M, its SG-06 declaring module must lie in the
import closure of M (computed from the `import` lines of the verified commit), so that importing M
alone still exposes it (expect no violation); with the optional SG-04 audit log the same visibility
check is run for every public constant of the SG-04 audit (the layer SG-05 broke for
`tidal_eq_zero_of_index_nonneg`).  Exit status 1 if any expectation fails.
"""
import importlib.util, os, re, subprocess, sys, datetime
sys.dont_write_bytecode = True  # do not leave __pycache__ in scripts/
BASE = "3659e30e9385d7f48ac8a30564c031c41b6b6af0"
here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("lean_source_scan", os.path.join(here, "lean_source_scan.py"))
scan = importlib.util.module_from_spec(spec); spec.loader.exec_module(scan)
def git(*a): return subprocess.run(["git", *a], capture_output=True, text=True).stdout
target = sys.argv[3]
ok = True
print(f"# SG-06 identity checks (generated {datetime.datetime.now().astimezone().isoformat(timespec='seconds')})")
print(f"## base delivery head {BASE}, verified commit {git('rev-parse', target).strip()}")
d = git("diff", "--stat", BASE, target, "--", "lakefile.toml", "lake-manifest.json", "lean-toolchain")
print("## configs lakefile.toml lake-manifest.json lean-toolchain (expect empty diff)"); print(d, end="")
ok &= d == ""
d = git("diff", "--stat", BASE, target, "--", "audit/SingularityLabAudit.lean", "audit/SG02Audit.lean", "audit/SG03Audit.lean",
        "audit/SG04Audit.lean", "audit/SG04ChainNoConfusion.lean", "audit/SG04ExpectedFailure.lean", "audit/SG05Audit.lean")
print("## audit files of SG-01 … SG-05 (expect empty diff)"); print(d, end="")
ok &= d == ""
print("## pre-existing library modules modified in SG-06 (code compared with comments/strings blanked; code changes are reported, see review/SG06_SOURCE_DIFF.patch)")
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
        verdict = "documentation only (code identical)" if norm(a) == norm(b) else "code changed (SG-06 refactor; old public types checked below)"
    print(f"M {path}: {verdict}")
pat = re.compile(r'^\[(SingularityLab[^\]]*)\] (\w+) (SingularityLab\.\S+) :\n(.*?)\n(?:  elisions: .*?\n)?  axioms: (.*?)\n(?=\[|SG-)', re.S | re.M)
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
print(f"## public constants (distinct names; auto-generated equation lemmas `*.eq_1` realised in several modules count once): "
      f"sg05 audit {len(old)}, sg06 audit {len(new)}, common {len(common)}, new {len(set(new) - set(old))}")
print(f"## common constants with changed printed type: {len(changed)} (expect 0)")
for n in changed: print(f"CHANGED {n}")
print(f"## constants of the sg05 audit absent from the sg06 audit: {len(removed)} (expect 0)")
for n in removed: print(f"ABSENT {n}")
added = sorted(set(new) - set(old))
print(f"## new public constants in the sg06 audit: {len(added)}")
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
    print(f"## single-module visibility vs {label}: {len(names)} public constants, {len(absent)} absent from the sg06 audit (expect 0), "
          f"{len(moved)} (name, {label} module) pairs whose declaring module changed, {len(viol)} not visible from the {label} module alone (expect 0)")
    for n, m, nm in moved: print(f"MOVED {n}: {m} -> {nm} ({'NOT VISIBLE' if (n, m, nm) in viol else 'VISIBLE'})")
    for n in absent: print(f"ABSENT {n}")
    return not viol and not absent
vis = visibility("sg05", oldmod)
if len(sys.argv) > 4:
    _, sg04mod = entries(sys.argv[4])
    vis &= len(sg04mod) > 0 and visibility("sg04", sg04mod)
ok &= not changed and not removed and vis and len(old) > 0
print("IDENTITY VERDICT: " + ("PASS" if ok else "FAIL"))
sys.exit(0 if ok else 1)
