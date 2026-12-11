#!/usr/bin/env python3
"""SG-05 identity checks against the SG-04 delivery head c1ce26b.

Usage: python3 -I scripts/sg05_identity.py <sg04 audit.log> <sg05 audit.log> <verified-commit>
Reports: config diffs (expect empty); SG-01/02/03/04 audit files and SG-04 expected-failure /
Chain.noConfusion files (expect unchanged); pre-existing library modules modified in SG-05,
classified as documentation-only (code identical once comments and string literals are blanked)
or code-changed (SG-05 refactors: proofs moved into averaged / NCC versions, old statements kept as
corollaries) — reported, not failed; printed types of every public constant present in both
audits (expect identical) and constants of the SG-04 audit absent from the SG-05 audit (expect
none).  Exit status 1 if any expectation fails.
"""
import importlib.util, os, re, subprocess, sys, datetime
sys.dont_write_bytecode = True  # do not leave __pycache__ in scripts/
BASE = "c1ce26be5330336061481450f081e63f790c9109"
here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("lean_source_scan", os.path.join(here, "lean_source_scan.py"))
scan = importlib.util.module_from_spec(spec); spec.loader.exec_module(scan)
def git(*a): return subprocess.run(["git", *a], capture_output=True, text=True).stdout
target = sys.argv[3]
ok = True
print(f"# SG-05 identity checks (generated {datetime.datetime.now().astimezone().isoformat(timespec='seconds')})")
print(f"## base delivery head {BASE}, verified commit {git('rev-parse', target).strip()}")
d = git("diff", "--stat", BASE, target, "--", "lakefile.toml", "lake-manifest.json", "lean-toolchain")
print("## configs lakefile.toml lake-manifest.json lean-toolchain (expect empty diff)"); print(d, end="")
ok &= d == ""
d = git("diff", "--stat", BASE, target, "--", "audit/SingularityLabAudit.lean", "audit/SG02Audit.lean", "audit/SG03Audit.lean",
        "audit/SG04Audit.lean", "audit/SG04ChainNoConfusion.lean", "audit/SG04ExpectedFailure.lean")
print("## audit files of SG-01 … SG-04 (expect empty diff)"); print(d, end="")
ok &= d == ""
print("## pre-existing library modules modified in SG-05 (code compared with comments/strings blanked; code changes are reported, see review/SG05_SOURCE_DIFF.patch)")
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
        verdict = "documentation only (code identical)" if norm(a) == norm(b) else "code changed (SG-05 refactor; old public types checked below)"
    print(f"M {path}: {verdict}")
pat = re.compile(r'^\[(SingularityLab[^\]]*)\] (\w+) (SingularityLab\.\S+) :\n(.*?)\n(?:  elisions: .*?\n)?  axioms: (.*?)\n(?=\[|SG-)', re.S | re.M)
def types(path):
    return {n: ty for _, _, n, ty, _ in pat.findall(open(path, encoding="utf-8").read())}
old, new = types(sys.argv[1]), types(sys.argv[2])
common = sorted(set(old) & set(new))
changed = [n for n in common if old[n] != new[n]]
removed = sorted(set(old) - set(new))
print(f"## public constants (distinct names; auto-generated equation lemmas `*.eq_1` realised in several modules count once): "
      f"sg04 audit {len(old)}, sg05 audit {len(new)}, common {len(common)}, new {len(set(new) - set(old))}")
print(f"## common constants with changed printed type: {len(changed)} (expect 0)")
for n in changed: print(f"CHANGED {n}")
print(f"## constants of the sg04 audit absent from the sg05 audit: {len(removed)} (expect 0)")
for n in removed: print(f"ABSENT {n}")
added = sorted(set(new) - set(old))
print(f"## new public constants in the sg05 audit: {len(added)}")
for n in added: print(f"NEW {n}")
ok &= not changed and not removed and len(old) > 0
print("IDENTITY VERDICT: " + ("PASS" if ok else "FAIL"))
sys.exit(0 if ok else 1)
