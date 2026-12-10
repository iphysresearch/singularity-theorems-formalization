#!/usr/bin/env python3
"""SG-03 identity checks against the SG-02 closeout delivery head 0879ba0.

Usage: python3 -I scripts/sg03_identity.py <sg02c audit.log> <sg03 audit.log> > review/SG03_IDENTITY_CHECKS.txt
Reports: config diffs (expect empty); audit files of SG-01/SG-02 (expect unchanged); pre-existing
library modules modified by SG-03; and the printed types of the four SG-02 theorems whose C1
strengthenings were added in SG-03 (expect identical before/after).
"""
import re, subprocess, sys, datetime
BASE = "0879ba0"
def git(*a): return subprocess.run(["git", *a], capture_output=True, text=True).stdout
head = git("rev-parse", "HEAD").strip()
print(f"# SG-03 identity checks (generated {datetime.datetime.now().astimezone().isoformat(timespec='seconds')})")
print(f"## base delivery head {BASE}, current HEAD {head}")
print("## configs lakefile.toml lake-manifest.json lean-toolchain (expect empty diff)")
print(git("diff", "--stat", BASE, "HEAD", "--", "lakefile.toml", "lake-manifest.json", "lean-toolchain"), end="")
print("## audit files of SG-01/SG-02 (expect empty diff)")
print(git("diff", "--stat", BASE, "HEAD", "--", "audit/SingularityLabAudit.lean", "audit/SG02Audit.lean"), end="")
print("## pre-existing library modules modified by SG-03 (M entries; A entries are new SG-03 modules)")
print(git("diff", "--name-status", BASE, "HEAD", "--", "SingularityLab", "SingularityLab.lean"), end="")
pat = re.compile(r'\[(SingularityLab[^\]]*)\] (\w+) (SingularityLab\.\S+) :\n(.*?)\n  axioms: (.*?)\n(?=\[SingularityLab|SG-AUDIT)', re.S)
def types(path):
    return {n: (ty, ax) for _, _, n, ty, ax in pat.findall(open(path, encoding="utf-8").read())}
old, new = types(sys.argv[1]), types(sys.argv[2])
print("## SG-02 theorems with C1 strengthenings: printed type before (sg02c) / after (sg03) (expect identical)")
P = "SingularityLab.Geometry.LorentzSpacetime."
for n in ["exists_longer_pw", "not_maximal_of_conjugate", "exists_timelike_pw_null", "timelike_of_conjugate_null"]:
    a, b = old.get(P + n), new.get(P + n)
    verdict = "IDENTICAL" if a is not None and a == b else ("MISSING" if a is None or b is None else "DIFFERENT")
    print(f"{P + n}: {verdict}")
common = sorted(set(old) & set(new))
changed = [n for n in common if old[n][0] != new[n][0]]
print(f"## all constants present in both audits: {len(common)}; printed type changed: {len(changed)}")
for n in changed: print(f"CHANGED {n}")
removed = sorted(set(old) - set(new))
print(f"## constants of the sg02c audit absent from the sg03 audit: {len(removed)}")
for n in removed: print(f"ABSENT {n}")
