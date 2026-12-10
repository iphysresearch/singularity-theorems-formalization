#!/usr/bin/env python3
"""SG-21 exact list of tracked log files of a commit that the SG-21 core does NOT ship (new file, derived
from the frozen sg20_omitted_logs.py).

Usage: python3 -I scripts/sg21_omitted_logs.py <commit> <run-tag> <out.tsv> [<previous core zip> <its sha256>]...

Shipped log paths (must match scripts/sg21_package.py PATHS): logs/<tag>/, logs/<tag>.integrity.json,
logs/<tag>.console.log, logs/sg21_run*/ (+ .integrity.json, + .console.log), logs/sg21_dev/,
logs/sg20_run2/ (+ .integrity.json), logs/sg19_run1/ (+ .integrity.json).  Every other tracked file under logs/ at <commit> is listed with its
SHA-256 and bytes, and for each supplied previous core ZIP (whose real SHA-256 must equal the given
value, else the tool aborts) whether a member with the same relative path AND identical bytes exists.
Rows not found in any previous core are located by the Git path at <commit>.  Read-only; writes only
<out.tsv> (created exclusively).  Nothing is claimed about files that are not listed.
"""
import hashlib, os, re, subprocess, sys, zipfile
commit, tag, out = sys.argv[1:4]
prev = sys.argv[4:]
if len(prev) % 2: sys.exit("previous cores must be given as <zip> <sha256> pairs")
def git(*a, binary=False):
    r = subprocess.run(["git", *a], capture_output=True)
    if r.returncode != 0: sys.exit(f"git {' '.join(a)} failed: {r.stderr.decode()}")
    return r.stdout if binary else r.stdout.decode()
commit = git("rev-parse", commit).strip()
files = [f for f in git("ls-tree", "-r", "--name-only", commit, "--", "logs").splitlines() if f]
def shipped(f):
    top = f.split("/")[1]
    keep = {tag, "sg21_dev", "sg20_run2", "sg19_run1"}
    if re.fullmatch(r"sg21_run\d+", top): return True
    if top in keep and f.count("/") >= 2: return True
    if top == f"{tag}.console.log" or re.fullmatch(r"sg21_run\d+\.console\.log", top): return True
    return top in {f"{t}.integrity.json" for t in keep} or bool(re.fullmatch(r"sg21_run\d+\.integrity\.json", top))
cores = []
for i in range(0, len(prev), 2):
    zp, want = prev[i], prev[i + 1]
    data = open(zp, "rb").read()
    got = hashlib.sha256(data).hexdigest()
    if got != want: sys.exit(f"previous core {zp}: sha256 {got} != {want}")
    z = zipfile.ZipFile(zp)
    root = z.namelist()[0].split("/")[0]
    idx = {n[len(root) + 1:]: n for n in z.namelist()}
    cores.append((os.path.basename(zp), got, z, idx))
rows = []; found = 0
for f in files:
    if shipped(f): continue
    b = git("show", f"{commit}:{f}", binary=True)
    h = hashlib.sha256(b).hexdigest()
    loc = []
    for name, csha, z, idx in cores:
        if f in idx and hashlib.sha256(z.read(idx[f])).hexdigest() == h:
            loc.append(f"{name}@{csha[:16]}")
    if loc: found += 1
    rows.append(f"{f}\t{h}\t{len(b)}\t{';'.join(loc) if loc else 'git:' + commit[:12] + ':' + f}")
with open(out, "x", encoding="utf-8") as fh:
    fh.write(f"# SG-21 omitted logs at {commit}: {len(rows)} tracked files under logs/ not shipped in the SG-21 core\n")
    fh.write(f"# previous cores checked (real sha256): {[(c[0], c[1]) for c in cores]}\n")
    fh.write(f"# {found} rows have byte-identical members in a previous core; {len(rows) - found} are located only by the Git path\n")
    fh.write("path\tsha256\tbytes\tlocation\n")
    fh.write("\n".join(rows) + "\n")
print(f"omitted={len(rows)} in_previous_core={found} git_only={len(rows) - found} out={out}")
