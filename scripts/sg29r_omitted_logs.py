#!/usr/bin/env python3
"""SG-29R exact list of tracked log files of a commit that the SG-29R core does NOT ship (new file, derived
from the frozen scripts/sg29_omitted_logs.py, which stays unchanged).

SG-29 review: the SG-29 table (12051 rows) contained 772 paths that were in fact members, because the table
and the packager used separate hand-written path lists.  Here the member predicate is imported from
scripts/sg29r_paths.py, the module the packager uses, so the table is "all tracked logs/ files minus the
members" by construction; the packager additionally enforces set equality and an empty intersection.

Usage: python3 -I scripts/sg29r_omitted_logs.py <commit> <run-tag> <out.tsv> [<previous core zip> <its sha256>]...
For each row: path, SHA-256, bytes, and the previous core (real SHA-256 checked) holding a member with the
same relative path and identical bytes, else the Git path at <commit>.  Read-only; writes only <out.tsv>
(created exclusively).  Nothing is claimed about files that are not listed.
"""
import hashlib, importlib.util, os, subprocess, sys, zipfile
sys.dont_write_bytecode = True
_sp = importlib.util.spec_from_file_location(
    "sg29r_paths", os.path.join(os.path.dirname(os.path.abspath(__file__)), "sg29r_paths.py"))
P = importlib.util.module_from_spec(_sp); _sp.loader.exec_module(P)
commit, tag, out = sys.argv[1:4]
prev = sys.argv[4:]
if len(prev) % 2: sys.exit("previous cores must be given as <zip> <sha256> pairs")
def git(*a, binary=False):
    r = subprocess.run(["git", *a], capture_output=True)
    if r.returncode != 0: sys.exit(f"git {' '.join(a)} failed: {r.stderr.decode()}")
    return r.stdout if binary else r.stdout.decode()
commit = git("rev-parse", commit).strip()
log_names = set(git("ls-tree", "--name-only", f"{commit}:logs").splitlines())
prefixes = P.shipped_prefixes(tag, log_names)
files = [f for f in git("ls-tree", "-r", "--name-only", commit, "--", "logs").splitlines() if f]
cores = []
for i in range(0, len(prev), 2):
    zp, want = prev[i], prev[i + 1]
    with open(zp, "rb") as fh:
        got = hashlib.sha256(fh.read()).hexdigest()
    if got != want: sys.exit(f"previous core {zp}: sha256 {got} != {want}")
    z = zipfile.ZipFile(zp)
    root = z.namelist()[0].split("/")[0]
    idx = {n[len(root) + 1:]: n for n in z.namelist()}
    cores.append((os.path.basename(zp), got, z, idx))
rows = []; found = 0; members = 0
for f in files:
    if P.is_member(f, prefixes):
        members += 1
        continue
    b = git("show", f"{commit}:{f}", binary=True)
    h = hashlib.sha256(b).hexdigest()
    loc = []
    for name, csha, z, idx in cores:
        if f in idx and hashlib.sha256(z.read(idx[f])).hexdigest() == h:
            loc.append(f"{name}@{csha[:16]}")
    if loc: found += 1
    rows.append(f"{f}\t{h}\t{len(b)}\t{';'.join(loc) if loc else 'git:' + commit[:12] + ':' + f}")
with open(out, "x", encoding="utf-8") as fh:
    fh.write(f"# SG-29R omitted logs at {commit}: {len(rows)} tracked files under logs/ not shipped in the SG-29R core "
             f"(member predicate: scripts/sg29r_paths.py; {members} tracked logs/ files are members)\n")
    fh.write(f"# previous cores checked (real sha256): {[(c[0], c[1]) for c in cores]}\n")
    fh.write(f"# {found} rows have byte-identical members in a previous core; {len(rows) - found} are located only by the Git path\n")
    fh.write("path\tsha256\tbytes\tlocation\n")
    fh.write("\n".join(rows) + ("\n" if rows else ""))
print(f"omitted={len(rows)} members={members} in_previous_core={found} git_only={len(rows) - found} out={out}")
