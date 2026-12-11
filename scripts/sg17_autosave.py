#!/usr/bin/env python3
"""SG-17 autosave (derived from sg16_autosave.py): raw-byte snapshot + receipt of the handoff files
(no network, no git writes).

usage: python3 -I scripts/sg17_autosave.py <event> [extra notes paths...]

Copies the current bytes of notes/SG_HANDOFF.md, notes/SG_PROGRESS.md, notes/CROSS_PROJECT_LOG.md
(plus any extra paths actually updated at this checkpoint) into history/autosave/<YYYYmmdd_HHMMSS>/
(new directory, created exclusively), re-reads source and snapshot in Python AND checks each pair
with the external tools `cmp`, `sha256sum`, `wc -c`; writes receipt.json (time, event, HEAD,
`git status --short`, per-file bytes/SHA-256/identity and the tool outputs).  The receipt never
contains its own hash.  Exit 0 only if every snapshot is byte-identical to its source.

Printed read-back (taken from the snapshot bytes, which are byte-identical to the source): the
first status line of SG_HANDOFF.md and the NEWEST `### ` subsection of its first `## ` section
(at most 40 lines).  Full files are never printed; raw-byte identity is not "model read the file".
"""
import datetime
import hashlib
import json
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BASE = ["notes/SG_HANDOFF.md", "notes/SG_PROGRESS.md", "notes/CROSS_PROJECT_LOG.md"]


def sha(b):
    return hashlib.sha256(b).hexdigest()


def run(*args):
    return subprocess.run(list(args), capture_output=True, text=True, cwd=ROOT)


def git(*args):
    return subprocess.run(["git", "-C", ROOT, *args], capture_output=True, text=True,
                          check=True).stdout


def main():
    if len(sys.argv) < 2:
        print("usage: sg17_autosave.py <event> [paths...]", file=sys.stderr)
        return 2
    event = sys.argv[1]
    paths = BASE + [p for p in sys.argv[2:] if p not in BASE]
    now = datetime.datetime.now(datetime.timezone(datetime.timedelta(hours=8)))
    out = os.path.join(ROOT, "history", "autosave", now.strftime("%Y%m%d_%H%M%S"))
    os.mkdir(out)  # exclusive: fails if it exists
    files = {}
    ok = True
    for rel in paths:
        src = os.path.join(ROOT, rel)
        with open(src, "rb") as fh:
            data = fh.read()
        dst = os.path.join(out, os.path.basename(rel))
        with open(dst, "xb") as fh:
            fh.write(data)
        with open(dst, "rb") as fh:
            snap = fh.read()
        with open(src, "rb") as fh:
            again = fh.read()
        c = run("cmp", src, dst)
        s1 = run("sha256sum", src).stdout.split()[0]
        s2 = run("sha256sum", dst).stdout.split()[0]
        w1 = int(run("wc", "-c", src).stdout.split()[0])
        w2 = int(run("wc", "-c", dst).stdout.split()[0])
        same = (snap == data == again and c.returncode == 0 and s1 == s2 == sha(data)
                and w1 == w2 == len(data))
        ok = ok and same
        files[rel] = {"bytes": len(data), "sha256": sha(data), "snapshot_identical": same,
                      "cmp_rc": c.returncode, "sha256sum": [s1, s2], "wc_c": [w1, w2]}
    receipt = {
        "time": now.isoformat(timespec="seconds"),
        "event": event,
        "head": git("rev-parse", "HEAD").strip(),
        "status": git("status", "--short").splitlines(),
        "files": files,
    }
    with open(os.path.join(out, "receipt.json"), "x") as fh:
        json.dump(receipt, fh, indent=2, ensure_ascii=False)
        fh.write("\n")
    print(json.dumps({"dir": os.path.relpath(out, ROOT), "ok": ok, "n": len(files),
                      "files": {k: [v["bytes"], v["sha256"]] for k, v in files.items()}},
                     ensure_ascii=False))
    with open(os.path.join(out, "SG_HANDOFF.md"), "rb") as fh:
        lines = fh.read().decode("utf-8").splitlines()
    status = next((l for l in lines if l.startswith("**当前状态")), lines[0] if lines else "")
    print("STATUS:", status[:300])
    cur = next((i for i, l in enumerate(lines) if l.startswith("## ")), None)
    if cur is not None:
        end = next((i for i in range(cur + 1, len(lines)) if lines[i].startswith("## ")), len(lines))
        subs = [i for i in range(cur, end) if lines[i].startswith("### ")]
        if subs:
            stop = subs[1] if len(subs) > 1 else end
            print("\n".join(lines[subs[0]:stop][:40]))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
