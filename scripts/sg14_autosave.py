#!/usr/bin/env python3
"""SG-14 autosave (copy of sg13_autosave.py; snapshot/receipt behaviour unchanged; adds a short read-back summary): raw-byte snapshot + receipt of the handoff files (no network, no git writes).

usage: python3 -I scripts/sg14_autosave.py <event> [extra notes paths...]

Copies the current bytes of notes/SG_HANDOFF.md, notes/SG_PROGRESS.md, notes/CROSS_PROJECT_LOG.md
(plus any extra paths) into history/autosave/<YYYYmmdd_HHMMSS>/ (new directory, created
exclusively), re-reads both the original and the snapshot, and writes receipt.json with the time,
event, HEAD, `git status --short`, and per-file bytes/SHA-256/identity.  The receipt never contains
its own hash.  Exit code 0 only if every snapshot is byte-identical to its source.

Read-back summary printed after the receipt line (from the snapshot bytes, which are compared
byte-for-byte with the source): the first status line of SG_HANDOFF.md and its latest `### `
subsection (at most 40 lines).  The full files are never printed.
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


def git(*args):
    return subprocess.run(["git", "-C", ROOT, *args], capture_output=True, text=True,
                          check=True).stdout


def main():
    if len(sys.argv) < 2:
        print("usage: sg14_autosave.py <event> [paths...]", file=sys.stderr)
        return 2
    event = sys.argv[1]
    paths = BASE + [p for p in sys.argv[2:] if p not in BASE]
    now = datetime.datetime.now(datetime.timezone(datetime.timedelta(hours=8)))
    out = os.path.join(ROOT, "history", "autosave", now.strftime("%Y%m%d_%H%M%S"))
    os.mkdir(out)  # exclusive: fails if it exists
    files = {}
    ok = True
    for rel in paths:
        with open(os.path.join(ROOT, rel), "rb") as fh:
            data = fh.read()
        dst = os.path.join(out, os.path.basename(rel))
        with open(dst, "xb") as fh:
            fh.write(data)
        with open(dst, "rb") as fh:
            snap = fh.read()
        with open(os.path.join(ROOT, rel), "rb") as fh:
            again = fh.read()
        same = snap == data == again
        ok = ok and same
        files[rel] = {"bytes": len(data), "sha256": sha(data), "snapshot_identical": same}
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
    print(json.dumps({"dir": os.path.relpath(out, ROOT), "ok": ok,
                      "files": {k: [v["bytes"], v["sha256"]] for k, v in files.items()}},
                     ensure_ascii=False))
    with open(os.path.join(out, "SG_HANDOFF.md"), "rb") as fh:
        lines = fh.read().decode("utf-8").splitlines()
    status = next((l for l in lines if l.startswith("**当前状态")), lines[0] if lines else "")
    print("STATUS:", status[:300])
    cur = next((i for i, l in enumerate(lines) if l.startswith("## ")), None)
    end = next((i for i in range(cur + 1, len(lines)) if lines[i].startswith("## ")), len(lines)) if cur is not None else 0
    subs = [i for i in range(cur or 0, end) if lines[i].startswith("### ")]
    if subs:
        print("\n".join(lines[subs[-1]:end][:40]))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
