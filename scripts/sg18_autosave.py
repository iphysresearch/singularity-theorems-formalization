#!/usr/bin/env python3
"""SG-18 autosave (derived from frozen sg17_autosave.py, which stays unchanged): raw-byte snapshot +
receipt of the handoff files (no network, no git writes) PLUS a semantic gate on the current section.

usage: python3 -I scripts/sg18_autosave.py <event> [extra notes paths...]

Copies the current bytes of notes/SG_HANDOFF.md, notes/SG_PROGRESS.md, notes/CROSS_PROJECT_LOG.md
(plus any extra paths actually updated at this checkpoint) into history/autosave/<YYYYmmdd_HHMMSS>/
(new directory, created exclusively), re-reads source and snapshot in Python AND checks each pair
with the external tools `cmp`, `sha256sum`, `wc -c`; writes receipt.json (time, event, HEAD,
`git status --short`, per-file bytes/SHA-256/identity and the tool outputs).  The receipt never
contains its own hash.  Exit 0 only if every snapshot is byte-identical to its source.

Printed read-back (taken from the snapshot bytes, which are byte-identical to the source): the
first status line of SG_HANDOFF.md and the NEWEST `### ` subsection of its first `## ` section
(at most 40 lines).  Full files are never printed; raw-byte identity is not "model read the file".

Semantic gate (SG18 AUTO_HANDOFF requirement; byte identity does not replace it): the first `## `
section of SG_HANDOFF.md must be the SG-18 section, the status line must name SG-18, the section must
carry the SG18 goal/status anchors, and SG16-only scientific markers (ANEC, q₃, controlQ, 07eee86,
37→42) may appear only inside the explicitly labelled `### SG-17 交接更正` subsection.  The gate
result is written to the receipt; exit 0 requires bytes AND semantics.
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


ANCHORS = ["C³ 局部坐标映射", "LorentzMetricC2", "P-03 OPEN", "P-07+=OPEN"]
STALE = ["ANEC", "q₃", "controlQ", "07eee86", "37→42"]


def semantic_gate(path):
    with open(path, "rb") as fh:
        lines = fh.read().decode("utf-8").splitlines()
    status = next((l for l in lines if l.startswith("**当前状态")), "")
    cur = next((i for i, l in enumerate(lines) if l.startswith("## ")), None)
    res = {"status_names_SG18": "SG-18" in status, "first_section_SG18": False,
           "anchors_missing": [], "stale_outside_correction": []}
    if cur is not None:
        end = next((i for i in range(cur + 1, len(lines)) if lines[i].startswith("## ")), len(lines))
        res["first_section_SG18"] = lines[cur].startswith("## SG-18")
        body = lines[cur:end]
        text = "\n".join(body)
        res["anchors_missing"] = [a for a in ANCHORS if a not in text]
        in_corr = False
        for k, l in enumerate(body):
            if l.startswith("### "):
                in_corr = l.startswith("### SG-17 交接更正")
            if not in_corr:
                for m in STALE:
                    if m in l:
                        res["stale_outside_correction"].append([cur + k + 1, m])
    res["pass"] = (res["status_names_SG18"] and res["first_section_SG18"]
                   and not res["anchors_missing"] and not res["stale_outside_correction"])
    return res


def main():
    if len(sys.argv) < 2:
        print("usage: sg18_autosave.py <event> [paths...]", file=sys.stderr)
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
    sem = semantic_gate(os.path.join(out, "SG_HANDOFF.md"))
    ok = ok and sem["pass"]
    receipt = {
        "semantic_gate": sem,
        "time": now.isoformat(timespec="seconds"),
        "event": event,
        "head": git("rev-parse", "HEAD").strip(),
        "status": git("status", "--short").splitlines(),
        "files": files,
    }
    with open(os.path.join(out, "receipt.json"), "x") as fh:
        json.dump(receipt, fh, indent=2, ensure_ascii=False)
        fh.write("\n")
    print("SEMANTIC:", json.dumps(sem, ensure_ascii=False))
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
