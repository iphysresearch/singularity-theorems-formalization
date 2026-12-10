#!/usr/bin/env python3
"""SG-26 autosave (new file, derived from frozen sg25_autosave.py by label substitution; sg25 stays unchanged): raw-byte
snapshot + receipt of the handoff files (no network, no git writes) PLUS a semantic gate.

usage: python3 -I scripts/sg26_autosave.py <event> [extra notes paths...]

Copies the current bytes of notes/SG_HANDOFF.md, notes/SG_PROGRESS.md, notes/CROSS_PROJECT_LOG.md,
notes/SG26_DIGEST.md, notes/SG26_AUTOSAVE.md (plus any extra paths actually updated at this checkpoint) into
history/autosave/<YYYYmmdd_HHMMSS>/ (new directory, created exclusively; files created with "x"),
re-reads source and snapshot in Python AND checks each pair with the external tools `cmp`,
`sha256sum`, `wc -c`; writes receipt.json (Asia/Shanghai time, event, HEAD, the complete NUL-safe
`git status --porcelain=v1 -z --untracked-files=all` stdout (escaped) / stderr / exit code, per-file
bytes/SHA-256/identity and tool outputs).  The receipt never contains its own hash.  Exit 0 only if
every snapshot is byte-identical to its source AND the semantic gate passes.

Printed: only identity verdicts, bytes, SHA-256 and the gate summary (file contents never printed).

Semantic gate (byte identity does not replace it), run on the CURRENT SG_HANDOFF.md before any
copy: the first `## ` section must be the SG-26 section, the status line must name SG-26, the
section must carry the SG26 goal/status anchors, and stale markers (older-round C1 ids, over-claim
phrases) must not appear in it.

Index (as in SG-22/SG-23, against the SG-21 "8/9 current-same" situation): BEFORE copying, one line for
this snapshot (time, event, gate verdict, planned file list) is appended to notes/SG26_AUTOSAVE.md,
so the snapshot contains its own index line and every snapshotted file is current-identical at the
end of the run; after writing the receipt the tool re-reads every source and reports the actual
number of current-identical files (`CURRENT_SAME k/n`).
"""
import datetime
import hashlib
import json
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BASE = ["notes/SG_HANDOFF.md", "notes/SG_PROGRESS.md", "notes/CROSS_PROJECT_LOG.md",
        "notes/SG26_DIGEST.md", "notes/SG26_AUTOSAVE.md"]
INDEX = "notes/SG26_AUTOSAVE.md"
ANCHORS = ["指数", "双端点", "C¹", "Gauss", "P-03 OPEN", "P-07+=OPEN"]
# older-round C1 ids (SG-20..SG-25) and over-claim phrases (SG-26 output is a local two-point C¹ exponential inverse + Gauss only)
STALE = ["ANEC", "q₃", "controlQ", "d1e2f43", "ad7a91d", "a3eb00d", "74730dd", "bc5d02c", "63a9a48", "e526409",
         "测地凸已证", "geodesically convex 已证", "局部因果比较已证", "全局逆已证", "全球 inverse 已证",
         "因果关系已证", "聚焦已证", "极限曲线已证", "三触发已证",
         "C2HP 已闭", "完整 C²HP 已闭", "指数映射已证", "共轭点非极大已证", "共轭点非极大性已证",
         "null 非极大已证", "全局 C¹ 已证", "全局C¹已证", "平滑化已证", "normal neighborhood 已证",
         "无界 I 已证"]


def sha(b):
    return hashlib.sha256(b).hexdigest()


def run(*args):
    return subprocess.run(list(args), capture_output=True, text=True, cwd=ROOT)


def semantic_gate(path):
    with open(path, "rb") as fh:
        lines = fh.read().decode("utf-8").splitlines()
    status = next((l for l in lines if l.startswith("**当前状态")), "")
    cur = next((i for i, l in enumerate(lines) if l.startswith("## ")), None)
    res = {"status_names_SG26": "SG-26" in status, "first_section_SG26": False,
           "anchors_missing": [], "stale": []}
    if cur is not None:
        end = next((i for i in range(cur + 1, len(lines)) if lines[i].startswith("## ")), len(lines))
        res["first_section_SG26"] = lines[cur].startswith("## SG-26")
        body = lines[cur:end]
        text = "\n".join(body)
        res["anchors_missing"] = [a for a in ANCHORS if a not in text]
        for k, l in enumerate(body):
            for m in STALE:
                if m in l:
                    res["stale"].append([cur + k + 1, m])
    res["pass"] = (res["status_names_SG26"] and res["first_section_SG26"]
                   and not res["anchors_missing"] and not res["stale"])
    return res


def main():
    if len(sys.argv) < 2:
        print("usage: sg26_autosave.py <event> [paths...]", file=sys.stderr)
        return 2
    event = sys.argv[1]
    paths = BASE + [p for p in sys.argv[2:] if p not in BASE]
    now = datetime.datetime.now(datetime.timezone(datetime.timedelta(hours=8)))
    stamp = now.strftime("%Y%m%d_%H%M%S")
    out = os.path.join(ROOT, "history", "autosave", stamp)
    os.mkdir(out)
    sem = semantic_gate(os.path.join(ROOT, "notes", "SG_HANDOFF.md"))
    idx = os.path.join(ROOT, INDEX)
    if not os.path.exists(idx):
        with open(idx, "x", encoding="utf-8") as fh:
            fh.write("# SG-26 自动保存索引（每行由 scripts/sg26_autosave.py 在快照前追加；"
                     "快照含本行，结论见对应 receipt.json）\n\n")
    with open(idx, "a", encoding="utf-8") as fh:
        fh.write("- `%s` event=`%s` semantic_gate=%s files=%d: %s\n" % (
            stamp, event, "PASS" if sem["pass"] else "FAIL", len(paths), ", ".join(paths)))
    files = {}
    ok = True
    used = set()
    for rel in paths:
        src = os.path.join(ROOT, rel)
        with open(src, "rb") as fh:
            data = fh.read()
        base = os.path.basename(rel)
        if base in used:
            raise SystemExit("duplicate basename " + base)
        used.add(base)
        dst = os.path.join(out, base)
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
    sem_snap = semantic_gate(os.path.join(out, "SG_HANDOFF.md"))
    ok = ok and sem["pass"] and sem_snap["pass"]
    head = subprocess.run(["git", "-C", ROOT, "rev-parse", "HEAD"], capture_output=True)
    st = subprocess.run(["git", "-C", ROOT, "status", "--porcelain=v1", "-z",
                         "--untracked-files=all"], capture_output=True)
    receipt = {
        "semantic_gate": sem,
        "semantic_gate_on_snapshot": sem_snap,
        "time": now.isoformat(timespec="seconds"),
        "event": event,
        "head": head.stdout.decode().strip(),
        "head_cmd": {"stderr": head.stderr.decode("utf-8", "backslashreplace"), "exit": head.returncode},
        "git_status_porcelain_z": {"stdout_escaped": st.stdout.decode("utf-8", "backslashreplace"),
                                   "stdout_sha256": sha(st.stdout), "stdout_bytes": len(st.stdout),
                                   "stderr": st.stderr.decode("utf-8", "backslashreplace"),
                                   "exit": st.returncode},
        "files": files,
    }
    with open(os.path.join(out, "receipt.json"), "x") as fh:
        json.dump(receipt, fh, indent=2, ensure_ascii=False)
        fh.write("\n")
    entries = [e for e in st.stdout.split(b"\0") if e]
    print("SEMANTIC pass=%s missing=%s stale=%s" % (sem["pass"], sem["anchors_missing"], sem["stale"]))
    print("DIR %s ok=%s n=%d head=%s status_rc=%d status_entries=%d status_sha=%s" % (
        os.path.relpath(out, ROOT), ok, len(files), receipt["head"][:12], st.returncode,
        len(entries), sha(st.stdout)[:16]))
    for k, v in files.items():
        print("  %s %s %d %s" % ("SAME" if v["snapshot_identical"] else "DIFF", k, v["bytes"],
                                 v["sha256"]))
    cur_same = 0
    for rel in files:
        with open(os.path.join(ROOT, rel), "rb") as fh:
            a = fh.read()
        with open(os.path.join(out, os.path.basename(rel)), "rb") as fh:
            b = fh.read()
        cur_same += (a == b)
    print("CURRENT_SAME %d/%d" % (cur_same, len(files)))
    return 0 if (ok and cur_same == len(files)) else 1


if __name__ == "__main__":
    sys.exit(main())
