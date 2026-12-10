#!/usr/bin/env python3
"""SG-29 autosave (new file, derived from frozen sg26_autosave.py by label substitution sg26->sg29 plus the
SG-29 changes listed below; sg26 stays unchanged): raw-byte snapshot + receipt of the handoff files (no
network, no git writes) PLUS a semantic gate.

SG-29 changes: (1) anchors/stale markers for the SG-29 goal (actual C² local causal-cone propagation and
radial proper-time comparison); the SG-26 C1 short id is a stale marker; (2) the two verdicts are
reported SEPARATELY (`IDENTITY PASS|FAIL`, `SEMANTIC PASS|FAIL`) -- byte identity is not semantic PASS;
(3) the complete read-back text of every snapshot file (read from the snapshot directory) is written
to logs/sg29_dev/autosave_readback.<stamp>.txt (created exclusively) and its bytes/SHA-256 are in the
receipt; the console shows per file only sha256, bytes, first line and the latest `## ` section title;
(4) exit status: 0 only if IDENTITY PASS and SEMANTIC PASS and CURRENT_SAME n/n; otherwise 1.  Callers
must check this exit status directly (never through `| tail` or after `;`).

usage: python3 -I scripts/sg29_autosave.py <event> [extra notes paths...]

Copies the current bytes of notes/SG_HANDOFF.md, notes/SG_PROGRESS.md, notes/CROSS_PROJECT_LOG.md,
notes/SG29_DIGEST.md, notes/SG29_AUTOSAVE.md (plus any extra paths actually updated at this checkpoint) into
history/autosave/<YYYYmmdd_HHMMSS>/ (new directory, created exclusively; files created with "x"),
re-reads source and snapshot in Python AND checks each pair with the external tools `cmp`,
`sha256sum`, `wc -c`; writes receipt.json (Asia/Shanghai time, event, HEAD, the complete NUL-safe
`git status --porcelain=v1 -z --untracked-files=all` stdout (escaped) / stderr / exit code, per-file
bytes/SHA-256/identity and tool outputs).  The receipt never contains its own hash.  Exit 0 only if
every snapshot is byte-identical to its source AND the semantic gate passes.

Printed: only identity verdicts, bytes, SHA-256 and the gate summary (file contents never printed).

Semantic gate (byte identity does not replace it), run on the CURRENT SG_HANDOFF.md before any
copy: the first `## ` section must be the SG-29 section, the status line must name SG-29, the
section must carry the SG29 goal/status anchors, and stale markers (older-round C1 ids, over-claim
phrases) must not appear in it.

Index (as in SG-22/SG-23, against the SG-21 "8/9 current-same" situation): BEFORE copying, one line for
this snapshot (time, event, gate verdict, planned file list) is appended to notes/SG29_AUTOSAVE.md,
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
        "notes/SG29_DIGEST.md", "notes/SG29_AUTOSAVE.md"]
INDEX = "notes/SG29_AUTOSAVE.md"
ANCHORS = ["实际 C²", "同一 log", "Gauss", "null", "zero", "有限分片 C¹", "R/U", "积分", "未闭",
           "P-03 OPEN", "P-07+=OPEN"]
# older-round C1 ids (SG-20..SG-26) and over-claim phrases (SG-29 output is only the local finite-PW
# causal-cone propagation / radial proper-time comparison inside R; no global causality, convexity, HP)
STALE = ["ANEC", "q₃", "controlQ", "d1e2f43", "ad7a91d", "a3eb00d", "74730dd", "bc5d02c", "63a9a48", "e526409",
         "a687b00",
         "测地凸已证", "geodesically convex 已证", "小球凸已证", "全局逆已证", "全球 inverse 已证",
         "因果关系已证", "全局 Chron 已证", "全局因果已证", "Lipschitz a.e. 已证", "push-up 已证",
         "唯一最大曲线已证", "全局极大已证", "聚焦已证", "极限曲线已证", "三触发已证", "完整 HP 已闭",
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
    res = {"status_names_SG29": "SG-29" in status, "first_section_SG29": False,
           "anchors_missing": [], "stale": []}
    if cur is not None:
        end = next((i for i in range(cur + 1, len(lines)) if lines[i].startswith("## ")), len(lines))
        res["first_section_SG29"] = lines[cur].startswith("## SG-29")
        body = lines[cur:end]
        text = "\n".join(body)
        res["anchors_missing"] = [a for a in ANCHORS if a not in text]
        for k, l in enumerate(body):
            for m in STALE:
                if m in l:
                    res["stale"].append([cur + k + 1, m])
    res["pass"] = (res["status_names_SG29"] and res["first_section_SG29"]
                   and not res["anchors_missing"] and not res["stale"])
    return res


def main():
    if len(sys.argv) < 2:
        print("usage: sg29_autosave.py <event> [paths...]", file=sys.stderr)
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
            fh.write("# SG-29 自动保存索引（每行由 scripts/sg29_autosave.py 在快照前追加；"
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
    identity_ok = ok
    semantic_ok = sem["pass"] and sem_snap["pass"]
    ok = identity_ok and semantic_ok
    # complete read-back text of every snapshot file (from the snapshot directory)
    rb_parts = []
    summary = []
    for rel in files:
        with open(os.path.join(out, os.path.basename(rel)), "rb") as fh:
            sb = fh.read()
        txt = sb.decode("utf-8", "backslashreplace")
        rb_parts.append("=== READBACK %s bytes=%d sha256=%s ===\n" % (rel, len(sb), sha(sb)))
        rb_parts.append(txt if txt.endswith("\n") else txt + "\n")
        rb_parts.append("=== END %s ===\n" % rel)
        tl = txt.splitlines()
        first = tl[0] if tl else ""
        secs = [l for l in tl if l.startswith("## ")]
        sec = (secs[0][:80] + " .. " + secs[-1][:80]) if secs else ""
        summary.append((rel, len(sb), sha(sb), first[:100], sec))
    rb = "".join(rb_parts).encode("utf-8")
    rb_rel = os.path.join("logs", "sg29_dev", "autosave_readback.%s.txt" % stamp)
    head = subprocess.run(["git", "-C", ROOT, "rev-parse", "HEAD"], capture_output=True)
    st = subprocess.run(["git", "-C", ROOT, "status", "--porcelain=v1", "-z",
                         "--untracked-files=all"], capture_output=True)
    receipt = {
        "semantic_gate": sem,
        "semantic_gate_on_snapshot": sem_snap,
        "identity_verdict": "PASS" if identity_ok else "FAIL",
        "semantic_verdict": "PASS" if semantic_ok else "FAIL",
        "readback_log": {"path": rb_rel, "bytes": len(rb), "sha256": sha(rb)},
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
    os.makedirs(os.path.join(ROOT, "logs", "sg29_dev"), exist_ok=True)
    with open(os.path.join(ROOT, rb_rel), "xb") as fh:
        fh.write(rb)
    with open(os.path.join(ROOT, rb_rel), "rb") as fh:
        rb_ok = fh.read() == rb
    entries = [e for e in st.stdout.split(b"\0") if e]
    print("SEMANTIC %s missing=%s stale=%s" % ("PASS" if semantic_ok else "FAIL",
                                               sem["anchors_missing"], sem["stale"]))
    print("IDENTITY %s" % ("PASS" if identity_ok else "FAIL"))
    print("DIR %s n=%d head=%s status_rc=%d status_entries=%d status_sha=%s" % (
        os.path.relpath(out, ROOT), len(files), receipt["head"][:12], st.returncode,
        len(entries), sha(st.stdout)[:16]))
    for k, v in files.items():
        print("  %s %s %d %s" % ("SAME" if v["snapshot_identical"] else "DIFF", k, v["bytes"],
                                 v["sha256"]))
    for rel, n, h, first, sec in summary:
        print("  RB %s | first: %s | sections(first .. last): %s" % (rel, first, sec))
    print("READBACK %s %d B sha256 %s written_ok=%s" % (rb_rel, len(rb), sha(rb), rb_ok))
    ok = ok and rb_ok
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
