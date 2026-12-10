#!/usr/bin/env python3
"""SG-31 round autosave (new file, derived from the frozen scripts/sg29_autosave.py, which stays unchanged).

Changes against sg29_autosave.py (this round's execution rules, SG31_EXECUTION.md §5):
  * the fixed 14-item notes list of this round (HANDOFF/PROGRESS/CROSS, SG31_DIGEST/C1/TODO/AUTOSAVE,
    GAP_LEDGER, CONCEPT_INDEX.csv, SG_31_REVIEW_PACKET, SG_31_TYPES, SG31_PREP_REVIEW, P07PLUS_REVIEW_PACKET,
    P07PLUS_C1) is always snapshotted, never a subset;
  * the semantic gate is stage-aware: `--stage R` (SG30 not yet sealed) or `--stage SG31` (R sealed,
    SG31 in progress); the first `## ` section of SG_HANDOFF.md must be the current stage section and the
    status line must name it; over-claim markers of the stage are refused;
  * index line in notes/SG31_AUTOSAVE.md is appended BEFORE copying (the snapshot contains it);
  * verdicts reported separately: SEMANTIC, IDENTITY, READBACK, CURRENT_SAME n/n; exit 0 only if all hold.
The machine gate is only a lexical aid; the operator's full semantic review is recorded separately.
Callers must take the exit status directly from the wrapper (scripts/sg31_run_logged.sh), never via a pipe.

usage: python3 -I scripts/sg31_autosave.py --stage R|SG31 <event>
"""
import datetime
import hashlib
import json
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BASE = ["notes/SG_HANDOFF.md", "notes/SG_PROGRESS.md", "notes/CROSS_PROJECT_LOG.md",
        "notes/SG31_DIGEST.md", "notes/SG31_C1.md", "notes/SG31_TODO.md", "notes/SG31_AUTOSAVE.md",
        "notes/GAP_LEDGER.md", "notes/CONCEPT_INDEX.csv", "notes/SG_31_REVIEW_PACKET.md",
        "notes/SG_31_TYPES.md", "notes/SG31_PREP_REVIEW.md", "notes/P07PLUS_REVIEW_PACKET.md",
        "notes/P07PLUS_C1.md"]
INDEX = "notes/SG31_AUTOSAVE.md"
STAGE_ANCHORS = {
    "R": ["SG30", "R_V", "P-03 OPEN", "P-07+ OPEN", "P-07=CLOSED", "SG31", "未闭", "HEAD"],
    "SG31": ["SG-31", "SG30_D", "SG30_review.zip", "P-03 OPEN", "P-07+ OPEN", "P-07=CLOSED",
             "OPEN_WITH_CONTROLS", "未闭", "HEAD"],
}
COMMON_STALE = ["完整 C²HP 已闭", "完整C²HP已闭", "C2HP 已闭", "聚焦已证", "不完备已证", "全局因果已证",
                "极限曲线已证", "三触发已证", "Lipschitz a.e. 已证", "经典漏洞", "新颖性已证", "SG31 已开始"]
STAGE_STALE = {
    "R": ["SG30 已正式封存", "R 已正式封存", "SG31 已开始证明", "SG31 已正式封存"],
    "SG31": ["SG31 已正式封存"],
}
STAGE_HEAD = {"R": "## SG30", "SG31": "## SG-31"}
STAGE_NAME = {"R": "SG30", "SG31": "SG-31"}


def sha(b):
    return hashlib.sha256(b).hexdigest()


def run(*args):
    return subprocess.run(list(args), capture_output=True, text=True, cwd=ROOT)


def semantic_gate(path, stage):
    with open(path, "rb") as fh:
        lines = fh.read().decode("utf-8").splitlines()
    status = lines[0] if lines else ""
    cur = next((i for i, l in enumerate(lines) if l.startswith("## ")), None)
    res = {"stage": stage, "status_names_stage": STAGE_NAME[stage] in status,
           "first_section_is_stage": False, "anchors_missing": [], "stale": []}
    if cur is not None:
        end = next((i for i in range(cur + 1, len(lines)) if lines[i].startswith("## ")), len(lines))
        res["first_section_is_stage"] = lines[cur].startswith(STAGE_HEAD[stage])
        body = lines[cur:end]
        text = "\n".join([status] + body)
        res["anchors_missing"] = [a for a in STAGE_ANCHORS[stage] if a not in text]
        for k, l in enumerate([status] + body):
            for m in COMMON_STALE + STAGE_STALE[stage]:
                if m in l:
                    res["stale"].append([k, m])
    res["pass"] = (res["status_names_stage"] and res["first_section_is_stage"]
                   and not res["anchors_missing"] and not res["stale"])
    return res


def main():
    if len(sys.argv) != 4 or sys.argv[1] != "--stage" or sys.argv[2] not in STAGE_HEAD:
        print("usage: sg31_autosave.py --stage R|SG31 <event>", file=sys.stderr)
        return 2
    stage = sys.argv[2]
    event = sys.argv[3]
    paths = list(BASE)
    now = datetime.datetime.now(datetime.timezone(datetime.timedelta(hours=8)))
    stamp = now.strftime("%Y%m%d_%H%M%S")
    out = os.path.join(ROOT, "history", "autosave", "sg31_" + stamp)
    os.mkdir(out)
    sem = semantic_gate(os.path.join(ROOT, "notes", "SG_HANDOFF.md"), stage)
    idx = os.path.join(ROOT, INDEX)
    if not os.path.exists(idx):
        with open(idx, "x", encoding="utf-8") as fh:
            fh.write("# SG31 自动保存索引\n\n")
    with open(idx, "a", encoding="utf-8") as fh:
        fh.write("- `%s` stage=`%s` event=`%s` machine_semantic_gate=%s files=%d (fixed 14-item list)\n" % (
            stamp, stage, event, "PASS" if sem["pass"] else "FAIL", len(paths)))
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
    sem_snap = semantic_gate(os.path.join(out, "SG_HANDOFF.md"), stage)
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
    rb_rel = os.path.join("logs", "sg31_dev", "autosave_readback.%s.txt" % stamp)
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
    os.makedirs(os.path.join(ROOT, "logs", "sg31_dev"), exist_ok=True)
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
