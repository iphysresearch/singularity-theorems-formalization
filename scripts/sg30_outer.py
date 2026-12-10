#!/usr/bin/env python3
"""Assemble the single returnable SG-30 bundle (new file, derived from the frozen scripts/sg29r_outer.py,
which stays unchanged).

Usage:
  python3 -I scripts/sg30_outer.py <core-zip> <V> <N> <D> <run-tag> <out-dir> <outer-zip>
  python3 -I scripts/sg30_outer.py --draft <core-zip> <V> <N> <D> <run-tag> <draft-dir>

Same design: no scientific prose; the FINAL_HANDOFF body is the SG30-SCIENCE block of the core's
`notes/SG_30_REVIEW_PACKET.md`, checked by the same semantic gate as scripts/sg30_package.py; the core's
`notes/SG_HANDOFF.md` must have SG-30 as its first section and status line with no stale marker in that
section; the core README must carry the same block.  Fixed prose is procedural only (task-package file
pointers by real SHA-256, the binding to the sealed SG29R package by its real SHA-256/bytes, the sealing
order).  Byte rules: raw-byte manifest digest, the FINAL_HANDOFF never embeds its own hash, the receipt
records its real hash and length after a full read-back, nothing is overwritten.
"""
import datetime, hashlib, json, os, re, sys, zipfile

DRAFT = len(sys.argv) > 1 and sys.argv[1] == "--draft"
args = sys.argv[2:] if DRAFT else sys.argv[1:]
if DRAFT:
    core_zip, V, N, D, TAG, out_dir = args[:6]; outer_zip = None
else:
    core_zip, V, N, D, TAG, out_dir, outer_zip = args[:7]

# the gate is shared with the packager (single definition, loaded from the shipped script)
here = os.path.dirname(os.path.abspath(__file__))
_src = open(os.path.join(here, "sg30_package.py"), encoding="utf-8").read()
_gate_ns = {}
exec(compile(_src.split("\ndef final_verdict")[0], "sg30_package.py(gate)", "exec"), _gate_ns)
science_block = _gate_ns["science_block"]; semantic_gate = _gate_ns["semantic_gate"]
STALE = _gate_ns["STALE"]; CONTRACT_SHA = _gate_ns["CONTRACT_SHA"]
PREP_SHA = "2ace6184f52fd1fc478918063b93475101c8e677b3edc7c9c4b327b5db4e8a87"  # task SG30_PREP_REVIEW.md
REVIEW_SHA = "d8653beed8ed0572c396173a5f2b6e75dd99df9af7cafcc6fddbda8d93744d58"  # task REVIEW.md
ERRATA_SHA = "bf8d52d1b17febf00adaae677e9e394b63d42a259b8aef24bcae259d2c71cb89"  # task ERRATA_SG29.md
R_OUTER = "/home/disk/lean-work/SingularityLab_SG29R_review.zip"
R_OUTER_SHA = "1ab261d4be42b2fa752e16ad2c42ec0f7b2d80c2f743c4efb91b76eecd639636"
R_OUTER_BYTES = 66582795
R_D = "e7ab0d97db2dfe7639d52b3aaf61cfacb7641272"

out_dir = os.path.abspath(out_dir)
os.makedirs(out_dir, exist_ok=True)
receipt_path = os.path.join(out_dir, "SingularityLab_SG30_receipt.json")
handoff_path = os.path.join(out_dir, "SingularityLab_SG30_FINAL_HANDOFF" + (".DRAFT" if DRAFT else "") + ".md")
outer_path = os.path.abspath(outer_zip) if outer_zip else None
for p in ([handoff_path] if DRAFT else [receipt_path, handoff_path, outer_path]):
    if os.path.exists(p):
        sys.exit(f"refusing to overwrite {p}")
core_zip = os.path.abspath(core_zip)
if os.path.basename(core_zip) != "SingularityLab_SG30_core.zip":
    sys.exit("the core ZIP must be named SingularityLab_SG30_core.zip (the outer manifest names it)")


def sha(b):
    return hashlib.sha256(b).hexdigest()


# 1. core verification (independent re-check of every member and of the ZIP comment)
core_bytes = open(core_zip, "rb").read()
core_sha = sha(core_bytes)
with zipfile.ZipFile(core_zip) as z:
    bad = z.testzip()
    if bad is not None:
        sys.exit(f"core ZIP CRC failure at {bad}")
    names = z.namelist()
    root = names[0].split("/")[0]
    if not all(n.startswith(root + "/") for n in names):
        sys.exit("core ZIP has more than one root directory")
    manifest_bytes = z.read(f"{root}/SHA256SUMS")
    listed = {}
    for line in manifest_bytes.decode().splitlines():
        h, p = line.split("  ", 1)
        listed[p[2:]] = h
    members = {n[len(root) + 1:]: z.read(n) for n in names if n != f"{root}/SHA256SUMS"}
    if set(listed) != set(members):
        sys.exit("core manifest does not list exactly the non-manifest members")
    for rel, h in listed.items():
        if sha(members[rel]) != h:
            sys.exit(f"core member hash mismatch: {rel}")
    if z.comment.decode() != D:
        sys.exit("core ZIP comment is not the delivery commit")
handoff = members["notes/SG_HANDOFF.md"]
progress = members["notes/SG_PROGRESS.md"]
step_verdict = members[f"logs/{TAG}/FINAL_VERDICT.txt"].decode().strip()
run_info = dict(l.split("=", 1) for l in members[f"logs/{TAG}/RUN_INFO.txt"].decode().splitlines() if "=" in l)
integrity = json.loads(members[f"logs/{TAG}.integrity.json"])
audit_log = members[f"logs/{TAG}/audit.log"].decode()
if run_info.get("git_head") != V:
    sys.exit("run head is not V")

# 2. semantic gates on the sealed core (byte identity does not replace them)
n_expected = len(re.findall(r"^(?:noncomputable )?example", members["audit/SG30Expected.lean"].decode(), re.M))
packet = members["notes/SG_30_REVIEW_PACKET.md"].decode()
block = science_block(packet)
c1 = re.search(r"C1 提交 `([0-9a-f]{7,40})`", members["DELIVERY_README_SG30.md"].decode())
c1_commit = c1.group(1) if c1 else None
fails = semantic_gate(block, audit_log, n_expected, c1_commit)
readme = members["DELIVERY_README_SG30.md"].decode()
if block is not None and block not in readme:
    fails.append("core README does not carry the science block verbatim")
hl = handoff.decode().splitlines()
status_line = next((l for l in hl if l.startswith("**当前状态")), "")
first = next((i for i, l in enumerate(hl) if l.startswith("## ")), None)
if "SG-30" not in status_line:
    fails.append("core handoff status line does not name SG-30")
if first is None or not hl[first].startswith("## SG-30"):
    fails.append("core handoff first section is not SG-30")
else:
    end = next((i for i in range(first + 1, len(hl)) if hl[i].startswith("## ")), len(hl))
    for k in range(first, end):
        for m in STALE:
            if m in hl[k]:
                fails.append(f"core handoff line {k + 1}: stale marker {m!r} in the SG-30 section")
if fails:
    sys.exit("OUTER SEMANTIC GATE FAIL:\n  " + "\n  ".join(fails))

now = datetime.datetime.now().astimezone()
manifest_sha = sha(manifest_bytes)
notes_count = sum(rel.startswith("notes/") for rel in members)


def _replay(name):
    t = members.get(name, b"").decode("utf-8", errors="replace")
    m = re.search(r"RESULT: IDENTICAL .*?, (\d+) files, 0 differing paths", t)
    return m.group(1) if m else "unknown"


source_replay_count = _replay("review/SG30_DIFF_REPLAY_CHECK.txt")
docs_replay_count = _replay("review/SG30_DOCS_REPLAY_CHECK.txt")
_fl = [l.strip() for l in step_verdict.splitlines() if l.strip().startswith("FINAL VERDICT:")]
final_line = _fl[-1] if _fl else step_verdict
_runs = sorted({rel.split("/")[1] for rel in members if re.fullmatch(r"logs/sg30_run\d+/.*", rel)})


def _rv(r):
    fv = members.get(f"logs/{r}/FINAL_VERDICT.txt")
    if fv is None: return "no FINAL_VERDICT (aborted or unfinished)"
    hits = [l.strip() for l in fv.decode().splitlines() if l.strip().startswith("FINAL VERDICT:")]
    return hits[-1] if hits else "FINAL_VERDICT without a verdict line"


runs_summary = "; ".join(f"`{r}`: {_rv(r)}" for r in _runs) or "none"

_rb = open(R_OUTER, "rb").read() if os.path.exists(R_OUTER) else b""
_r_check = ("PASS (" + str(len(_rb)) + " B, SHA256 " + sha(_rb) + ")") if (len(_rb) == R_OUTER_BYTES and sha(_rb) == R_OUTER_SHA) else "FAIL"
if _r_check == "FAIL" and not DRAFT:
    sys.exit("the sealed SG29R package is missing or its bytes/SHA-256 differ")

# 3. FINAL_HANDOFF (no own hash); scientific body = the gated block, verbatim
fh_lines = [
    "# SingularityLab SG-30 最终交接（封存后自动生成）",
    "",
    f"生成时间：{now.isoformat(timespec='seconds')}（Asia/Shanghai）。科学正文逐字取自 core 内 `notes/SG_30_REVIEW_PACKET.md` 的 SG30-SCIENCE 块（SG30_N 时按任务包 SG30_CONTRACT.md SHA256 `{CONTRACT_SHA}` 写成），并通过机器语义闸；本工具不含任何科学正文模板。",
    f"运行 `{TAG}`：{final_line}；结构检查 {integrity['verdict']}。",
    "",
    block,
    "",
    "## 续接与 SG29R 原包绑定（程序性指针，不改原封存）",
    "",
    f"- 续接依据：任务包 `REVIEW.md`（SHA256 `{REVIEW_SHA}`）、`ERRATA_SG29.md`（SHA256 `{ERRATA_SHA}`）、`SG30_PREP_REVIEW.md`（SHA256 `{PREP_SHA}`）。",
    f"- SG30 基线 = 已正式封存的 SG29R 交付 R_D `{R_D}`；SG29R 原包 `{R_OUTER}`（{R_OUTER_BYTES} B，SHA256 `{R_OUTER_SHA}`）独立保存、未嵌套于本包；本工具运行时核对其真实字节：{_r_check}。",
    "- 历史流程偏差保留为历史，不回填；本轮全部流程记录见 core 内 `notes/SG_HANDOFF.md` SG-30 段与上方运行汇总。",
    "",
    "## 实际哈希与来源",
    "",
    f"- core：`{os.path.basename(core_zip)}`，{len(core_bytes)} bytes，{len(names)} 成员，SHA256 `{core_sha}`",
    f"- 验证源码点 V：`{V}`（= 有效运行 RUN_INFO 的 git_head）；文档冻结点 N：`{N}`；交付 head D：`{D}`（core ZIP 注释同此）",
    f"- 运行标签：`{TAG}`；run id `{run_info.get('run_id')}`",
    f"- 步骤结论：`{final_line}`；结构检查：`{integrity['verdict']}`（{len(integrity['failures'])} 项失败）",
    f"- 结构检查覆盖：{integrity['closure_modules']} 个闭包模块、{integrity['elaboration_rows']} 条唯一 elaboration、{integrity['command_rows']} 条命令行",
    f"- core 内 HANDOFF SHA256 `{sha(handoff)}`（{len(handoff)} bytes）；PROGRESS SHA256 `{sha(progress)}`",
    f"- core 清单 `SHA256SUMS` 的原始文件字节 SHA256 `{manifest_sha}`（{len(manifest_bytes)} bytes）",
    f"- core 内 notes 文件 {notes_count} 个（notes/ 全部随包）；源码重放 {source_replay_count} 个文件逐字一致，文档重放 {docs_replay_count} 个文件逐字一致（BASE 全部字节以 tar 随包）",
    f"- core 内 SG-30 运行目录（全部保留，含失败/中止）：{runs_summary}",
    f"- 期待目标 harness `audit/SG30Expected.lean`：{n_expected} 条（16 条事前登记 + 16 条证明后关闭，类型即 C1 具名 Prop）；C1 提交 `{c1_commit}`",
    "- 本文件不写自身的 hash；其真实 SHA256 与字节数记录在 receipt 中，外层清单覆盖 core / receipt / 本文件。",
    "",
    "## 封存顺序（本轮实际）",
    "",
    "C1（目标 Prop 先于证明提交）→ 生产证明 → 工具 → 冻结 V → 独占验证（全部运行目录见上，含失败/中止）→ 类型附录与文档冻结 N → review 记录（BASE tar、源码与文档真实重放、锁控制、Mathlib 只读记录、打包器自检）→ review-only D → core（打包器语义闸）→ 本交接草稿人工逐段对照 → 本交接写入并完整回读 → receipt → outer。",
    "",
    "## 回读",
    "",
    "本文件写入后由 scripts/sg30_outer.py 完整回读，receipt 记录其真实 SHA256 与字节数；外层 ZIP 的 SHA256 在 cc 回复中给出，不嵌入包内任何位置。",
    "",
]
text = "\n".join(fh_lines)
tfails = [m for m in STALE if m in text]
if tfails:
    sys.exit(f"OUTER SEMANTIC GATE FAIL: stale markers in the assembled FINAL_HANDOFF: {tfails}")
with open(handoff_path, "x", encoding="utf-8") as fh:
    fh.write(text)
handoff_bytes = open(handoff_path, "rb").read()
if handoff_bytes.decode() != text or block not in handoff_bytes.decode():
    sys.exit("FINAL_HANDOFF read-back differs from what was written")
if DRAFT:
    print(f"draft={handoff_path} sha256={sha(handoff_bytes)} bytes={len(handoff_bytes)}")
    print("OUTER SEMANTIC GATE: PASS (draft only; nothing else built)")
    sys.exit(0)

# 4. receipt
receipt = {
    "project": "SingularityLab",
    "stage": "SG-30",
    "sg29r_package": {"path": R_OUTER, "bytes": R_OUTER_BYTES, "sha256": R_OUTER_SHA, "R_D": R_D, "check": _r_check},
    "core_zip": core_zip,
    "core_sha256": core_sha,
    "core_bytes": len(core_bytes),
    "core_members": len(names),
    "core_manifest_sha256_raw_bytes": manifest_sha,
    "core_manifest_bytes": len(manifest_bytes),
    "core_zip_comment_delivery_head": D,
    "delivery_head": D,
    "documentation_freeze_N": N,
    "verified_source_point": V,
    "run_tag": TAG,
    "run_id": run_info.get("run_id"),
    "step_verdict": step_verdict,
    "structure_check_verdict": integrity["verdict"],
    "structure_check_failures": len(integrity["failures"]),
    "structure_check_scope": integrity["scope"],
    "closure_modules": integrity["closure_modules"],
    "elaboration_rows": integrity["elaboration_rows"],
    "command_rows": integrity["command_rows"],
    "expected_types": n_expected,
    "c1_commit": c1_commit,
    "contract_sha256": CONTRACT_SHA,
    "sg29_review_sha256": REVIEW_SHA, "sg29_errata_sha256": ERRATA_SHA, "sg30_prep_review_sha256": PREP_SHA,
    "semantic_gate": "PASS (science block sections/headline names in run audit/expected-type count/C1 commit/"
                     "contract hash/P-03 and P-07+ OPEN/no stale markers; core handoff first section SG-30; "
                     "README carries the block verbatim)",
    "core_handoff_sha256": sha(handoff),
    "core_handoff_bytes": len(handoff),
    "core_progress_sha256": sha(progress),
    "final_handoff_file": os.path.basename(handoff_path),
    "final_handoff_sha256": sha(handoff_bytes),
    "final_handoff_bytes": len(handoff_bytes),
    "record_basis": {
        "core_built_from": D,
        "verified_source_point": V,
        "run_tag": TAG,
        "handoff_written_at": now.isoformat(timespec="seconds"),
        "note": "the handoff never embeds its own hash; this receipt and the outer manifest carry it.",
    },
    "environment": "Lean v4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 (locks unchanged)",
    "sg30_runs_in_core": runs_summary,
    "external_actions": "no push, no upload, no Proposal/Submit/Confirm, no other-project writes, no subagents",
}
with open(receipt_path, "x", encoding="utf-8") as fh:
    json.dump(receipt, fh, ensure_ascii=False, indent=2)
    fh.write("\n")
receipt_bytes = open(receipt_path, "rb").read()
receipt_sha = sha(receipt_bytes)

# 5. outer ZIP
out = {
    os.path.basename(core_zip): core_bytes,
    "SingularityLab_SG30_receipt.json": receipt_bytes,
    "SingularityLab_SG30_FINAL_HANDOFF.md": handoff_bytes,
}
ROOT = "SingularityLab_SG30"
sums = "".join(f"{sha(b)}  ./{n}\n" for n, b in sorted(out.items()))
out["SHA256SUMS"] = sums.encode()
with zipfile.ZipFile(outer_path, "x", zipfile.ZIP_DEFLATED) as z:
    for n in sorted(out):
        z.writestr(zipfile.ZipInfo(f"{ROOT}/{n}", date_time=now.timetuple()[:6]), out[n],
                   compress_type=zipfile.ZIP_DEFLATED)

# 6. read back the outer ZIP and cross-check every binding
ok = True
with zipfile.ZipFile(outer_path) as z:
    if z.testzip() is not None:
        ok = False; print("outer CRC failure")
    got = set(z.namelist())
    listed = {}
    for line in z.read(f"{ROOT}/SHA256SUMS").decode().splitlines():
        h, p = line.split("  ", 1)
        listed[p[2:]] = h
    expect = {"SingularityLab_SG30_core.zip", "SingularityLab_SG30_receipt.json",
              "SingularityLab_SG30_FINAL_HANDOFF.md"}
    if set(listed) != expect:
        ok = False; print("outer manifest does not list exactly the three items")
    if got != {f"{ROOT}/{n}" for n in expect} | {f"{ROOT}/SHA256SUMS"}:
        ok = False; print("outer ZIP members are not exactly the three items plus the manifest")
    for n, h in listed.items():
        if sha(z.read(f"{ROOT}/{n}")) != h:
            ok = False; print(f"outer hash mismatch {n}")
    if z.read(f"{ROOT}/SingularityLab_SG30_core.zip") != core_bytes:
        ok = False; print("inner core differs from the verified core bytes")
    r_in = json.loads(z.read(f"{ROOT}/SingularityLab_SG30_receipt.json"))
    if r_in["core_sha256"] != core_sha: ok = False; print("receipt core hash mismatch")
    if r_in["verified_source_point"] != V or r_in["delivery_head"] != D or r_in["documentation_freeze_N"] != N:
        ok = False; print("receipt V/N/D mismatch")
    h_bytes = z.read(f"{ROOT}/SingularityLab_SG30_FINAL_HANDOFF.md")
    if sha(h_bytes) != r_in["final_handoff_sha256"] or len(h_bytes) != r_in["final_handoff_bytes"]:
        ok = False; print("receipt handoff hash/bytes mismatch")
    h_text = h_bytes.decode()
    if sha(h_bytes) in h_text or receipt_sha in h_text:
        ok = False; print("FINAL_HANDOFF embeds its own or the receipt's hash")
    if core_sha not in h_text:
        ok = False; print("FINAL_HANDOFF does not cite the real core hash")
    if block not in h_text or [m for m in STALE if m in h_text]:
        ok = False; print("FINAL_HANDOFF semantic re-check failed after read-back")
    if r_in["core_manifest_sha256_raw_bytes"] != manifest_sha:
        ok = False; print("receipt manifest digest is not the raw manifest bytes")
outer_sha = sha(open(outer_path, "rb").read())
print(f"outer_zip={outer_path}")
print(f"outer_sha256={outer_sha} outer_bytes={os.path.getsize(outer_path)}")
print(f"receipt={receipt_path} receipt_sha256={receipt_sha}")
print(f"final_handoff={handoff_path} final_handoff_sha256={sha(handoff_bytes)} bytes={len(handoff_bytes)}")
print(f"core_manifest_sha256_raw_bytes={manifest_sha}")
print("OUTER PACKAGE CHECK: " + ("PASS" if ok else "FAIL"))
sys.exit(0 if ok else 1)
