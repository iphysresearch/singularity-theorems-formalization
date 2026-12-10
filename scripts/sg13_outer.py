#!/usr/bin/env python3
"""Assemble the single returnable SG-13 bundle.

Usage:
  python3 -I scripts/sg13_outer.py <core-zip> <verified-commit V> <doc-freeze-commit N> <delivery-commit D> <run-tag> <out-dir> <outer-zip>

Carry-over fixes from the SG-08R external review (§3), applied here:
  * **auxiliary manifest hash over raw bytes**: `core_manifest_sha256` is the SHA256 of the actual
    bytes of `core/SHA256SUMS` inside the ZIP, never of reconstructed text (SG-08R recorded the
    digest of the manifest text without its final newline);
  * **no self-reference in the FINAL_HANDOFF**: the handoff body never contains its own hash.  The
    handoff is written and frozen first, then read back in full, and *the receipt* records its real
    byte hash and length.  The outer manifest covers core / receipt / handoff;
  * **record cutoff**: the receipt records `record_basis` (core built from D, handoff written at
    this instant, run tag and V/D frozen) instead of iterating towards a self-referential fixed
    point.
Everything fails closed; nothing already written is overwritten.
"""
import datetime, hashlib, json, os, re, sys, zipfile

core_zip, V, N, D, TAG, out_dir, outer_zip = sys.argv[1:8]
out_dir = os.path.abspath(out_dir)
os.makedirs(out_dir, exist_ok=True)
receipt_path = os.path.join(out_dir, "SingularityLab_SG13_receipt.json")
handoff_path = os.path.join(out_dir, "SingularityLab_SG13_FINAL_HANDOFF.md")
outer_path = os.path.abspath(outer_zip)
for p in (receipt_path, handoff_path, outer_path):
    if os.path.exists(p):
        sys.exit(f"refusing to overwrite {p}")
core_zip = os.path.abspath(core_zip)
if os.path.basename(core_zip) != "SingularityLab_SG13_core.zip":
    sys.exit("the core ZIP must be named SingularityLab_SG13_core.zip (the outer manifest names it)")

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
    manifest_bytes = z.read(f"{root}/SHA256SUMS")          # RAW bytes, not a reconstruction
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
    run_info = dict(l.split("=", 1) for l in members[f"logs/{TAG}/RUN_INFO.txt"].decode().splitlines()
                    if "=" in l)
    integrity = json.loads(members[f"logs/{TAG}.integrity.json"])
now = datetime.datetime.now().astimezone()
manifest_sha = sha(manifest_bytes)
notes_count = sum(rel.startswith("notes/") for rel in members)
docs_replay = members.get("review/SG13_DOCS_REPLAY_CHECK.txt", b"").decode("utf-8", errors="replace")
docs_match = re.search(r"RESULT: IDENTICAL .*?, (\d+) files, 0 differing paths", docs_replay)
docs_replay_count = docs_match.group(1) if docs_match else "unknown"
source_replay = members.get("review/SG13_DIFF_REPLAY_CHECK.txt", b"").decode("utf-8", errors="replace")
source_match = re.search(r"RESULT: IDENTICAL .*?, (\d+) files, 0 differing paths", source_replay)
source_replay_count = source_match.group(1) if source_match else "unknown"

# 2. FINAL_HANDOFF first (it must not contain its own hash, so it is frozen before the receipt)
tnow = now.isoformat(timespec='seconds')
iv = integrity['verdict']
nfail = len(integrity['failures'])
cm = integrity['closure_modules']
er = integrity['elaboration_rows']
cr = integrity['command_rows']
rid = run_info.get('run_id')
hsha = sha(handoff)
_fl = [l.strip() for l in step_verdict.splitlines() if l.strip().startswith('FINAL VERDICT:')]
final_line = _fl[-1] if _fl else step_verdict
psha = sha(progress)
fh_lines = [
    '# SingularityLab SG-13 最终交接（封存后自动生成）',
    '',
    f'生成时间：{tnow}（Asia/Shanghai）。',
    '',
    '## 状态',
    '',
    f'**SG-13 唯一科学目标在合同口径内完成（提交方自审，待外部复核；运行 `{TAG}`：{final_line}；结构检查 {iv}）：在同一实际时空 S₂ = `Flrw.spacetime`（全 E4，g=−e^{{2τ}}dτ²+e^{{4τ}}d𝐱²，timeField −∂_τ，T=−e^τ）上，'
    '固定原定义的 H = IsChronological ∧ CausalGeneric ∧ HPTrappingCondition、New = TimelikePlateauAverage ∧ NullHalfLinePlateauAverage 成立，Old = RicciConvergence 失败（`flrw_H_new_not_old`）。**'
    'chronology 来自时钟沿任意分段 C¹ future causal 曲线严格增；CausalGeneric 为原量词（每个 future causal 向量 generic）；HPTrappingCondition 由实际陷获单位球（T=−1，全部 future null 法向、全部诱导正交基，膨胀 −2λ、−6λ）给出；'
    '¬Old 由同一 S₂ 上 p=0、v=−∂_τ 的实际 Ric(v,v)=−6；SG-06 一般根 `hawking_penrose_halfline` 与 `_witness` 被实际调用（`flrw_sg06_root`），Old⇒New 对一切 S 成立，故集合严格包含 {H∧Old} ⊊ {H∧New}（`package_strict`）。',
    '',
    '**VACUOUS_STRICTNESS**：S₂ 上不存在全 ℝ future timelike 或 null 仿射测地线（`no_complete_future_causal_geodesic`，由测地线方程与守恒量独立证明，审计确认不依赖任何 HP 定理或包内概念）；TimelikePlateauAverage 空真，NullHalfLinePlateauAverage 经 NCC 成立且其量词亦为空；局部测地线非空（`ctrl_geodesic`）。'
    '因此本见证只认证**固定全 ℝ 平均定义下、含空真机制的完整包严格性**：不是非空测试族上的负曲率平均补偿，不是新的奇异性预测，不是原论文 C² 全范围。',
    '',
    '## 实际哈希与来源',
    '',
    f'- core：`{os.path.basename(core_zip)}`，{len(core_bytes)} bytes，{len(names)} 成员，SHA256 `{core_sha}`',
    f'- 验证源码点 V：`{V}`；文档冻结点 N：`{N}`；交付 head D：`{D}`（core ZIP 注释同此）',
    f'- 运行标签：`{TAG}`；run id `{rid}`',
    f'- 步骤结论：`{step_verdict}`；结构检查：`{iv}`（{nfail} 项失败）',
    f'- 结构检查覆盖：{cm} 个闭包模块、{er} 条唯一 elaboration、{cr} 条命令行',
    f'- core 内 HANDOFF SHA256 `{hsha}`；PROGRESS SHA256 `{psha}`',
    f'- core 清单 `SHA256SUMS` 的**原始文件字节** SHA256 `{manifest_sha}`（{len(manifest_bytes)} bytes）',
    f'- core 内 notes 文件 {notes_count} 个（notes/ 全部随包）；源码重放 {source_replay_count} 个文件逐字一致，文档重放 {docs_replay_count} 个文件逐字一致（BASE 全部字节以 tar 随包，可独立重放）',
    '- 本文件不写自身的 hash；其真实 SHA256 与字节数记录在 receipt 中，外层清单覆盖 core / receipt / 本文件。',
    '',
    '## 封存顺序（本轮实际）',
    '',
    '透明定义与完整期待类型 checkpoint → 证明 → 新数学与工具冻结为 V → 在 V 上一次独占完整增量验证 → notes 冻结为 N → BASE→V 源码 patch 与 BASE→N 文档 patch 及真实重放 → review-only D → 封存 core → 本最终交接 → 完整回读 → receipt → 外层 ZIP。N 之后不改 core 内 notes；封存后的状态只写在本外层交接中。',
    '',
    '## 控制',
    '',
    '- 数学负控（同 S₂、同 T=−1）：半径 1/4 球是真实闭类空 2-面，但任意 patch 任意点存在实际 future null 外法向与实际正交基使外向膨胀 +4 ⇒ 不是 closed trapped surface（`quarter_control`，Lean 定理）。',
    '- 范围负控：复用 SG-07 controlP 平面波：New ∧ ¬Old 但 ¬CausalGeneric（`controlP_scope`），曲率严格例不能进入固定 H。',
    '- 编译负控：仅导入 FlrwCausal 时陷获结果不可见（与数学负控分列）。',
    '',
    '## 未闭（如实登记）',
    '',
    '- 非空全 ℝ 测试族上的严格性（负曲率获平均补偿的适用性）仍为独立后续目标；本见证的 New 量词为空。',
    '- 原论文全范围：C² 版本未实现；一般物理能量/压力/Λ 符号字典未形式化；高维/双覆盖未覆盖；与 Tipler/Fewster 等平均条件的精确包含关系及新颖性未确立。',
    '- 一般 HP 定理保持任意 S；一个 FLRW 见证不替代一般定理。',
    '- 本包为提交方自审；未经外部静态复核、独立内核复验或隔离重建（增量构建，未清缓存）。Mathlib 锁不变，`.lake/packages/mathlib` 下既有未跟踪草稿为已披露旧事故，未清理。',
    '',
    '## 回读',
    '',
    '本文件写入后由 scripts/sg13_outer.py 完整回读，receipt 记录其真实 SHA256 与字节数；外层 ZIP 的 SHA256 在 cc 回复中给出，不嵌入包内任何位置。',
    '',
]
with open(handoff_path, "x", encoding="utf-8") as fh:
    fh.write("\n".join(fh_lines))
handoff_bytes = open(handoff_path, "rb").read()

# 3. receipt — records the FINAL_HANDOFF's real bytes and the raw manifest digest
receipt = {
    "project": "SingularityLab",
    "stage": "SG-13",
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
        "note": "the handoff never embeds its own hash; this receipt and the outer manifest carry it. "
                "Derived records (git log, diff stat, replay check) are generated at this commit's "
                "parent and are not iterated towards a self-referential fixed point.",
    },
    "environment": "Lean v4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 (locks unchanged)",
    "external_actions": "no push, no upload, no Proposal/Submit/Confirm, no other-project writes, no subagents",
}
with open(receipt_path, "x", encoding="utf-8") as fh:
    json.dump(receipt, fh, ensure_ascii=False, indent=2)
    fh.write("\n")
receipt_bytes = open(receipt_path, "rb").read()
receipt_sha = sha(receipt_bytes)

# 4. outer ZIP
out = {
    f"{os.path.basename(core_zip)}": core_bytes,
    "SingularityLab_SG13_receipt.json": receipt_bytes,
    "SingularityLab_SG13_FINAL_HANDOFF.md": handoff_bytes,
}
ROOT = "SingularityLab_SG13"
sums = "".join(f"{sha(b)}  ./{n}\n" for n, b in sorted(out.items()))
out["SHA256SUMS"] = sums.encode()
with zipfile.ZipFile(outer_path, "x", zipfile.ZIP_DEFLATED) as z:
    for n in sorted(out):
        z.writestr(zipfile.ZipInfo(f"{ROOT}/{n}", date_time=now.timetuple()[:6]), out[n],
                   compress_type=zipfile.ZIP_DEFLATED)

# 5. read back the outer ZIP and cross-check every binding
ok = True
with zipfile.ZipFile(outer_path) as z:
    if z.testzip() is not None:
        ok = False; print("outer CRC failure")
    got = set(z.namelist())
    listed = {}
    for line in z.read(f"{ROOT}/SHA256SUMS").decode().splitlines():
        h, p = line.split("  ", 1)
        listed[p[2:]] = h
    expect = {"SingularityLab_SG13_core.zip", "SingularityLab_SG13_receipt.json",
              "SingularityLab_SG13_FINAL_HANDOFF.md"}
    if set(listed) != expect:
        ok = False; print("outer manifest does not list exactly the three items")
    if got != {f"{ROOT}/{n}" for n in expect} | {f"{ROOT}/SHA256SUMS"}:
        ok = False; print("outer ZIP members are not exactly the three items plus the manifest")
    for n, h in listed.items():
        if sha(z.read(f"{ROOT}/{n}")) != h:
            ok = False; print(f"outer hash mismatch {n}")
    r_in = json.loads(z.read(f"{ROOT}/SingularityLab_SG13_receipt.json"))
    if r_in["core_sha256"] != core_sha: ok = False; print("receipt core hash mismatch")
    if r_in["verified_source_point"] != V or r_in["delivery_head"] != D or r_in["documentation_freeze_N"] != N:
        ok = False; print("receipt V/D mismatch")
    h_bytes = z.read(f"{ROOT}/SingularityLab_SG13_FINAL_HANDOFF.md")
    if sha(h_bytes) != r_in["final_handoff_sha256"] or len(h_bytes) != r_in["final_handoff_bytes"]:
        ok = False; print("receipt handoff hash/bytes mismatch")
    h_text = h_bytes.decode()
    if sha(h_bytes) in h_text or receipt_sha in h_text:
        ok = False; print("FINAL_HANDOFF embeds its own or the receipt's hash")
    if core_sha not in h_text:
        ok = False; print("FINAL_HANDOFF does not cite the real core hash")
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
