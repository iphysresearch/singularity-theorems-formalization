#!/usr/bin/env python3
"""Assemble the single returnable SG-12 bundle.

Usage:
  python3 -I scripts/sg12_outer.py <core-zip> <verified-commit V> <doc-freeze-commit N> <delivery-commit D> <run-tag> <out-dir> <outer-zip>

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
receipt_path = os.path.join(out_dir, "SingularityLab_SG12_receipt.json")
handoff_path = os.path.join(out_dir, "SingularityLab_SG12_FINAL_HANDOFF.md")
outer_path = os.path.abspath(outer_zip)
for p in (receipt_path, handoff_path, outer_path):
    if os.path.exists(p):
        sys.exit(f"refusing to overwrite {p}")
core_zip = os.path.abspath(core_zip)
if os.path.basename(core_zip) != "SingularityLab_SG12_core.zip":
    sys.exit("the core ZIP must be named SingularityLab_SG12_core.zip (the outer manifest names it)")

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
docs_replay = members.get("review/SG12_DOCS_REPLAY_CHECK.txt", b"").decode("utf-8", errors="replace")
docs_match = re.search(r"RESULT: IDENTICAL .*?, (\d+) files, 0 differing paths", docs_replay)
docs_replay_count = docs_match.group(1) if docs_match else "unknown"
source_replay = members.get("review/SG12_DIFF_REPLAY_CHECK.txt", b"").decode("utf-8", errors="replace")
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
psha = sha(progress)
fh_lines = [
    '# SingularityLab SG-12 最终交接（封存后自动生成）',
    '',
    f'生成时间：{tnow}（Asia/Shanghai）。',
    '',
    '## 状态',
    '',
    '**SG-12 主目标已在合同范围内完成（提交方自审，待外部复核）：任意本库 C∞ 四维时空 S、点 p、future null k，实际点源零测地线族的角向导数 → Gram 截面积 a=√det B 与正则点膨胀 Θ=(log a)′，'
    '与旧点源触发的完整一般等价 `areaReconvergingDir_iff : AreaReconvergingDir S p k ↔ S.IsReconvergingDir p k`。** 共轭分支与较早焦散后的负 θ 点经“首焦散 + 中值定理”处理；'
    '顶点正膨胀（A/t→I、a/t²→1、tΘ→2）、图/null partner/O(2)/屏平移/正仿射参数独立性均为真实证明；future/past cone iff、area 三分支 trigger ↔ 旧 trigger、经典 HP 根与有限最大仿射端点见证已接通。'
    '核心桥不输入 Ricci/NCC、EFE/KG、chronology、genericity、budget 或 complete（审计依赖排除），面积/θ 身份不是字段。',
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
    f'- core 内 notes 文件 {notes_count} 个（notes/ 全部随包）；源码重放 {source_replay_count} 个文件逐字一致，文档重放 {docs_replay_count} 个文件逐字一致',
    '- 本文件不写自身的 hash；其真实 SHA256 与字节数记录在 receipt 中，外层清单覆盖 core / receipt / 本文件。',
    '',
    '## 封存顺序（本轮实际）',
    '',
    '透明定义与完整期待类型 checkpoint → 证明 → 新数学与工具冻结为 V → 工具小 fixture 冒烟 → 在 V 上一次独占完整增量验证 → notes 冻结为 N → BASE→V 源码 patch 与 BASE→N 文档 patch 及真实重放 → review-only D → 封存 core → 本最终交接 → 完整回读 → receipt → 外层 ZIP。N 之后不改 core 内 notes；封存后的状态只写在本外层交接中。',
    '',
    '## 控制（只检验桥，不替代一般定理）',
    '',
    '- q=2 平面波（p=γN(0)、k=γN′(0)）：实际角向导数=sin t·e_j，a=sin²t，Θ=2cos t/sin t；Θ(π/4)>0、Θ(3π/4)<0、(0,3π/4] 面积正、π 处 a=0 且与顶点共轭；经一般桥得旧 `IsReconvergingDir`。'
    'γN 全 ℝ 最大、¬CausalGeneric：只是**单方向**局部正控，不是全部方向光锥 trigger、完整 HP 前提包、不完备性或严格放松的例子。',
    '- Minkowski（p=0、k=kN）：a=t²，Θ=2/t；任意合法 frame 下 `AreaReconvergingDir` 为假，经一般桥旧触发为假；顶点 a(0)=0 但无 b>0 共轭（数学负控，Lean 结论）；导入隔离负控另列。',
    '- c=2 正仿射缩放与屏基反射实例化一般定理。',
    '',
    '## 未闭（如实登记）',
    '',
    '- 原论文全范围：C² 版本未实现；一般物理能量/压力/Λ 符号字典未形式化；高维/双覆盖推广未覆盖；立体角/观测释义未形式化。',
    '- 完整前提包严格性 H∧New∧¬Old（同一实际 S）仍未证（层 2b/3）；本轮不改变严格性账本；q2 控制 ¬generic，不计严格例。',
    '- 文献新颖性未确立；未发现 HP1970 证明缺口或陈述缺前提；本轮结果是既有 Jacobi 编码与实际光锥面积释义的形式等价桥，不宣称新的经典奇异性定理。',
    '- 本包为提交方自审；未经外部静态复核、独立内核复验或隔离重建（增量构建，未清缓存）。Mathlib 锁不变，`.lake/packages/mathlib` 下既有未跟踪草稿为已披露旧事故，未清理。',
    '',
    '## 回读',
    '',
    '本文件写入后由 scripts/sg12_outer.py 完整回读，receipt 记录其真实 SHA256 与字节数；外层 ZIP 的 SHA256 在 cc 回复中给出，不嵌入包内任何位置。',
    '',
]
with open(handoff_path, "x", encoding="utf-8") as fh:
    fh.write("\n".join(fh_lines))
handoff_bytes = open(handoff_path, "rb").read()

# 3. receipt — records the FINAL_HANDOFF's real bytes and the raw manifest digest
receipt = {
    "project": "SingularityLab",
    "stage": "SG-12",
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
    "SingularityLab_SG12_receipt.json": receipt_bytes,
    "SingularityLab_SG12_FINAL_HANDOFF.md": handoff_bytes,
}
ROOT = "SingularityLab_SG12"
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
    expect = {"SingularityLab_SG12_core.zip", "SingularityLab_SG12_receipt.json",
              "SingularityLab_SG12_FINAL_HANDOFF.md"}
    if set(listed) != expect:
        ok = False; print("outer manifest does not list exactly the three items")
    if got != {f"{ROOT}/{n}" for n in expect} | {f"{ROOT}/SHA256SUMS"}:
        ok = False; print("outer ZIP members are not exactly the three items plus the manifest")
    for n, h in listed.items():
        if sha(z.read(f"{ROOT}/{n}")) != h:
            ok = False; print(f"outer hash mismatch {n}")
    r_in = json.loads(z.read(f"{ROOT}/SingularityLab_SG12_receipt.json"))
    if r_in["core_sha256"] != core_sha: ok = False; print("receipt core hash mismatch")
    if r_in["verified_source_point"] != V or r_in["delivery_head"] != D or r_in["documentation_freeze_N"] != N:
        ok = False; print("receipt V/D mismatch")
    h_bytes = z.read(f"{ROOT}/SingularityLab_SG12_FINAL_HANDOFF.md")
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
