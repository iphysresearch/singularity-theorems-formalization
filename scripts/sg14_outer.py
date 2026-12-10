#!/usr/bin/env python3
"""Assemble the single returnable SG-14 bundle (copy of sg13_outer.py).

Usage:
  python3 -I scripts/sg14_outer.py <core-zip> <verified-commit V> <doc-freeze-commit N> <delivery-commit D> <run-tag> <out-dir> <outer-zip>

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
receipt_path = os.path.join(out_dir, "SingularityLab_SG14_receipt.json")
handoff_path = os.path.join(out_dir, "SingularityLab_SG14_FINAL_HANDOFF.md")
outer_path = os.path.abspath(outer_zip)
for p in (receipt_path, handoff_path, outer_path):
    if os.path.exists(p):
        sys.exit(f"refusing to overwrite {p}")
core_zip = os.path.abspath(core_zip)
if os.path.basename(core_zip) != "SingularityLab_SG14_core.zip":
    sys.exit("the core ZIP must be named SingularityLab_SG14_core.zip (the outer manifest names it)")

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
docs_replay = members.get("review/SG14_DOCS_REPLAY_CHECK.txt", b"").decode("utf-8", errors="replace")
docs_match = re.search(r"RESULT: IDENTICAL .*?, (\d+) files, 0 differing paths", docs_replay)
docs_replay_count = docs_match.group(1) if docs_match else "unknown"
source_replay = members.get("review/SG14_DIFF_REPLAY_CHECK.txt", b"").decode("utf-8", errors="replace")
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
    '# SingularityLab SG-14 最终交接（封存后自动生成）',
    '',
    f'生成时间：{tnow}（Asia/Shanghai）。',
    '',
    '## 状态',
    '',
    f'**SG-14 唯一科学目标在合同口径内完成（提交方自审，待外部复核；运行 `{TAG}`：{final_line}；结构检查 {iv}）：对任意 C∞ 且全 ℝ 为正的 a，实际时空 S_a = `CosmicFlrw.spacetime a ha hpos`（全 E4，g=−dt²+a(t)²d𝐱²，timeField e₀，t∈ℝ 为宇宙固有时间）上，'
    'TimelikePlateauAverage ↔ a 为正常数（`timelikePlateauAverage_iff`），并经实际完整 comoving 最大线得 ¬(TimelikePlateauAverage ∧ CausalGeneric)（`not_TPA_and_causalGeneric`），故该候选类无 H∧New∧¬Old 见证（`no_H_new_not_old`）。**'
    '正向：实际 G_y(s)=(s,y) 为全 ℝ 单位 future timelike 最大测地线，实际 ricA G_y = −3a″/a；路线 A（A=aI₃、P=a′I₃、K=−(a″/a)I₃，正则同质束数据，非点源）经旧 `index_nonneg_regular` 与 `tidal_eq_zero_of_index_avg` 得 a″≡0，全 ℝ 正性排除非零斜率。'
    '逆向：常 a 时实际 Ricci 为零，覆盖全部全 ℝ future timelike 测地线。H/Old/New 不变，NV 未加入 New，HP 根未被调用。',
    '',
    '**范围**：只排除“空间平直、全宇宙固有时间 t∈ℝ、正 C∞ scale”的 FLRW 候选类；不排除所有 FLRW、空间曲率非零/有限宇宙时间/半线时间模型或一般非齐次时空；不是新奇异性预测，不是 C² 完成，新颖性未经精确文献比较不称首次。'
    'P-07：CLOSED — fixed full-line definitions / VACUOUS_STRICTNESS（SG-13 不变）。**P-07+：OPEN**（非空全 ℝ 测试族上的严格性与平均补偿适用性；timelike 非空、null 非空、负 Ricci 确被补偿三项分列）。',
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
    '- SG-13 封存后后继 928ac4f 的 23:40:39 四文件快照与 receipt（SG_HANDOFF 103627 bytes）随 core 的 history/ 原字节交付，标为后继记录，不混称 SG-13 N 快照（101992 bytes），不回填旧 D。',
    '- 本文件不写自身的 hash；其真实 SHA256 与字节数记录在 receipt 中，外层清单覆盖 core / receipt / 本文件。',
    '',
    '## 封存顺序（本轮实际）',
    '',
    '透明定义与完整期待类型 checkpoint（4fa03fe，早于全部证明）→ 证明 → V1 冻结与运行 sg14_run1 → 发现后段工具（review/package/outer/附录）未在 V1 内，按“改动则新 tag”冻结 V2（仅增工具，数学逐字不变）→ 在 V2 上一次独占完整增量验证 → notes 冻结为 N → BASE→V 源码 patch 与 BASE→N 文档 patch 及真实重放 → review-only D → 封存 core → 本最终交接 → 完整回读 → receipt → 外层 ZIP。N 之后不改 core 内 notes；封存后的状态只写在本外层交接中。',
    '',
    '## 控制',
    '',
    '- 正控 a≡1：度规逐项读数 = Minkowski eta（非结构 rfl）；G₀ 为实际完整单位 future timelike 最大测地线；New 成立；CausalGeneric 失败（`one_line`/`one_new`/`one_not_causalGeneric`）。',
    '- 负控 a=exp：实际完整 G₀ 上 ricA ≡ −3；直接加权积分 Q_{−3}(t₀,R) ≤ −6R ⇒ ¬PlateauAverageNonneg ⇒ ¬TimelikePlateauAverage（`plateauQ_negThree_le`/`exp_not_TPA`，审计确认不经主 iff 与矩阵路线），另经主 iff 同结论。',
    '- 范围：SG-13 proper clock 取值恰为 (−∞,0) 且无全 ℝ future timelike 测地线（`sg13_clock_range`/`sg13_scope`）；τ 不是本轮输入；未声称坐标同构。编译负控：仅导入 CosmicFlrwRigidity 时 exp 控制不可见。',
    '',
    '## 未闭（如实登记）',
    '',
    '- P-07+ 仍 OPEN：本轮是非空候选类判别，不是非空完整包严格见证；下一候选须为具有非空全 ℝ 测试族的非齐次/不同几何，并分别记录 timelike/null 非空与负 Ricci 实际发生的测试线。',
    '- 原论文全范围：C² 版本未实现；一般物理能量/压力/Λ 符号字典未形式化；高维/双覆盖未覆盖；与 Tipler/Fewster 等平均条件的精确包含关系及新颖性未确立。',
    '- 本包为提交方自审；未经外部静态复核、独立内核复验或隔离重建（增量构建，未清缓存）。Mathlib 锁不变，`.lake/packages/mathlib` 下既有未跟踪草稿为已披露旧事故，未清理。',
    '',
    '## 回读',
    '',
    '本文件写入后由 scripts/sg14_outer.py 完整回读，receipt 记录其真实 SHA256 与字节数；外层 ZIP 的 SHA256 在 cc 回复中给出，不嵌入包内任何位置。',
    '',
]
with open(handoff_path, "x", encoding="utf-8") as fh:
    fh.write("\n".join(fh_lines))
handoff_bytes = open(handoff_path, "rb").read()

# 3. receipt — records the FINAL_HANDOFF's real bytes and the raw manifest digest
receipt = {
    "project": "SingularityLab",
    "stage": "SG-14",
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
    "SingularityLab_SG14_receipt.json": receipt_bytes,
    "SingularityLab_SG14_FINAL_HANDOFF.md": handoff_bytes,
}
ROOT = "SingularityLab_SG14"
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
    expect = {"SingularityLab_SG14_core.zip", "SingularityLab_SG14_receipt.json",
              "SingularityLab_SG14_FINAL_HANDOFF.md"}
    if set(listed) != expect:
        ok = False; print("outer manifest does not list exactly the three items")
    if got != {f"{ROOT}/{n}" for n in expect} | {f"{ROOT}/SHA256SUMS"}:
        ok = False; print("outer ZIP members are not exactly the three items plus the manifest")
    for n, h in listed.items():
        if sha(z.read(f"{ROOT}/{n}")) != h:
            ok = False; print(f"outer hash mismatch {n}")
    r_in = json.loads(z.read(f"{ROOT}/SingularityLab_SG14_receipt.json"))
    if r_in["core_sha256"] != core_sha: ok = False; print("receipt core hash mismatch")
    if r_in["verified_source_point"] != V or r_in["delivery_head"] != D or r_in["documentation_freeze_N"] != N:
        ok = False; print("receipt V/D mismatch")
    h_bytes = z.read(f"{ROOT}/SingularityLab_SG14_FINAL_HANDOFF.md")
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
