#!/usr/bin/env python3
"""Assemble the single returnable SG-15 bundle (copy of sg14_outer.py).

Usage:
  python3 -I scripts/sg15_outer.py <core-zip> <verified-commit V> <doc-freeze-commit N> <delivery-commit D> <run-tag> <out-dir> <outer-zip>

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
receipt_path = os.path.join(out_dir, "SingularityLab_SG15_receipt.json")
handoff_path = os.path.join(out_dir, "SingularityLab_SG15_FINAL_HANDOFF.md")
outer_path = os.path.abspath(outer_zip)
for p in (receipt_path, handoff_path, outer_path):
    if os.path.exists(p):
        sys.exit(f"refusing to overwrite {p}")
core_zip = os.path.abspath(core_zip)
if os.path.basename(core_zip) != "SingularityLab_SG15_core.zip":
    sys.exit("the core ZIP must be named SingularityLab_SG15_core.zip (the outer manifest names it)")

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
docs_replay = members.get("review/SG15_DOCS_REPLAY_CHECK.txt", b"").decode("utf-8", errors="replace")
docs_match = re.search(r"RESULT: IDENTICAL .*?, (\d+) files, 0 differing paths", docs_replay)
docs_replay_count = docs_match.group(1) if docs_match else "unknown"
source_replay = members.get("review/SG15_DIFF_REPLAY_CHECK.txt", b"").decode("utf-8", errors="replace")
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
_runs = sorted({rel.split("/")[1] for rel in members if re.fullmatch(r"logs/sg15_run\d+/.*", rel)})
def _rv(r):
    fv = members.get(f"logs/{r}/FINAL_VERDICT.txt")
    if fv is None: return "no FINAL_VERDICT (aborted or unfinished)"
    hits = [l.strip() for l in fv.decode().splitlines() if l.strip().startswith("FINAL VERDICT:")]
    return hits[-1] if hits else "FINAL_VERDICT without a verdict line"
runs_summary = "; ".join(f"`{r}`: {_rv(r)}" for r in _runs) or "none"
fh_lines = [
    '# SingularityLab SG-15 最终交接（封存后自动生成）',
    '',
    f'生成时间：{tnow}（Asia/Shanghai）。',
    '',
    '## 状态',
    '',
    f'**SG-15 唯一科学目标在合同口径内完成（提交方自审，待外部复核；运行 `{TAG}`：{final_line}；结构检查 {iv}）：HP1970 p539–540 能量—主压力—Λ 的精确一般字典。**',
    '任意实际 S（C∞、四维、Hausdorff、第二可数、时间定向）、独立 StressTensorField T、完整 Einstein 方程（每个 atlas 图每点）下：',
    '(a) 一般 T（不输入 type-I）：单位 SEC ↔ 任意 timelike SEC；κ>0 时物质 NEC ↔ NullRicciConvergence（任意 Λ）；精确门槛 Λ ≤ κ(T(u,u)+tr_gT/2) ↔ RicciConvergence（任意 κ、Λ）；Λ=0、κ>0 时 SEC ↔ Old；κ≥0、Λ≤0 时 SEC ⇒ Old（仅充分）。',
    '(b) 逐点真实 type-I 本征标架（Basis(Fin 4)，无连续性要求）：实际 metric trace tr_gT = −ρ+Σpᵢ（LinearMap.trace，真实逆）；Ric(v,v) = D(α²−Σβ²)+Σκ(ρ+pᵢ)βᵢ²，D = κ/2(ρ+Σp)−Λ；全部因果方向的必要充分判据：NEC ↔ ∀i ρ+pᵢ≥0，SEC ↔ ρ+Σp≥0 ∧ ∀i ρ+pᵢ≥0（压力符号由真实 timelike boost 取得），κ>0 时 Old ↔ ∀x[D≥0 ∧ ∀i ρ+pᵢ≥0]，NCC ↔ ∀x∀i ρ+pᵢ≥0。',
    '(c) HP 约定代数字典（同一切空间；Ric_HP=−Ric 为 HP 曲率约定条目，不由 g↦−g 推出）；一条闭合应用 `hawking_penrose_matterSEC`（chronology+CausalGeneric+HPTrappingCondition+EFE+κ≥0+Λ≤0+物质 SEC ⇒ 最大仿射域有限未达端点）。',
    '',
    '**口径**：等价翻译/适用判别，不是条件严格放松或新奇异性定理；压力公式与 Λ 符号为已知数学（HP1970；Maeda–Martínez 1810.02487v5 §3.1），不称新颖。type-I 是压力表达的谱型范围，一般 SEC/NEC 定理不受其缩窄。原文 (3.9) “weak energy condition” 按公式为 NCC，不同于现代 WEC。H/Old/New 不变，NV 未加入。',
    'P-07：CLOSED — fixed full-line definitions / VACUOUS_STRICTNESS（不变）。**P-07+：OPEN**。C²、高维/双覆盖、文献精确包含与新颖性：未闭。',
    '',
    '## 实际哈希与来源',
    '',
    f'- core：`{os.path.basename(core_zip)}`，{len(core_bytes)} bytes，{len(names)} 成员，SHA256 `{core_sha}`',
    f'- 验证源码点 V：`{V}`（= 有效运行 RUN_INFO 的 git_head `{run_info.get("git_head")}`）；文档冻结点 N：`{N}`；交付 head D：`{D}`（core ZIP 注释同此）',
    f'- 运行标签：`{TAG}`；run id `{rid}`',
    f'- 步骤结论：`{step_verdict}`；结构检查：`{iv}`（{nfail} 项失败）',
    f'- 结构检查覆盖：{cm} 个闭包模块、{er} 条唯一 elaboration、{cr} 条命令行',
    f'- core 内 HANDOFF SHA256 `{hsha}`（{len(handoff)} bytes）；PROGRESS SHA256 `{psha}`',
    f'- core 清单 `SHA256SUMS` 的**原始文件字节** SHA256 `{manifest_sha}`（{len(manifest_bytes)} bytes）',
    f'- core 内 notes 文件 {notes_count} 个（notes/ 全部随包）；源码重放 {source_replay_count} 个文件逐字一致，文档重放 {docs_replay_count} 个文件逐字一致（BASE 全部字节以 tar 随包）',
    f'- core 内 SG-15 运行目录（全部保留，含失败/中止）：{runs_summary}',
    '- 本文件不写自身的 hash；其真实 SHA256 与字节数记录在 receipt 中，外层清单覆盖 core / receipt / 本文件。',
    '',
    '## 封存顺序（本轮实际）',
    '',
    '透明定义与 60 条完整期待类型 checkpoint（0d36317，早于全部证明）→ 证明（4 leaf 增量检查）→ 审计/身份/工具齐备后冻结 V → 一次独占验证 → 类型附录与文档冻结 N → review 记录（BASE tar、源码与文档真实重放、锁控制、Mathlib 只读记录、打包器自检）→ review-only D → core → 本交接完整回读 → receipt → outer。',
    '',
    '## 控制',
    '',
    '- A：旧 Minkowski T=η、κ=Λ=1、全 EFE；type-I ρ=−1、pᵢ=1，实际 trace 4、D=0，判据与 Old 成立；Λ=1>0 时 SEC 与 Old 同真（Λ≤0 非必要）。未称 H。',
    '- B：SG-14 实际 CosmicFlrw a=exp、独立 T=0、κ=1、Λ=3：Ric=3g、Scal=12、所有 chart 完整 EFE；SEC/NEC 真；实际完整单位 comoving 线 Ric=−3 ⇒ ¬Old；否定“任意 Λ 下 SEC⇒Old”。不称完整/最大 de Sitter 或全时空因果完备。',
    '- C：η 向量空间上 diag(1,−1,−1,−1)（b₀ 破 SEC、NEC 成立）与 diag(0,−1,1,1)（null b₀+b₁ 破 NEC、unit √2b₀+b₁ 破 SEC），真实 trace −4/1；未称满足 EFE/H。',
    '- D：旧 κ=0 negDtT：全 EFE、NCC 真、物质 NEC 在实际 null kN 失败（κ>0 不可删）。编译负控：仅导入 PrincipalPressure 时 HP 应用不可见。',
    '',
    '## 未闭（如实登记）',
    '',
    '- P-07+ 仍 OPEN：非空完整包须在同一实际时空验证 H/New/¬Old 与所需 timelike/null 测试族；本轮字典用于区分物质 SEC、几何 Old、Λ 有效应力与平均 New，不构成见证。',
    '- 原论文全范围：C² 版本未实现；高维/双覆盖未覆盖；Hawking–Ellis 全谱型分类与现代 WEC/DEC 百科未做；与 Tipler/Fewster 等平均条件的精确包含关系及新颖性未确立。',
    '- 本包为提交方自审；未经外部静态复核、独立内核复验或隔离重建（增量构建，未清缓存）。Mathlib 锁不变，`.lake/packages/mathlib` 下既有未跟踪草稿为已披露旧事故，保持原状。Git 原始对象未随包，不称完整 Git 历史可独立复算。',
    '',
    '## 回读',
    '',
    '本文件写入后由 scripts/sg15_outer.py 完整回读，receipt 记录其真实 SHA256 与字节数；外层 ZIP 的 SHA256 在 cc 回复中给出，不嵌入包内任何位置。',
    '',
]
with open(handoff_path, "x", encoding="utf-8") as fh:
    fh.write("\n".join(fh_lines))
handoff_bytes = open(handoff_path, "rb").read()

# 3. receipt — records the FINAL_HANDOFF's real bytes and the raw manifest digest
receipt = {
    "project": "SingularityLab",
    "stage": "SG-15",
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
    "sg15_runs_in_core": runs_summary,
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
    "SingularityLab_SG15_receipt.json": receipt_bytes,
    "SingularityLab_SG15_FINAL_HANDOFF.md": handoff_bytes,
}
ROOT = "SingularityLab_SG15"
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
    expect = {"SingularityLab_SG15_core.zip", "SingularityLab_SG15_receipt.json",
              "SingularityLab_SG15_FINAL_HANDOFF.md"}
    if set(listed) != expect:
        ok = False; print("outer manifest does not list exactly the three items")
    if got != {f"{ROOT}/{n}" for n in expect} | {f"{ROOT}/SHA256SUMS"}:
        ok = False; print("outer ZIP members are not exactly the three items plus the manifest")
    for n, h in listed.items():
        if sha(z.read(f"{ROOT}/{n}")) != h:
            ok = False; print(f"outer hash mismatch {n}")
    r_in = json.loads(z.read(f"{ROOT}/SingularityLab_SG15_receipt.json"))
    if r_in["core_sha256"] != core_sha: ok = False; print("receipt core hash mismatch")
    if r_in["verified_source_point"] != V or r_in["delivery_head"] != D or r_in["documentation_freeze_N"] != N:
        ok = False; print("receipt V/D mismatch")
    h_bytes = z.read(f"{ROOT}/SingularityLab_SG15_FINAL_HANDOFF.md")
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
