#!/usr/bin/env python3
"""Assemble the single returnable SG-16 bundle (copy of sg15_outer.py).

Usage:
  python3 -I scripts/sg16_outer.py <core-zip> <verified-commit V> <doc-freeze-commit N> <delivery-commit D> <run-tag> <out-dir> <outer-zip>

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
receipt_path = os.path.join(out_dir, "SingularityLab_SG16_receipt.json")
handoff_path = os.path.join(out_dir, "SingularityLab_SG16_FINAL_HANDOFF.md")
outer_path = os.path.abspath(outer_zip)
for p in (receipt_path, handoff_path, outer_path):
    if os.path.exists(p):
        sys.exit(f"refusing to overwrite {p}")
core_zip = os.path.abspath(core_zip)
if os.path.basename(core_zip) != "SingularityLab_SG16_core.zip":
    sys.exit("the core ZIP must be named SingularityLab_SG16_core.zip (the outer manifest names it)")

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
docs_replay = members.get("review/SG16_DOCS_REPLAY_CHECK.txt", b"").decode("utf-8", errors="replace")
docs_match = re.search(r"RESULT: IDENTICAL .*?, (\d+) files, 0 differing paths", docs_replay)
docs_replay_count = docs_match.group(1) if docs_match else "unknown"
source_replay = members.get("review/SG16_DIFF_REPLAY_CHECK.txt", b"").decode("utf-8", errors="replace")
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
_runs = sorted({rel.split("/")[1] for rel in members if re.fullmatch(r"logs/sg16_run\d+/.*", rel)})
def _rv(r):
    fv = members.get(f"logs/{r}/FINAL_VERDICT.txt")
    if fv is None: return "no FINAL_VERDICT (aborted or unfinished)"
    hits = [l.strip() for l in fv.decode().splitlines() if l.strip().startswith("FINAL VERDICT:")]
    return hits[-1] if hits else "FINAL_VERDICT without a verdict line"
runs_summary = "; ".join(f"`{r}`: {_rv(r)}" for r in _runs) or "none"
fh_lines = [
    '# SingularityLab SG-16 最终交接（封存后自动生成）',
    '',
    f'生成时间：{tnow}（Asia/Shanghai）。',
    '',
    '## 状态',
    '',
    f'**SG-16 唯一科学目标在合同口径内完成（提交方自审，待外部复核；运行 `{TAG}`：{final_line}；结构检查 {iv}）：绝对可积共同域内的精确 ANEC 字典与当前半线条件判别。**',
    '(a) 任意连续 L¹ r：实数 R→∞ 的完整极限 Q_r(a,R)→∫r、halfQ→∫_(a,∞) r、反射 halfQ→∫_(−∞,a] r（旧区间积分真实识别为集合积分，|r| 支配收敛）；原 ε/R₀ 量词双向：PAN ↔ ∫r≥0，Forward ↔ 全部尾积分≥0，TwoSided ↔ 全部 0≤F(a)≤∫r；零总量时 TwoSided ↔ r≡0（连续 FTC，逐点）。',
    '(b) 任意实际 S 的全部原完整测试线，在透明 L¹ 共同域上：TimelikePA ↔ timelike 完整 ∫Ric≥0（averaged timelike convergence，非 AWEC）；NullPA ↔ null 完整 ∫Ric≥0；NullHalf ↔ 每条 null 线每个起点 past/future ≥0；原 New ↔ 三者合取；零总量 null 线只推出该线 Ric 收缩为 0。独立 T、完整 EFE、κ>0、任意 Λ：null L¹ 域一致、∫Ric=κ∫T(G′,G′)、NullPA ↔ 物质完整 ANEC、NullHalf ↔ 物质 past/future 全非负。',
    '(c) 实际平面波每条完整测地线 Ricci 收缩 L¹（c=0 恒零单列，c≠0 真实仿射换元）。q₃：原 New 两项真、实际最大完整 γT/γN 在 s=0 处 Ric=−1、¬Old。controlQ：全部完整 timelike/null 总积分≥0 且原 TimelikePA/NullPA 真，但 NullHalf 在实际 γN 起点 3 失败。两者均 ¬CausalGeneric。',
    '',
    '**口径**：本轮 ANEC 只指明确的 L¹ 子域（FOP gr-qc/0609007v3 Eq.(1) 的完整仿射 null 无权积分）；不涵盖条件收敛/liminf/mollifier/achronal-only/QFT 读法或 Tipler/Fewster 整套定理；初等 L¹ 极限与 primitive 结果不称首次或新颖；沿线 Ric≡0 不推出潮汐/Weyl 为零或 genericity 失败。H/Old/New 与平均定义不变，可积性不加入 New。',
    'P-07：CLOSED — fixed full-line definitions / VACUOUS_STRICTNESS（不变）。**P-07+：OPEN**（q₃/controlQ 平面波 ¬CausalGeneric，不是完整 H 见证）。C²、高维/双覆盖、完整文献比较与新颖性：未闭。',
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
    f'- core 内 SG-16 运行目录（全部保留，含失败/中止）：{runs_summary}',
    '- 本文件不写自身的 hash；其真实 SHA256 与字节数记录在 receipt 中，外层清单覆盖 core / receipt / 本文件。',
    '',
    '## 封存顺序（本轮实际）',
    '',
    '透明定义与 37 条完整期待类型 checkpoint C1（07eee86，早于全部证明）→ 标量证明 → R1 期待类型修订为 42 条（早于时空/物质/平面波证明）→ 证明（7 leaf 增量检查）→ 审计/身份/工具齐备后冻结 V → 一次独占验证 → 类型附录与文档冻结 N → review 记录（BASE tar、源码与文档真实重放、锁控制、Mathlib 只读记录、打包器自检）→ review-only D → core → 本交接完整回读 → receipt → outer。',
    '',
    '## 控制',
    '',
    '- A（q₃=φ(t+5)−φ(t)+φ(t−5)）：紧支、L¹、total=J≥2、prefix 公式与两侧界经一般分类得 TwoSided；实际平面波 L¹ 域、原 New、γT/γN 实际最大完整且 s=0 处 Ric=−1、¬RicciConvergence、¬CausalGeneric。',
    '- B（旧 controlQ）：total=J、futurePart(3)=−J；实际平面波 L¹ 域、全部完整 timelike/null 总积分=|c|J≥0、原 TimelikePA/NullPA 经一般桥成立、NullHalf 在实际 γN 起点 3 失败；γT/γN 实际存在，¬CausalGeneric。',
    '- C（可选 q₀=φ(t)−φ(t−5)）：total 0、PAN 真、TwoSided 假（零总量刚性）。编译负控：仅导入 AverageIntegralLimit 时任意 S 的 New 字典不可见，闭包无任何 Geometry 模块。',
    '',
    '## 未闭（如实登记）',
    '',
    '- P-07+ 仍 OPEN：非空完整包须在同一实际时空验证 genericity、chronology、触发、New、¬Old 与所需完整 timelike/null 测试族；本轮平面波为平行 null 的 nongeneric 模型，只作条件比较控制。',
    '- 非 L¹/条件收敛平均、与 Tipler/Fewster 具体定理的完整假设包含、原 C² 范围、高维/双覆盖均未覆盖；文献新颖性未确立。',
    '- 本包为提交方自审；未经外部静态复核、独立内核复验或隔离重建（增量构建，未清缓存）。Mathlib 锁不变，`.lake/packages/mathlib` 下既有未跟踪草稿为已披露旧事故，保持原状。Git 原始对象未随包，不称完整 Git 历史可独立复算。',
    '',
    '## 回读',
    '',
    '本文件写入后由 scripts/sg16_outer.py 完整回读，receipt 记录其真实 SHA256 与字节数；外层 ZIP 的 SHA256 在 cc 回复中给出，不嵌入包内任何位置。',
    '',
]
with open(handoff_path, "x", encoding="utf-8") as fh:
    fh.write("\n".join(fh_lines))
handoff_bytes = open(handoff_path, "rb").read()

# 3. receipt — records the FINAL_HANDOFF's real bytes and the raw manifest digest
receipt = {
    "project": "SingularityLab",
    "stage": "SG-16",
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
    "sg16_runs_in_core": runs_summary,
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
    "SingularityLab_SG16_receipt.json": receipt_bytes,
    "SingularityLab_SG16_FINAL_HANDOFF.md": handoff_bytes,
}
ROOT = "SingularityLab_SG16"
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
    expect = {"SingularityLab_SG16_core.zip", "SingularityLab_SG16_receipt.json",
              "SingularityLab_SG16_FINAL_HANDOFF.md"}
    if set(listed) != expect:
        ok = False; print("outer manifest does not list exactly the three items")
    if got != {f"{ROOT}/{n}" for n in expect} | {f"{ROOT}/SHA256SUMS"}:
        ok = False; print("outer ZIP members are not exactly the three items plus the manifest")
    for n, h in listed.items():
        if sha(z.read(f"{ROOT}/{n}")) != h:
            ok = False; print(f"outer hash mismatch {n}")
    r_in = json.loads(z.read(f"{ROOT}/SingularityLab_SG16_receipt.json"))
    if r_in["core_sha256"] != core_sha: ok = False; print("receipt core hash mismatch")
    if r_in["verified_source_point"] != V or r_in["delivery_head"] != D or r_in["documentation_freeze_N"] != N:
        ok = False; print("receipt V/D mismatch")
    h_bytes = z.read(f"{ROOT}/SingularityLab_SG16_FINAL_HANDOFF.md")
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
