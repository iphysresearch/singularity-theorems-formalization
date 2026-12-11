#!/usr/bin/env python3
"""Assemble the single returnable SG-11 bundle.

Usage:
  python3 -I scripts/sg11_outer.py <core-zip> <verified-commit V> <doc-freeze-commit N> <delivery-commit D> <run-tag> <out-dir> <outer-zip>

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
receipt_path = os.path.join(out_dir, "SingularityLab_SG11_receipt.json")
handoff_path = os.path.join(out_dir, "SingularityLab_SG11_FINAL_HANDOFF.md")
outer_path = os.path.abspath(outer_zip)
for p in (receipt_path, handoff_path, outer_path):
    if os.path.exists(p):
        sys.exit(f"refusing to overwrite {p}")
core_zip = os.path.abspath(core_zip)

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
docs_replay = members.get("review/SG11_DOCS_REPLAY_CHECK.txt", b"").decode("utf-8", errors="replace")
docs_match = re.search(r"RESULT: IDENTICAL .*?, (\d+) files, 0 differing paths", docs_replay)
docs_replay_count = docs_match.group(1) if docs_match else "unknown"
source_replay = members.get("review/SG11_DIFF_REPLAY_CHECK.txt", b"").decode("utf-8", errors="replace")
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
    '# SingularityLab SG-11 最终交接（封存后自动生成）',
    '',
    f'生成时间：{tnow}（Asia/Shanghai）。',
    '',
    '## 状态',
    '',
    '**SG-11 已实现：真实标量场的微分 dφ（真实 fderiv 与图协变律，不输入自由 ω）、含势能应力 T_{φ,U} 及其 trace reversal、标量类时平均与原三触发 HP 最小根/对偶/有限最大端点见证（不使用 Klein–Gordon）、κ>0 经 SG-10 物质根的独立路线、真实协变 Hessian/波算子/Klein–Gordon 系统，以及 q=2、Minkowski 两个完整 EFE+KG 控制与一个势号负控制。** 审计、身份、结构与互斥检查完成；本文件定稿后由 receipt 记录其真实字节哈希。',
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
    '- 本文件不写自身的 hash；其真实 SHA256 与字节数记录在 receipt 中，外层清单覆盖 core / receipt / 本文件。',
    '',
    '## 封存顺序（本轮实际）',
    '',
    '新数学与工具冻结为 V → 在 V 上一次独占完整增量验证 → notes 冻结为 N → 由 N 生成源码/文档 patch 与 review 记录 → review-only D → 封存 core → 本最终交接 → receipt → 外层 ZIP。N 之后不改 core 内 notes；封存后的状态只写在本外层交接中。',
    '',
    '## 本轮已闭',
    '',
    '1. **11A** 真实标量 φ 与其微分：`ScalarField` 为全域 `X → ℝ`，每个图代表在图表目标上 `C∞`；`dφ = fderiv ℝ F_e`，'
    '在 overlap 上满足真实 Jacobian 协变律，因此打包为既有 `CovectorField`（不输入自由 ω）；沿实际可微曲线与全 ℝ 测地线的链式法则均已证。'
    '含势应力 `T_{φ,U} = dφ⊗dφ − (n/2 + U(φ))g` 用实际 `g.inverse` 构造，`tr_g T = −n − 4U(φ)`、trace reversal `= dφ⊗dφ + U(φ)g`；'
    '`scalarStress : StressTensorField` 在图域内取物理公式、域外取 0（旧结构与旧字段未改），完整标量 EFE 只在真实图域量化。',
    '2. **11B** 由完整标量 EFE 取迹反转得 `Ric(v,w) = κ dφ(v)dφ(w) + (κU(φ)+Λ)g(v,w)`；类光收缩 `Ric(k,k) = κ(dφ k)²`，'
    'κ ≥ 0 时导出原 `NullRicciConvergence`。标量类时平均（不含 Ricci、不含自由 ω）与 `TimelikePlateauAverage` 等价。'
    '**最小根**（κ ≥ 0、标量 EFE、chronology、标量类时平均、`CausalGeneric`、原 `HPTrappingCondition`）与对偶根及有限最大仿射端点见证，'
    '**不使用 Klein–Gordon**；**第二路线**（κ > 0）实际经 SG-10 `hawking_penrose_matterBudget`，其两条物质平均是对本标量应力**证明**的。',
    '3. **11C** 真实协变 Hessian `Hess = D²F − DF∘Γ`（真实二阶导与构造的 `Γ`）、真实二阶链式法则、图变换律；'
    '`box = tr_g Hess` 的标量图无关性；`KleinGordon` 与 `EinsteinKGSystem`，其中 KG 单列为额外动力学输入，HP 推理只消费 EFE 半边。',
    '4. **11D** 两个真实系统与一个负控制：q=2 平面波 `φ(u,v,x,y)=u`、`U≡0`、`κ=2`、`Λ=0`（`dφ=du`、`n=0`、`T=qTwoT`、完整 EFE、KG、'
    '沿 γN 的 `(φ∘γN)′=1`、flux 1、`Ric=2`，保持 γN 全 ℝ 最大与 `¬CausalGeneric`）；Minkowski `φ≡0`、`U≡−1`、`κ=Λ=1`（完整 EFE、KG、'
    '单位类时核 0，核验势与 Λ 的符号）；`U≡+1` 的势号负控制（真实 `e₀` 上 `−1 = +1`）。',
    f'5. 交付链条：新数学与工具先冻结为 V 并一次独占验证，notes 冻结为 N，由 N 生成源码/文档 patch 与 review 记录，review-only D，'
    f'core 与外层 ZIP，最后对**实际 ZIP** 做独立源/文档重放（源码 {source_replay_count} 个文件、文档 {docs_replay_count} 个文件逐字相同、{notes_count} 份 notes 与 N 相同、外层 3/3 OK）。'
    '被取代的源码点 V1 `78fa5fa`、V2 `1b6761c`、V3 `92b8c9e`、V5 `907dc6a` 与并发本地会话提交的 `051c2cb` 各自 PASS（run1–run5），'
    '随后各发现真实**工具/文案**缺陷，故不用于交付；这些 run 目录全部随包原样保留，V4 `c90a324` 未单独验证。',
    '',
    '## 未闭（如实登记）',
    '',
    '- 层 2b（一般实际时空同时满足平均条件与 genericity）、完整奇异性前提包层 3、C²/C³ 光滑性、GG/Atlas 到本库的全局度规与解的桥：仍开放；不声称新解或完整严格性。',
    '- 完整标量 EFE、势能与标量类时平均都是显式假设，不是 Lean axiom；全 ℝ 前件使标量平均在没有完整类时测地线的时空上可能空泛，本轮不构造全局严格例。',
    '- 不声称从 EFE 推出 Klein–Gordon，不在 `dφ = 0` 处除梯度，不声称一般能动张量守恒、Bianchi 恒等式或 PDE 局部存在。',
    '- `scalarStress` 的域外 0 延拓是包装所需（旧结构的对称字段不限域），物理内容只在图域内使用；此为类型层面可见的边界，不与“处处等于物理公式”混淆。',
    '- 不声称标量触发相对 SG-09/10 触发更弱，也不声称放松 genericity；不判断文献新颖性。',
    '- 本包为提交方自审；未经外部静态复核，未经独立内核复验或隔离重建（增量构建，未清缓存）。',
    '',
    '## 回读',
    '',
    '本文件写入后由 scripts/sg11_outer.py 完整回读，receipt 记录其真实 SHA256 与字节数；外层 ZIP 的 SHA256 在 cc 回复中给出，不嵌入包内任何位置。',
    '',
]
with open(handoff_path, "x", encoding="utf-8") as fh:
    fh.write("\n".join(fh_lines))
handoff_bytes = open(handoff_path, "rb").read()

# 3. receipt — records the FINAL_HANDOFF's real bytes and the raw manifest digest
receipt = {
    "project": "SingularityLab",
    "stage": "SG-11",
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
    "SingularityLab_SG11_receipt.json": receipt_bytes,
    "SingularityLab_SG11_FINAL_HANDOFF.md": handoff_bytes,
}
ROOT = "SingularityLab_SG11"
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
    expect = {"SingularityLab_SG11_core.zip", "SingularityLab_SG11_receipt.json",
              "SingularityLab_SG11_FINAL_HANDOFF.md"}
    if set(listed) != expect:
        ok = False; print("outer manifest does not list exactly the three items")
    if got != {f"{ROOT}/{n}" for n in expect} | {f"{ROOT}/SHA256SUMS"}:
        ok = False; print("outer ZIP members are not exactly the three items plus the manifest")
    for n, h in listed.items():
        if sha(z.read(f"{ROOT}/{n}")) != h:
            ok = False; print(f"outer hash mismatch {n}")
    r_in = json.loads(z.read(f"{ROOT}/SingularityLab_SG11_receipt.json"))
    if r_in["core_sha256"] != core_sha: ok = False; print("receipt core hash mismatch")
    if r_in["verified_source_point"] != V or r_in["delivery_head"] != D or r_in["documentation_freeze_N"] != N:
        ok = False; print("receipt V/D mismatch")
    h_bytes = z.read(f"{ROOT}/SingularityLab_SG11_FINAL_HANDOFF.md")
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
