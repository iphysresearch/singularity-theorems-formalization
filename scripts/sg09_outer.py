#!/usr/bin/env python3
"""Assemble the single returnable SG-09 bundle.

Usage:
  python3 -I scripts/sg09_outer.py <core-zip> <verified-commit> <delivery-commit> <run-tag> <out-dir>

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
import datetime, hashlib, json, os, sys, zipfile

core_zip, V, D, TAG, out_dir = sys.argv[1:6]
out_dir = os.path.abspath(out_dir)
os.makedirs(out_dir, exist_ok=True)
receipt_path = os.path.join(out_dir, "SingularityLab_SG09_receipt.json")
handoff_path = os.path.join(out_dir, "SingularityLab_SG09_FINAL_HANDOFF.md")
outer_path = os.path.join(out_dir, "SingularityLab_SG09_review.zip")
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

# 2. FINAL_HANDOFF first (it must not contain its own hash, so it is frozen before the receipt)
fh_lines = [
    "# SingularityLab SG-09 最终交接（封存后自动生成）",
    "",
    f"生成时间：{now.isoformat(timespec='seconds')}（Asia/Shanghai）。",
    "",
    "## 状态",
    "",
    "**SG-09 已实现点源有限窗口共轭、真实光锥退出、三分支统一与对偶、有限最大仿射端点见证，"
    "并在实际 q≡2 平面波上给出点源控制与 K=0 负对照。** 09A–09D 全部编译通过；审计、身份、"
    "结构与互斥检查完成；本文件定稿后由 receipt 记录其真实字节哈希。",
    "",
    "## 实际哈希与来源",
    "",
    f"- core：`{os.path.basename(core_zip)}`，{len(core_bytes)} bytes，{len(names)} 成员，SHA256 `{core_sha}`",
    f"- 验证源码点 V：`{V}`；交付 head D：`{D}`（core ZIP 注释同此）",
    f"- 运行标签：`{TAG}`；run id `{run_info.get('run_id')}`",
    f"- 步骤结论：`{step_verdict}`；结构检查：`{integrity['verdict']}`（{len(integrity['failures'])} 项失败）",
    f"- 结构检查覆盖：{integrity['closure_modules']} 个闭包模块、{integrity['elaboration_rows']} 条唯一 elaboration、"
    f"{integrity['command_rows']} 条命令行",
    f"- core 内 HANDOFF SHA256 `{sha(handoff)}`；PROGRESS SHA256 `{sha(progress)}`",
    f"- core 清单 `SHA256SUMS` 的**原始文件字节** SHA256 `{manifest_sha}`（{len(manifest_bytes)} bytes）",
    "- 本文件不写自身的 hash；其真实 SHA256 与字节数记录在 receipt 中，外层清单覆盖 core / receipt / 本文件。",
    "",
    "## 本轮已闭",
    "",
    "1. **09A** 点源有限窗口共轭判据（不在源点取逆，不用半线聚焦或旧点态捷径）。",
    "2. **09B** 点源有限预算谓词、真实光锥退出、紧 EFut、future/过去点源 trapped singleton 与两根及见证。",
    "3. **09C** 三选一统一触发、时间对偶、主根与对偶根、有限最大仿射端点见证；旧半线条件 ⟹ 新触发，"
    "并由此重导 SG-06 根（新名，旧证明体冻结）。",
    "4. **09D** 实际 q≡2 平面波上的真实 Jacobi 族与有限预算（经实际曲率，非半线捷径）取得真实共轭点；"
    "该时空仍 `¬CausalGeneric` 且 γN 全 ℝ 最大；K=0 点源矩阵负对照 `¬PlateauFocusingBudget`。",
    "5. SG-08R 五项首修：辅助 manifest 哈希取原始字节、FINAL_HANDOFF 不自嵌 hash、run1 标历史、"
    "执行所需脚本全部随包、记录明确 `record_basis`。",
    "",
    "## 未闭（如实登记）",
    "",
    "- 层 2b（一般实际时空同时满足平均条件与 genericity）与完整奇异性前提包层 3：仍开放，本轮不尝试；"
    "q≡2 控制**不**关闭它们（该时空非 generic）。",
    "- C² 光滑性、Einstein/物质桥、原光锥文字等价：仍开放。",
    "- 点源预算不是最弱条件，也**不**等价于把旧 `HPTrappingCondition` 的字面 null 半线删去：新触发是几何与"
    "曲率预算的联合条件。",
    "- 本包为提交方自审；未经外部静态复核，未经独立内核复验或隔离重建（增量构建，未清缓存）。",
    "",
    "## 回读",
    "",
    "本文件写入后由 `scripts/sg09_outer.py` 完整回读，receipt 记录其真实 SHA256 与字节数；"
    "外层 ZIP 的 SHA256 在 cc 回复中给出，不嵌入包内任何位置。",
    "",
]
with open(handoff_path, "x", encoding="utf-8") as fh:
    fh.write("\n".join(fh_lines))
handoff_bytes = open(handoff_path, "rb").read()

# 3. receipt — records the FINAL_HANDOFF's real bytes and the raw manifest digest
receipt = {
    "project": "SingularityLab",
    "stage": "SG-09",
    "core_zip": core_zip,
    "core_sha256": core_sha,
    "core_bytes": len(core_bytes),
    "core_members": len(names),
    "core_manifest_sha256_raw_bytes": manifest_sha,
    "core_manifest_bytes": len(manifest_bytes),
    "core_zip_comment_delivery_head": D,
    "delivery_head": D,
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
    "SingularityLab_SG09_receipt.json": receipt_bytes,
    "SingularityLab_SG09_FINAL_HANDOFF.md": handoff_bytes,
}
ROOT = "SingularityLab_SG09"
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
    expect = {"SingularityLab_SG09_core.zip", "SingularityLab_SG09_receipt.json",
              "SingularityLab_SG09_FINAL_HANDOFF.md"}
    if set(listed) != expect:
        ok = False; print("outer manifest does not list exactly the three items")
    if got != {f"{ROOT}/{n}" for n in expect} | {f"{ROOT}/SHA256SUMS"}:
        ok = False; print("outer ZIP members are not exactly the three items plus the manifest")
    for n, h in listed.items():
        if sha(z.read(f"{ROOT}/{n}")) != h:
            ok = False; print(f"outer hash mismatch {n}")
    r_in = json.loads(z.read(f"{ROOT}/SingularityLab_SG09_receipt.json"))
    if r_in["core_sha256"] != core_sha: ok = False; print("receipt core hash mismatch")
    if r_in["verified_source_point"] != V or r_in["delivery_head"] != D:
        ok = False; print("receipt V/D mismatch")
    h_bytes = z.read(f"{ROOT}/SingularityLab_SG09_FINAL_HANDOFF.md")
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
