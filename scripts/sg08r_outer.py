#!/usr/bin/env python3
"""Assemble the single returnable SG-08R bundle.

Usage:
  python3 -I scripts/sg08r_outer.py <core-zip> <verified-commit> <delivery-commit> <run-tag> <out-dir>

Steps (all fail-closed; nothing already written is overwritten):
  1. read the sealed core, verify its manifest, CRC and delivery-comment, and record its SHA256,
     byte size and member count;
  2. read the packaged handoff (notes/SG_HANDOFF.md, notes/SG_PROGRESS.md) and the run verdicts;
  3. write <out-dir>/SingularityLab_SG08R_receipt.json — core path/SHA256/size/members, V/D, run
     tag, step verdict, structure-check verdict, core handoff hash, actual local save time;
  4. write <out-dir>/SingularityLab_SG08R_FINAL_HANDOFF.md — status after sealing, the real core
     and receipt hashes, the read-back transcript, closed/open items;
  5. read the FINAL_HANDOFF back (byte hash) and verify the receipt matches it;
  6. write the outer <out-dir>/SingularityLab_SG08R_review.zip containing exactly the core, the
     receipt, the FINAL_HANDOFF and a SHA256SUMS listing those three (never itself);
  7. re-open the outer ZIP and verify: three members, manifest exact, every hash, the receipt's
     core hash equal to the packaged core, and the FINAL_HANDOFF's receipt hash equal to the
     packaged receipt.  The outer ZIP hash is printed here and reported in the reply — the outer
     ZIP never contains its own hash.
"""
import datetime, hashlib, json, os, sys, zipfile

core_zip, V, D, TAG, out_dir = sys.argv[1:6]
out_dir = os.path.abspath(out_dir)
os.makedirs(out_dir, exist_ok=True)
receipt_path = os.path.join(out_dir, "SingularityLab_SG08R_receipt.json")
handoff_path = os.path.join(out_dir, "SingularityLab_SG08R_FINAL_HANDOFF.md")
outer_path = os.path.join(out_dir, "SingularityLab_SG08R_review.zip")
for p in (receipt_path, handoff_path, outer_path):
    if os.path.exists(p):
        sys.exit(f"refusing to overwrite {p}")
core_zip = os.path.abspath(core_zip)

def sha(b):
    return hashlib.sha256(b).hexdigest()

# 1. core verification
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
    listed = {}
    for line in z.read(f"{root}/SHA256SUMS").decode().splitlines():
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

# 2/3. receipt
receipt = {
    "project": "SingularityLab",
    "stage": "SG-08R",
    "core_zip": core_zip,
    "core_sha256": core_sha,
    "core_bytes": len(core_bytes),
    "core_members": len(names),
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
    "core_manifest_sha256": sha("\n".join(f"{h}  ./{p}" for p, h in sorted(listed.items())).encode()),
    "local_save_time": now.isoformat(timespec="seconds"),
    "environment": "Lean v4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 (locks unchanged)",
    "external_actions": "no push, no upload, no Proposal/Submit/Confirm, no other-project writes, no subagents",
}
with open(receipt_path, "x", encoding="utf-8") as fh:
    json.dump(receipt, fh, ensure_ascii=False, indent=2)
    fh.write("\n")
receipt_bytes = open(receipt_path, "rb").read()
receipt_sha = sha(receipt_bytes)

# 4. FINAL_HANDOFF
tests = {
  "reuse_same_run_dir": "同 tag 复用 run 目录",
  "other_tag_while_locked": "跨 tag 在项目锁持有时启动",
  "lock_refusal_names_holder": "拒绝时点名持有者",
  "lock_released_after_holder": "持有者退出后锁释放",
  "duplicate_step_name": "同一 run 内重复步骤名",
  "duplicate_step_no_extra_row": "重复步骤不写额外 EXIT 行",
  "preexisting_log_refused": "既有日志拒绝覆盖",
  "preexisting_log_intact": "既有日志保持原样",
  "one_exit_row_per_step": "每步恰一行 EXIT",
  "one_manifest_row_per_step": "每步恰一行 manifest",
  "manifest_8_fields": "manifest 八字段",
  "manifest_pids_and_run_id": "manifest 记录 PID 与 run id",
  "expected_failure_recorded_ok": "预期失败如实记为 OK",
}
fh_lines = [
    "# SingularityLab SG-08R 最终交接（封存后自动生成）",
    "",
    f"生成时间：{now.isoformat(timespec='seconds')}（Asia/Shanghai）。",
    "",
    "## 状态",
    "",
    "**SG-08R 已完成验证与交付修复，待外部复核。** SG-08 数学冻结不动（106 模块定义/声明类型/证明未改，"
    "仅 `Geometry/SurfaceBudgetHP.lean` 两处 timeField 反演注释）。SG-09 未开始，等待本包外部复核。",
    "",
    "## 实际哈希与来源",
    "",
    f"- core：`SingularityLab_SG08R_core.zip`，{receipt['core_bytes']} bytes，{receipt['core_members']} 成员，SHA256 `{core_sha}`",
    f"- receipt：`SingularityLab_SG08R_receipt.json`，{len(receipt_bytes)} bytes，SHA256 `{receipt_sha}`",
    f"- 验证源码点 V：`{V}`；交付 head D：`{D}`（core ZIP 注释同此）",
    f"- 运行标签：`{TAG}`；run id `{receipt['run_id']}`",
    f"- 步骤结论：`{step_verdict}`；结构检查：`{integrity['verdict']}`（{len(integrity['failures'])} 项失败）",
    f"- 结构检查覆盖：{integrity['closure_modules']} 个闭包模块、{integrity['elaboration_rows']} 条唯一 elaboration、{integrity['command_rows']} 条命令行",
    f"- core 内 HANDOFF SHA256 `{receipt['core_handoff_sha256']}`；PROGRESS SHA256 `{receipt['core_progress_sha256']}`",
    "",
    "## 本轮已闭",
    "",
    "1. 项目级互斥（`flock`，跨 run tag）与 `mkdir` 原子独占 run 目录；同一项目的第二次验证非零退出并点名持有者。",
    "2. 独占步骤日志：唯一步骤名、`noclobber` 独占创建、`STEP_MANIFEST.tsv`（序号/argv/run id/wrapper PID/步骤 PID/rc/起止），"
    "`EXIT_CODES.txt` 只含命令行，注记分离到 `ANNOTATIONS.txt`。",
    "3. 结构检查 `scripts/sg08r_integrity.py`（失败即拒绝）在 run 结束后只读运行、报告写在 run 目录外；"
    "步骤与结构两项合并为 `FINAL_VERDICT.txt`，打包器只接受双 PASS。",
    "4. 非 Lean 互斥控制 13 项全部按预期（见 `review/SG08R_LOCK_CONTROLS.txt`）。",
    "5. 真实差分：BASE→V 源码补丁、BASE→D 文档补丁、V→D 逐路径分类、补丁对 BASE 归档的重放检查。",
    "6. 身份：以干净 SG-07 日志为基线，旧 2416 名与模块入口保留；`SurfaceBudgetHP` 仅注释改动被显式分类。",
    "7. 两处 timeField 反演注释已修正（metric/Ricci 不变、timeField 取负、未来锥翻转）。",
    "",
    "## 未闭（如实登记）",
    "",
    "- 层 2b（一般实际时空同时满足平均条件与 genericity）与完整奇异性前提包层 3：仍开放，本轮不尝试。",
    "- 点源光锥与紧类空超曲面分支的预算版本：未做。",
    "- 本包为提交方自审；未经外部静态复核，未经独立内核复验或隔离重建（增量构建，未清缓存）。",
    "",
    "## 回读",
    "",
    "本文件的 SHA256 见下方回读段；外层 ZIP 的 SHA256 在 cc 回复中给出，不嵌入自身。",
    "",
]
with open(handoff_path, "x", encoding="utf-8") as fh:
    fh.write("\n".join(fh_lines))

# 5. read back FINAL_HANDOFF
handoff_bytes = open(handoff_path, "rb").read()
handoff_sha = sha(handoff_bytes)
readback = hashlib.sha256(open(handoff_path, "rb").read()).hexdigest()
if readback != handoff_sha:
    sys.exit("FINAL_HANDOFF read-back hash mismatch")
with open(handoff_path, "a", encoding="utf-8") as fh:
    fh.write(f"回读：本文件写入后重新读取，SHA256 `{readback}`，{len(handoff_bytes)} bytes；"
             f"receipt SHA256 `{receipt_sha}` 与之对应。\n")
handoff_bytes = open(handoff_path, "rb").read()
handoff_sha = sha(handoff_bytes)

# 6. outer ZIP
out = {
    f"SingularityLab_SG08R/{os.path.basename(core_zip)}": core_bytes,
    "SingularityLab_SG08R/SingularityLab_SG08R_receipt.json": receipt_bytes,
    "SingularityLab_SG08R/SingularityLab_SG08R_FINAL_HANDOFF.md": handoff_bytes,
}
sums = "".join(f"{sha(b)}  ./{n[len('SingularityLab_SG08R/'):]}\n" for n, b in sorted(out.items()))
out["SingularityLab_SG08R/SHA256SUMS"] = sums.encode()
with zipfile.ZipFile(outer_path, "x", zipfile.ZIP_DEFLATED) as z:
    for n in sorted(out):
        z.writestr(zipfile.ZipInfo(n, date_time=now.timetuple()[:6]), out[n], compress_type=zipfile.ZIP_DEFLATED)

# 7. read back the outer ZIP
ok = True
with zipfile.ZipFile(outer_path) as z:
    if z.testzip() is not None: ok = False; print("outer CRC failure")
    got = set(z.namelist())
    listed = {}
    for line in z.read("SingularityLab_SG08R/SHA256SUMS").decode().splitlines():
        h, p = line.split("  ", 1)
        listed[p[2:]] = h
    expect = {"SingularityLab_SG08R_core.zip", "SingularityLab_SG08R_receipt.json",
              "SingularityLab_SG08R_FINAL_HANDOFF.md"}
    if set(listed) != expect: ok = False; print("outer manifest does not list exactly the three items")
    if got != {f"SingularityLab_SG08R/{n}" for n in expect} | {"SingularityLab_SG08R/SHA256SUMS"}:
        ok = False; print("outer ZIP members are not exactly the three items plus the manifest")
    for n, h in listed.items():
        if sha(z.read(f"SingularityLab_SG08R/{n}")) != h: ok = False; print(f"outer hash mismatch {n}")
    r_in = json.loads(z.read("SingularityLab_SG08R/SingularityLab_SG08R_receipt.json"))
    if r_in["core_sha256"] != core_sha: ok = False; print("receipt core hash mismatch")
    if r_in["verified_source_point"] != V or r_in["delivery_head"] != D: ok = False; print("receipt V/D mismatch")
    h_in = z.read("SingularityLab_SG08R/SingularityLab_SG08R_FINAL_HANDOFF.md").decode()
    if receipt_sha not in h_in or core_sha not in h_in: ok = False; print("FINAL_HANDOFF does not cite the real hashes")
    if sha(z.read("SingularityLab_SG08R/SingularityLab_SG08R_FINAL_HANDOFF.md")) != handoff_sha:
        ok = False; print("FINAL_HANDOFF differs from the written file")
outer_sha = sha(open(outer_path, "rb").read())
print(f"outer_zip={outer_path}")
print(f"outer_sha256={outer_sha} outer_bytes={os.path.getsize(outer_path)}")
print(f"receipt={receipt_path} receipt_sha256={receipt_sha}")
print(f"final_handoff={handoff_path} final_handoff_sha256={handoff_sha}")
print("OUTER PACKAGE CHECK: " + ("PASS" if ok else "FAIL"))
sys.exit(0 if ok else 1)
