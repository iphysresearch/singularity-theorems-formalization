#!/usr/bin/env python3
"""Build the SG-08R sealed core ZIP (source/log/review archive) from the delivery commit.

Usage (repo root, clean worktree, HEAD = delivery commit D):
  python3 -I scripts/sg08r_package.py <delivery-commit> <verified-commit> <run-tag> <core-zip>

Differences from sg08_package.py (SG08R_CONTRACT §3–§4):
  * the run must carry FINAL_VERDICT.txt = PASS (steps + structure) and an external structural
    report (logs/<tag>.integrity.json) with verdict PASS; either failing refuses to package;
  * the code/script/config paths of D must be byte-identical to V (`git diff --name-only V D --
    <code paths>` empty), so the sealed core's source really is the verified source;
  * the ZIP comment is D, the manifest lists every member except itself, and the out-of-package
    receipt plus the FINAL_HANDOFF are written by scripts/sg08r_outer.py afterwards — the core is
    never rewritten.
Exit status 1 on any failure.
"""
import datetime, hashlib, os, subprocess, sys, zipfile, json

def final_verdict(text):
    """The LAST line of FINAL_VERDICT.txt that starts with `FINAL VERDICT:`, stripped; else None."""
    hits = [l.strip() for l in text.splitlines() if l.strip().startswith("FINAL VERDICT:")]
    return hits[-1] if hits else None

SELFTEST = "--selftest" in sys.argv
D = V = TAG = ZIP = None
if not SELFTEST:
    D, V, TAG, ZIP = sys.argv[1:5]
if SELFTEST:
    cases = [
        ("4-line PASS file", "run_verdict=RUN VERDICT: PASS\nstructure_check_exit=0\n"
                             "structure_check_report=x\nFINAL VERDICT: PASS (steps + structure)",
         "FINAL VERDICT: PASS (steps + structure)"),
        ("single-line PASS file", "FINAL VERDICT: PASS (steps + structure)\n",
         "FINAL VERDICT: PASS (steps + structure)"),
        ("FAIL file", "run_verdict=RUN VERDICT: PASS\nFINAL VERDICT: FAIL (steps rc=1, structure rc=0)",
         "FINAL VERDICT: FAIL (steps rc=1, structure rc=0)"),
        ("file without a verdict line", "run_verdict=RUN VERDICT: PASS\n", None),
        ("empty file", "", None),
    ]
    bad = 0
    for name, text, want in cases:
        got = final_verdict(text)
        good = got == want
        bad += 0 if good else 1
        print(f"{name:26s} expected={want!r:48s} got={got!r:48s} {'OK' if good else 'FAILED'}")
    gate = all(final_verdict(t) == "FINAL VERDICT: PASS (steps + structure)"
               for t in [c[1] for c in cases[:2]])
    gate = gate and not all(final_verdict(t) == "FINAL VERDICT: PASS (steps + structure)"
                            for t in [c[1] for c in cases[2:]])
    print(f"gate accepts both PASS forms and rejects FAIL/missing: {gate}")
    print("PACKAGER SELFTEST: " + ("PASS" if bad == 0 and gate else "FAIL"))
    sys.exit(0 if bad == 0 and gate else 1)


ROOT = "SingularityLab_SG08R"
CODE = ["lakefile.toml", "lake-manifest.json", "lean-toolchain", "SingularityLab.lean",
        "SingularityLab", "audit", "scripts", "CLAUDE.md"]

def git(*a, binary=False):
    r = subprocess.run(["git", *a], capture_output=True)
    if r.returncode != 0:
        sys.exit(f"git {' '.join(a)} failed (exit {r.returncode}): {r.stderr.decode()}")
    return r.stdout if binary else r.stdout.decode()

D = git("rev-parse", D).strip(); V = git("rev-parse", V).strip()
if git("rev-parse", "HEAD").strip() != D: sys.exit("HEAD is not the delivery commit")
if git("status", "--porcelain").strip(): sys.exit("worktree not clean")
if os.path.exists(ZIP): sys.exit(f"refusing to overwrite {ZIP}")
verdict = final_verdict(git("show", f"{D}:logs/{TAG}/FINAL_VERDICT.txt"))
if verdict != "FINAL VERDICT: PASS (steps + structure)":
    sys.exit(f"run does not carry FINAL VERDICT: PASS (steps + structure), got {verdict!r}")
integrity = git("show", f"{D}:logs/{TAG}.integrity.json")
if json.loads(integrity)["verdict"] != "PASS":
    sys.exit("structural report is not PASS")
diff = git("diff", "--name-only", V, D, "--", *CODE).strip()
if diff: sys.exit("code/script/config paths differ between V and D:\n" + diff)
PATHS = ["lakefile.toml", "lake-manifest.json", "lean-toolchain", "SingularityLab.lean", "SingularityLab",
         "audit", "CLAUDE.md",
         "scripts/sg08r_verify.sh", "scripts/sg08r_harness.sh", "scripts/sg08r_integrity.py",
         "scripts/sg08r_lock_controls.sh", "scripts/sg08r_identity.py", "scripts/sg08r_package.py",
         "scripts/sg08r_outer.py", "scripts/sg08r_review_diffs.sh", "scripts/gen_types_appendix_sg08.py",
         "scripts/sg02_closure.py", "scripts/lean_source_scan.py",
         "notes/SG_08_REVIEW_PACKET.md", "notes/SG_08_TYPES.md", "notes/SG_08R_REVIEW.md",
         "notes/SG_HANDOFF.md", "notes/SG_PROGRESS.md", "notes/SOURCE_MAP.md",
         "notes/CROSS_PROJECT_LOG.md", "notes/SG_07_REVIEW_PACKET.md",
         f"logs/{TAG}", f"logs/{TAG}.integrity.json", "logs/sg08_run1", "logs/sg07_run1/audit.log",
         "review/SG08R_SOURCE_DIFF.patch", "review/SG08R_DOCS_DIFF.patch", "review/SG08R_DIFF_STAT.txt",
         "review/SG08R_GIT_LOG.txt", "review/SG08R_IDENTITY_CHECKS.txt",
         "review/SG08R_DIFF_REPLAY_CHECK.txt", "review/SG08R_REPLAY_PATHS.txt",
         "review/SG08R_LOCK_CONTROLS.txt", "review/SG08R_OLD_RUN_INTEGRITY.json",
         "history/manifests"]
files = [f for f in git("ls-tree", "-r", "--name-only", D, "--", *PATHS).splitlines() if f]
for p in PATHS:
    if not any(f == p or f.startswith(p + "/") for f in files): sys.exit(f"missing in {D}: {p}")
blobs = {f: git("show", f"{D}:{f}", binary=True) for f in files}
info = blobs[f"logs/{TAG}/RUN_INFO.txt"].decode()
run_head = next(l.split("=", 1)[1] for l in info.splitlines() if l.startswith("git_head="))
if run_head != V: sys.exit(f"run head {run_head} is not the verified commit {V}")
now = datetime.datetime.now().astimezone()
readme = f"""# SingularityLab SG-08R 封存 core（SG-08 数学不变，验证/交付收口修复）

- 打包时间：{now.isoformat(timespec='seconds')}（实际日期 {now.date().isoformat()}）。
- 来源：本地 Git 仓库 `/home/disk/lean-work/Prove2Me-SingularityLab`，分支 `singularity-lab`（无 remote；未 push、未上传、未建 Proposal、未 Submit/Confirm）。
- **验证源码点 V**：`{V}`（运行 `logs/{TAG}/`，`RUN_INFO.txt` 记 `git_head={run_head}`；`FINAL_VERDICT.txt` = `{verdict}`）。
- **交付 head D**：`{D}`（ZIP 注释亦为此 hash）。D 与 V 的代码/脚本/配置/审计/指令路径逐字相同（`git diff V D -- <code paths>` 为空，由打包器强制检查）；
  V 之后只增加日志、类型附录、文档与审阅记录。
- core 内交接允许写“已验证、准备封存、待外部复核”；封存后 receipt 与 FINAL_HANDOFF 在**外层**生成，core 不再改写。
- 本 README 与 `SHA256SUMS` 为打包时生成，**不在仓库提交中**；包内其余 {len(files)} 个文件逐字取自 D 的 Git blob（`scripts/sg08r_package.py`）。
- **唯一有效清单**：包根 `SHA256SUMS`，恰好列出包内除它自身以外的全部文件（在包根执行 `sha256sum -c SHA256SUMS`）。
- 审阅状态：提交方自审；**待外部复核**（未经外部静态审阅，未经独立内核复验或隔离重建）。

## 本轮（SG-08R）实际修复

1. **验证互斥与独占日志**：`scripts/sg08r_harness.sh` 取得项目级 `flock`（跨 run tag），`mkdir` 原子独占新 run 目录，每步独占日志、唯一名称、
   `STEP_MANIFEST.tsv` 记录序号/argv/run id/wrapper PID/步骤 PID/真实 rc/起止时间；`EXIT_CODES.txt` 只含命令行，注记另存 `ANNOTATIONS.txt`。
   非 Lean 控制 `scripts/sg08r_lock_controls.sh`（临时目录、fifo 交接、无长时间 sleep）实测：同 tag 拒绝(4)、跨 tag 持锁拒绝(3) 且点名持有者、
   重复步骤名拒绝(2)、既有日志拒绝覆盖、每步恰一行 EXIT/一行 manifest。
2. **结构检查**：`scripts/sg08r_integrity.py`（源自复核包 `evidence/run_integrity_check.py`，保持失败即拒绝）在 run 结束后只读核验，
   报告写到 run 目录**之外**；`logs/{TAG}/FINAL_VERDICT.txt` 合成步骤与结构两个结论，打包器只接受两者均 PASS。
3. **真实差分与身份**：`scripts/sg08r_review_diffs.sh` 生成 BASE→V 源码 patch、BASE→D 文档 patch、V→D 逐路径分类（非文档路径即违例）、
   以及补丁对 BASE 归档的重放检查（不同路径应为空、给出比较文件数）；`scripts/sg08r_identity.py` 以干净 SG-07 日志为基线。
4. **数学冻结**：106 个模块的定义、声明类型与证明未改；只改 `Geometry/SurfaceBudgetHP.lean` 的两处注释（timeField 反演：metric/Ricci 不变、timeField 取负、
   未来锥翻转），身份脚本把该文件分类为 `documentation only (code identical)`，出现任何代码改动即 FAIL。

## 建议阅读顺序

1. `notes/SG_08R_REVIEW.md`：本轮修复范围、根因、控制结果、验证与证据边界。
2. `notes/SG_08_REVIEW_PACKET.md`：SG-08 数学与合同映射（未改）。
3. `logs/{TAG}/`：新干净运行（`STEP_MANIFEST.tsv`、`EXIT_CODES.txt`、逐模块 elaboration、审计与回归、import 正负控制、
   `FINAL_VERDICT.txt`）与 `logs/{TAG}.integrity.json`（外部结构报告）。
   `logs/sg08_run1/` 为原始（混写）历史运行，**原样保留**，其结构拒收报告见 `review/SG08R_OLD_RUN_INTEGRITY.json`。
4. `review/SG08R_SOURCE_DIFF.patch`（BASE→V）、`review/SG08R_DOCS_DIFF.patch`（BASE→D 文档）、`review/SG08R_DIFF_STAT.txt`（含 V→D 分类）、
   `review/SG08R_DIFF_REPLAY_CHECK.txt`、`review/SG08R_IDENTITY_CHECKS.txt`、`review/SG08R_LOCK_CONTROLS.txt`、`review/SG08R_GIT_LOG.txt`。
5. `notes/SG_08_TYPES.md`（只从结构检查通过的运行日志生成）、`notes/SG_HANDOFF.md`、`notes/SG_PROGRESS.md`、`notes/CROSS_PROJECT_LOG.md`。
6. `CLAUDE.md`：项目指令（本轮增补验证互斥与自动回读要求）。

## 复现

在锁定工具链与 `lake-manifest.json` 所锁 Mathlib 的已构建缓存下，于仓库根执行
`scripts/sg08r_verify.sh <新 run 标签>`（增量构建，不清缓存；不是隔离重建；项目锁被占则非零退出）；
`python3 -I scripts/gen_types_appendix_sg08.py logs/<新标签>/audit.log > notes/SG_08_TYPES.md`；
`python3 -I scripts/sg08r_identity.py logs/sg07_run1/audit.log logs/<新标签>/audit.log <V> logs/sg06_run2/audit.log`；
`scripts/sg08r_review_diffs.sh <V> <D>`；`scripts/sg08r_lock_controls.sh <输出文件>`；
`python3 -I scripts/sg08r_package.py <D> <V> <标签> <core zip>`，随后 `python3 -I scripts/sg08r_outer.py ...` 生成 receipt、FINAL_HANDOFF 与外层 ZIP。

## 文档提及但未随包的文件

- `logs/sg08_dev/`、`logs/sg06_run2/audit.log` 及更早运行日志：在仓库 D 中，不入本包。
- 任务包 `/home/disk/lean-work/SingularityLab-SG08-Review-and-SG08R-20261030/`（合同、复核报告、`CHECKS.json`、`SOURCE_REVIEW.html`、evidence）：
  用户侧文件，不入本包。
- `.lake/`（构建缓存、Mathlib）、`scratch/`、`release/`：不入本包。故本包**不能**脱离 Mathlib 缓存独立构建。
"""
out = {f"{ROOT}/{f}": b for f, b in blobs.items()}
out[f"{ROOT}/DELIVERY_README_SG08R.md"] = readme.encode()
sums = "".join(f"{hashlib.sha256(b).hexdigest()}  ./{n[len(ROOT) + 1:]}\n" for n, b in sorted(out.items()))
out[f"{ROOT}/SHA256SUMS"] = sums.encode()
with zipfile.ZipFile(ZIP, "x", zipfile.ZIP_DEFLATED) as z:
    for n in sorted(out):
        z.writestr(zipfile.ZipInfo(n, date_time=now.timetuple()[:6]), out[n], compress_type=zipfile.ZIP_DEFLATED)
    z.comment = D.encode()
ok = True
with zipfile.ZipFile(ZIP) as z:
    names = set(z.namelist())
    listed = {}
    for line in z.read(f"{ROOT}/SHA256SUMS").decode().splitlines():
        h, p = line.split("  ", 1)
        listed[f"{ROOT}/{p[2:]}"] = h
    if set(listed) != names - {f"{ROOT}/SHA256SUMS"}: ok = False; print("manifest does not match members")
    for n, h in listed.items():
        if hashlib.sha256(z.read(n)).hexdigest() != h: ok = False; print(f"hash mismatch {n}")
    for f, b in blobs.items():
        if z.read(f"{ROOT}/{f}") != b: ok = False; print(f"blob mismatch {f}")
    if z.comment.decode() != D: ok = False; print("zip comment mismatch")
zsha = hashlib.sha256(open(ZIP, "rb").read()).hexdigest()
print(f"members={len(names)} listed={len(listed)} delivery={D} verified={V} verdict={verdict}")
print(f"core_zip={os.path.abspath(ZIP)}")
print(f"core_sha256={zsha} core_bytes={os.path.getsize(ZIP)}")
print("CORE PACKAGE CHECK: " + ("PASS" if ok else "FAIL"))
sys.exit(0 if ok else 1)
