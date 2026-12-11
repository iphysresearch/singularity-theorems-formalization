#!/usr/bin/env python3
"""Build the SG-05 delivery package from the delivery commit.

Usage (repo root, clean worktree, HEAD = delivery commit):
  python3 -I scripts/sg05_package.py <delivery-commit> <verified-commit> <run-tag> <zip-path>
Every packaged file except DELIVERY_README_SG05.md and SHA256SUMS is copied byte-for-byte from the
blob of the delivery commit (`git show <commit>:<path>`); the README records the actual date, the
verification source point and the delivery head; SHA256SUMS lists every packaged file except
itself.  The ZIP comment is the delivery commit hash.  After writing, the ZIP is re-read and
checked (manifest exact, hashes, blobs).  Exit status 1 on any failure.
"""
import datetime, hashlib, io, os, subprocess, sys, zipfile

D, V, TAG, ZIP = sys.argv[1:5]
ROOT = "SingularityLab_SG05"
def git(*a, binary=False):
    r = subprocess.run(["git", *a], capture_output=True)
    if r.returncode != 0:
        sys.exit(f"git {' '.join(a)} failed: {r.stderr.decode()}")
    return r.stdout if binary else r.stdout.decode()
D = git("rev-parse", D).strip(); V = git("rev-parse", V).strip()
if git("rev-parse", "HEAD").strip() != D: sys.exit("HEAD is not the delivery commit")
if git("status", "--porcelain").strip(): sys.exit("worktree not clean")
if os.path.exists(ZIP): sys.exit(f"refusing to overwrite {ZIP}")
PATHS = ["lakefile.toml", "lake-manifest.json", "lean-toolchain", "SingularityLab.lean", "SingularityLab", "audit",
         "CLAUDE.md",
         "scripts/sg05_verify.sh", "scripts/sg02_closure.py", "scripts/lean_source_scan.py",
         "scripts/gen_types_appendix_sg05.py", "scripts/sg05_identity.py", "scripts/sg05_package.py",
         "notes/SG_05_REVIEW_PACKET.md", "notes/SG_05_TYPES.md", "notes/SG_HANDOFF.md", "notes/SG_PROGRESS.md",
         "notes/SOURCE_MAP.md", "notes/CROSS_PROJECT_LOG.md", "notes/SG_04_REVIEW_PACKET.md",
         f"logs/{TAG}", "review/SG05_SOURCE_DIFF.patch", "review/SG05_DOCS_DIFF.patch", "review/SG05_DIFF_STAT.txt",
         "review/SG05_GIT_LOG.txt", "review/SG05_IDENTITY_CHECKS.txt", "review/SG05_DIFF_REPLAY_CHECK.txt",
         "history/manifests"]
files = [f for f in git("ls-tree", "-r", "--name-only", D, "--", *PATHS).splitlines() if f]
for p in PATHS:
    if not any(f == p or f.startswith(p + "/") for f in files): sys.exit(f"missing in {D}: {p}")
blobs = {f: git("show", f"{D}:{f}", binary=True) for f in files}
verdict = blobs[f"logs/{TAG}/VERDICT.txt"].decode().strip()
info = blobs[f"logs/{TAG}/RUN_INFO.txt"].decode()
run_head = next(l.split("=", 1)[1] for l in info.splitlines() if l.startswith("git_head="))
if run_head != V: sys.exit(f"run head {run_head} is not the verified commit {V}")
now = datetime.datetime.now().astimezone()
n_lean = sum(1 for f in files if f.startswith("SingularityLab/") and f.endswith(".lean"))
readme = f"""# SingularityLab SG-05 第一轮交付小包

- 打包时间：{now.isoformat(timespec='seconds')}（实际日期 {now.date().isoformat()}）。
- 来源：本地 Git 仓库 `/home/disk/lean-work/Prove2Me-SingularityLab`，分支 `singularity-lab`（无 remote；未 push、未上传、未建 Proposal、未 Submit/Confirm）。
- 起点：SG-04 验证源码 `17f58c22cc4f0e02c9a018f6a0c700a25eaf7404`、SG-04 交付 head `c1ce26be5330336061481450f081e63f790c9109`（未回退）。
- **验证源码点**：`{V}`（最终验证运行 `logs/{TAG}/`，`RUN_INFO.txt` 记 `git_head={run_head}`，结论 `{verdict}`）。
- **交付 head**：`{D}`（ZIP 注释亦为此 hash）。验证源码点之后到交付 head 只增加日志、类型附录、审阅/身份/diff 记录与文档，未改任何 `.lean`、验证脚本或配置
  （`review/SG05_DIFF_STAT.txt` 末段列出两者之间的文件）。
- 本 README 与 `SHA256SUMS` 为打包时生成，**不在仓库提交中**；包内其余 {len(files)} 个文件逐字取自交付 head 的 Git blob（`scripts/sg05_package.py`）。
- **唯一有效清单**：包根 `SHA256SUMS`，恰好列出包内除它自身以外的全部文件（在包根执行 `sha256sum -c SHA256SUMS`）。`history/manifests/` 下为历史清单，不在包根执行。
- 审阅状态：提交方自审；**待外部复核**。

## 一句话状态

`LorentzSpacetime.hawking_penrose_average`：chronology + 点态 NCC（仅未来非零类光向量）+ 类时平台加权平均条件 `TimelikePlateauAverage`（全线未来类时仿射测地线上
`∀t₀ ∀ε>0 ∃R₀≥1 ∀R≥R₀, ∫ plateau((t−t₀)/R)² Ric(G',G') ≥ −ε`，不除以 R）+ 原 `CausalGeneric` + 同一 `HPTrappingCondition` ⟹ `¬ IsCausallyComplete`；
有限仿射端点见证 `hawking_penrose_average_witness`；三分支、时间对偶分支均有独立定理。新根的依赖闭包不含 `RicciConvergence`/`TimelikeRicciConvergence`（审计 `SG-DEP PASS`）。
`RicciConvergence ⟹ NCC ∧ TimelikePlateauAverage` 已证（`RicciConvergence.null_and_average`），SG-04 定理由新定理重新导出（`hawking_penrose_classical_via_average`）。
**严格性**：只证到标量/矩阵层（`MatrixODE.scalar_strictness`、`matrix_strictness`）；完整时空曲率前提包与完整奇异性前提包的严格性**未证**。
公理闭包 ⊆ {{propext, Classical.choice, Quot.sound}}，无 sorry/admit/新 axiom。**未闭**：完整时空层严格性见证；C²；Einstein/物质桥；光锥文字与显式 Jacobi 重汇聚谓词的完整等价；与 Tipler 1978 / Chicone–Ehrlich 1980 条件的数学桥。

## 建议阅读顺序

1. `notes/SG_05_REVIEW_PACKET.md`：完成范围、合同逐项映射、严格性三层、文献对照（逐篇读取范围）、未闭项、验证说明。
2. 源码：新增 `SingularityLab/MatrixODE/{{PlateauAverage,AverageControls}}.lean`、`SingularityLab/Geometry/{{AverageConvergence,AverageHP,AverageHPControls}}.lean`；
   SG-04 模块改动 `MatrixODE/TidalVanish`（主定理移出）、`Geometry/{{ClassicalFocusing,ReconvergingCone,TrappedSurface}}`（平均/NCC 版本，旧定理原类型改为推论）、
   `Geometry/{{ClassicalHP,ClassicalHPControls}}`（仅注释）；根 `SingularityLab.lean`；包内共 {n_lean} 个库 `.lean` 文件（导入闭包全部随包）。
3. `notes/SG_05_TYPES.md`：SG-05 新增/改动模块全部公开声明的类型、公理、`⋯` 分类；依赖检查；定义与根的 `pp.all` 展开。
4. `logs/{TAG}/`：原始最终日志与退出码（`EXIT_CODES.txt`、`VERDICT.txt`、`RUN_INFO.txt`、源码 pre/post 哈希、`SOURCE_IDENTITY.txt`、`versions.txt`、
   `package_revs.txt`、`closure.txt`、逐模块 elaboration、`audit.log`、`audit_sg04_regression.log`、`chain_noConfusion.log`、负对照、SG-04 预期失败回归、禁项扫描、`oleans.sha256`）。
5. `review/SG05_SOURCE_DIFF.patch`：相对 SG-04 交付 head `c1ce26be…` 到验证源码点的代码/脚本/配置/指令文件 diff（可重放，见 `review/SG05_DIFF_REPLAY_CHECK.txt`）；
   `review/SG05_DOCS_DIFF.patch`：同基点到交付 head 的 `notes/` diff；`review/SG05_DIFF_STAT.txt`、`review/SG05_GIT_LOG.txt`、`review/SG05_IDENTITY_CHECKS.txt`。
6. `notes/SG_HANDOFF.md`、`notes/SG_PROGRESS.md`、`notes/SOURCE_MAP.md`、`notes/CROSS_PROJECT_LOG.md`：最新状态置顶；`CLAUDE.md`：项目指令（自动 HANDOFF 规则与执行约束）。
7. `notes/SG_04_REVIEW_PACKET.md`：SG-04 审阅包，含本轮文字勘误（标注“2026-10-30 勘误”）。

## 复现

在锁定工具链（`lean-toolchain`）与 `lake-manifest.json` 所锁 Mathlib 的已构建缓存下，于仓库根执行 `scripts/sg05_verify.sh <新 run 标签>`
（增量构建，不清缓存；不是隔离重建）；`python3 -I scripts/gen_types_appendix_sg05.py logs/<标签>/audit.log` 重新生成类型附录；
`python3 -I scripts/sg05_identity.py logs/sg04_run3/audit.log logs/<标签>/audit.log <验证源码点>` 重做身份检查（需仓库中的 SG-04 运行日志）。

## 文档提及但未随包的文件

- `logs/sg05_dev/`（开发日志）、`logs/sg04_run3/audit.log`（身份检查的 SG-04 基线输入）与更早的运行日志：在仓库交付 head 中，不入本包。
- 任务包 `/home/disk/lean-work/SingularityLab-SG04-Review-and-SG05-20261030/`（合同、复核报告、`AUTO_HANDOFF.md`、`CHECKS.json`）：用户侧文件，不入本包。
- 文献 PDF/HTML（FG2011、FK2020）只在本机临时目录读取，未入仓库或本包；其 SHA256 与读取范围记在审阅包 §6 与 `notes/SOURCE_MAP.md`。
- `.lake/`（构建缓存、Mathlib）、`scratch/`、`release/`：不入本包。故本包**不能**脱离 Mathlib 缓存独立构建。
能**脱离 Mathlib 缓存独立构建。
"""
out = {f"{ROOT}/{f}": b for f, b in blobs.items()}
out[f"{ROOT}/DELIVERY_README_SG05.md"] = readme.encode()
sums = "".join(f"{hashlib.sha256(b).hexdigest()}  ./{n[len(ROOT) + 1:]}\n" for n, b in sorted(out.items()))
out[f"{ROOT}/SHA256SUMS"] = sums.encode()
with zipfile.ZipFile(ZIP, "x", zipfile.ZIP_DEFLATED) as z:
    for n in sorted(out):
        z.writestr(zipfile.ZipInfo(n, date_time=now.timetuple()[:6]), out[n], compress_type=zipfile.ZIP_DEFLATED)
    z.comment = D.encode()
# re-read and check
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
print(f"members={len(names)} listed={len(listed)} delivery_head={D} verified={V} verdict={verdict}")
print(f"{zsha}  {os.path.basename(ZIP)}")
print("PACKAGE CHECK: " + ("PASS" if ok else "FAIL"))
sys.exit(0 if ok else 1)
