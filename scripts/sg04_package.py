#!/usr/bin/env python3
"""Build the SG-04 delivery package from the delivery commit.

Usage (repo root, clean worktree, HEAD = delivery commit):
  python3 -I scripts/sg04_package.py <delivery-commit> <verified-commit> <run-tag> <zip-path>
Every packaged file except DELIVERY_README_SG04.md and SHA256SUMS is copied byte-for-byte from the
blob of the delivery commit (`git show <commit>:<path>`); the README records the actual date, the
verification source point and the delivery head; SHA256SUMS lists every packaged file except
itself.  The ZIP comment is the delivery commit hash.  After writing, the ZIP is re-read and
checked (manifest exact, hashes, blobs).  Exit status 1 on any failure.
"""
import datetime, hashlib, io, os, subprocess, sys, zipfile

D, V, TAG, ZIP = sys.argv[1:5]
ROOT = "SingularityLab_SG04"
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
         "scripts/sg04_verify.sh", "scripts/sg02_closure.py", "scripts/lean_source_scan.py",
         "scripts/gen_types_appendix_sg04.py", "scripts/sg04_identity.py", "scripts/sg04_package.py",
         "notes/SG_04_REVIEW_PACKET.md", "notes/SG_04_TYPES.md", "notes/SG_HANDOFF.md", "notes/SG_PROGRESS.md",
         "notes/SOURCE_MAP.md", "notes/CROSS_PROJECT_LOG.md", "notes/SG_03_REVIEW_PACKET.md",
         f"logs/{TAG}", "review/SG04_SOURCE_DIFF.patch", "review/SG04_DOCS_DIFF.patch", "review/SG04_DIFF_STAT.txt",
         "review/SG04_GIT_LOG.txt", "review/SG04_IDENTITY_CHECKS.txt", "review/SG04_DIFF_REPLAY_CHECK.txt",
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
readme = f"""# SingularityLab SG-04 交付小包

- 打包时间：{now.isoformat(timespec='seconds')}（实际日期 {now.date().isoformat()}）。
- 来源：本地 Git 仓库 `/home/disk/lean-work/Prove2Me-SingularityLab`，分支 `singularity-lab`（无 remote；未 push、未上传、未建 Proposal、未 Submit/Confirm）。
- **验证源码点**：`{V}`（最终验证运行 `logs/{TAG}/`，`RUN_INFO.txt` 记 `git_head={run_head}`，结论 `{verdict}`）。
- **交付 head**：`{D}`（ZIP 注释亦为此 hash）。验证源码点之后到交付 head 只增加日志、类型附录、审阅/身份/diff 记录与文档，未改任何 `.lean`、脚本或配置
  （`review/SG04_DIFF_STAT.txt` 末段列出两者之间的文件）。
- 本 README 与 `SHA256SUMS` 为打包时生成，**不在仓库提交中**（提交无法记录自身 hash）；包内其余 {len(files)} 个文件逐字取自交付 head 的 Git blob（`scripts/sg04_package.py`）。
- **唯一清单**：包根 `SHA256SUMS`，恰好列出包内除它自身以外的全部文件（在包根执行 `sha256sum -c SHA256SUMS`）。
  SG-03 的旧根清单已移到 `history/manifests/SHA256SUMS_SG03_e91e62b.txt`（历史记录，不在包根执行）。
- 审阅状态：提交方自审；**待外部复核**。

## 一句话状态

光滑几何 Ricci 版经典 Hawking–Penrose 推论已证：`LorentzSpacetime.hawking_penrose_classical`——chronology、Ricci 收敛、HP (3.10) 因果 genericity、
（闭陷获曲面 ∨ 过去光锥重汇聚的点 ∨ 紧 spacelike 超曲面）⟹ `¬ IsCausallyComplete`；`hawking_penrose_classical_witness` 给出最大仿射域有限一侧端点。
各分支、时间对偶分支、类时收敛版另有独立定理。公理闭包 ⊆ {{propext, Classical.choice, Quot.sound}}，无 sorry/admit/新 axiom。
**未闭**：C² 降阶；Einstein/物质能量条件桥；原文 (3.23)(iii) 一般无 edge 紧 achronal 集版本；条件放松/严格性/新颖性（SG05）。

## 建议阅读顺序

1. `notes/SG_04_REVIEW_PACKET.md`：完成范围、约定字典、合同逐项映射、未闭项、验证说明。
2. 源码：SG-04 新增 17 个模块（`SingularityLab/MatrixODE/TidalVanish.lean` 与 `SingularityLab/Geometry/{{Completeness,ClassicalFocusing,TrappedReduce,
   NullGenerator,GeodesicFamilyP,ChartVariation,SurfaceFocal,FocalExit,HorismosCompact,ReconvergingCone,SpacelikePatch,SpacelikeLocal,
   CompactHypersurface,TrappedSurface,ClassicalHP,ClassicalHPControls}}.lean`）；SG-03 的 4 个文件只改注释（见身份检查）；
   根 `SingularityLab.lean`；包内共 {n_lean} 个库 `.lean` 文件（导入闭包全部随包，作为构建依赖）。
3. `notes/SG_04_TYPES.md`：SG-04 模块全部公开声明的类型、公理、`⋯` 分类；全库 `⋯` 分类表；深层完整打印；`pp.all` 根与触发谓词。
4. `logs/{TAG}/`：原始最终日志与退出码（`EXIT_CODES.txt`、`VERDICT.txt`、`RUN_INFO.txt`、`sources_pre.sha256`/`sources_post.sha256`、
   `SOURCE_IDENTITY.txt`、`versions.txt`、`package_revs.txt`、`closure.txt`、模块覆盖、逐模块 elaboration、`audit.log`、`chain_noConfusion.log`、
   负对照、预期失败、禁项扫描、`oleans.sha256`）。
5. `review/SG04_SOURCE_DIFF.patch`：相对 SG-03 交付 head `e91e62ba9f98946a30bc360f5785e1683c825e67` 到验证源码点的代码/脚本/配置 diff
   （`git apply` 于 `e91e62b` 的树可重放，核对见 `review/SG04_DIFF_REPLAY_CHECK.txt`）；`review/SG04_DOCS_DIFF.patch`：同基点到交付 head 的 `notes/` diff；
   `review/SG04_DIFF_STAT.txt`、`review/SG04_GIT_LOG.txt`（checkpoint 列表）、`review/SG04_IDENTITY_CHECKS.txt`（锁文件、旧审计、旧模块只改注释、旧常量类型不变）。
6. `notes/SG_HANDOFF.md`、`notes/SG_PROGRESS.md`、`notes/SOURCE_MAP.md`、`notes/CROSS_PROJECT_LOG.md`：最新状态置顶。

## 复现

在锁定工具链（`lean-toolchain`）与 `lake-manifest.json` 所锁 Mathlib 的已构建缓存下，于仓库根执行 `scripts/sg04_verify.sh <新 run 标签>`
（增量构建，不清缓存；不是隔离重建）；`python3 -I scripts/gen_types_appendix_sg04.py logs/<标签>/audit.log` 重新生成类型附录。

## 文档提及但未随包的文件

- `logs/sg04_run1/`（中途中止的运行，带 `ABORTED.txt`）、`logs/sg04_dev/`（开发日志）、`logs/sg04_chain/`（开发期补印；最终版在 `logs/{TAG}/chain_noConfusion.log`）、
  `logs/sg03_run1/audit.log`（身份检查的 SG-03 基线输入）：在仓库交付 head 中，不入本包。
- 任务包 `/home/disk/lean-work/SingularityLab-SG03-Review-and-SG04-20261029/`（合同、审阅意见、`CHECKS.json`）：用户侧文件，不入本包。
- `.lake/`（构建缓存、Mathlib）、`scratch/`、`release/`：不入本包。故本包**不能**脱离 Mathlib 缓存独立构建。
"""
out = {f"{ROOT}/{f}": b for f, b in blobs.items()}
out[f"{ROOT}/DELIVERY_README_SG04.md"] = readme.encode()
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
