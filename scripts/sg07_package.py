#!/usr/bin/env python3
"""Build the SG-07 delivery package from the delivery commit (copied from sg06_package.py;
paths, README and names re-parametrised).

Usage (repo root, clean worktree, HEAD = delivery commit):
  python3 -I scripts/sg07_package.py <delivery-commit> <verified-commit> <run-tag> <zip-path>
Every packaged file except DELIVERY_README_SG07.md and SHA256SUMS is copied byte-for-byte from the
blob of the delivery commit (`git show <commit>:<path>`); the README records the actual date, the
verification source point and the delivery head; SHA256SUMS lists every packaged file except
itself.  The ZIP comment is the delivery commit hash.  The packager refuses to overwrite an
existing ZIP.  After writing, the ZIP is re-read and checked (manifest exact, hashes, blobs).
Exit status 1 on any failure.  (SG-05/SG-06 packagers kept unchanged as history.)
"""
import datetime, hashlib, io, os, subprocess, sys, zipfile

D, V, TAG, ZIP = sys.argv[1:5]
ROOT = "SingularityLab_SG07"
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
         "scripts/sg07_verify.sh", "scripts/sg02_closure.py", "scripts/lean_source_scan.py",
         "scripts/gen_types_appendix_sg07.py", "scripts/sg07_identity.py", "scripts/sg07_package.py",
         "scripts/sg07_review_diffs.sh",
         "notes/SG_07_REVIEW_PACKET.md", "notes/SG_07_TYPES.md", "notes/SG_HANDOFF.md", "notes/SG_PROGRESS.md",
         "notes/SOURCE_MAP.md", "notes/CROSS_PROJECT_LOG.md", "notes/SG_06_REVIEW_PACKET.md",
         f"logs/{TAG}", "logs/sg06_run2/audit.log",
         "review/SG07_SOURCE_DIFF.patch", "review/SG07_DOCS_DIFF.patch", "review/SG07_DIFF_STAT.txt",
         "review/SG07_GIT_LOG.txt", "review/SG07_IDENTITY_CHECKS.txt", "review/SG07_DIFF_REPLAY_CHECK.txt",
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
readme = f"""# SingularityLab SG-07 交付小包（实际平面波上的平均曲率条件严格分离，层 2a）

- 打包时间：{now.isoformat(timespec='seconds')}（实际日期 {now.date().isoformat()}）。
- 来源：本地 Git 仓库 `/home/disk/lean-work/Prove2Me-SingularityLab`，分支 `singularity-lab`（无 remote；未 push、未上传、未建 Proposal、未 Submit/Confirm）。
- 起点：SG-06 验证源码 `219717766f5bdb5227f6c769ba67967ac2f9abac`、SG-06 交付 head `4aa74b1207f0aeda107d299f0fd869b310f654e8`、交接提交 `089e0d0`（未回退）。
- **验证源码点**：`{V}`（最终验证运行 `logs/{TAG}/`，`RUN_INFO.txt` 记 `git_head={run_head}`，结论 `{verdict}`）。
- **交付 head**：`{D}`（ZIP 注释亦为此 hash）。验证源码点之后到交付 head 只增加日志、类型附录、审阅/身份/diff 记录与文档，未改任何 `.lean`、脚本或配置
  （`review/SG07_DIFF_STAT.txt` 末段列出两者之间的文件）。
- 本 README 与 `SHA256SUMS` 为打包时生成，**不在仓库提交中**；包内其余 {len(files)} 个文件逐字取自交付 head 的 Git blob（`scripts/sg07_package.py`）。
- **唯一有效清单**：包根 `SHA256SUMS`，恰好列出包内除它自身以外的全部文件（在包根执行 `sha256sum -c SHA256SUMS`）。`history/manifests/` 下为历史清单（含 SG-06 交付清单），不在包根执行。
- 审阅状态：提交方自审；**待外部复核**（未经外部静态审阅，未经独立内核复验或隔离重建）。

## 一句话状态

实际四维单图时空 `PlaneWave.spacetime controlP contDiff_controlP`（`g = −2du dv − H du² + dx² + dy²`，`H = controlP(u)(x²+y²)/2`，由原 `LorentzMetric`/`LorentzSpacetime`
构造，签名、C∞、τ 实际证明）上，`PlaneWave.planeWave_curvature_pair_strictness` 证明：`TimelikePlateauAverage ∧ NullHalfLinePlateauAverage ∧ ¬NullRicciConvergence ∧
¬TimelikeRicciConvergence ∧ ¬RicciConvergence`，并给全 ℝ 真实最大类时/null 测地线与 `¬CausalGeneric`。Ricci 由构造所得 Γ/riem/ricci 实际计算为 `Ric(V,W)=q(u)VᵘWᵘ`；
所有全线测地线 `u` 仿射由实际 LC 方程推出；平均条件对全部真实全线测地线全称成立（c≠0 用 SG-06 仿射桥，c=0 实际零曲率）。负对照 q≡−1 两个平均条件均失败。
**层级**：只闭“实际纯曲率条件对”层 2a；**含 genericity 的完整曲率包（2b）与完整奇异性前提包（3）严格性未闭**——该例已证明**不** generic，不满足 HP 全部前提，
不称新物理、真空或标准正能量物质解。公理闭包 ⊆ {{propext, Classical.choice, Quot.sound}}，无 sorry/admit/新 axiom。

## 建议阅读顺序

1. `notes/SG_07_REVIEW_PACKET.md`：完成范围、合同逐项映射、首修、严格性层级、文献读取范围与符号对照、未闭项、验证与证据边界。
2. 源码：新增 `SingularityLab/Geometry/{{PlaneWaveMetric,PlaneWaveCurvature,PlaneWaveGeodesic,PlaneWaveAverage,PlaneWaveControls}}.lean`；既有模块只有
   `Geometry/NullHalfAverage.lean` 注释改动（首修）；根 `SingularityLab.lean` 只增 5 行 import；包内共 {n_lean} 个库 `.lean` 文件（导入闭包全部随包）。
3. `notes/SG_07_TYPES.md`：SG-07 新模块全部公开声明的类型、公理、`⋯` 分类；依赖检查；新定义与实例的深层/`pp.all` 展开、headline `pp.all` 类型。
4. `logs/{TAG}/`：原始最终日志与退出码（`EXIT_CODES.txt`、`VERDICT.txt`、`RUN_INFO.txt`、源码 pre/post 哈希、`SOURCE_IDENTITY.txt`、`versions.txt`、`package_revs.txt`、
   `closure.txt`、逐模块 elaboration、`audit.log`、`audit_sg06_regression.log`、SG-06/SG-07 单模块 import 正负对照、`chain_noConfusion.log`、autoImplicit 负对照、
   SG-04 预期失败回归、禁项扫描、`oleans.sha256`）；`logs/sg06_run2/audit.log` 为身份检查基线输入。
5. `review/SG07_SOURCE_DIFF.patch`：相对 SG-06 交付 head `4aa74b1…` 到验证源码点的代码/审计/脚本/配置/指令文件 diff（可重放，见 `review/SG07_DIFF_REPLAY_CHECK.txt`）；
   `review/SG07_DOCS_DIFF.patch`：同基点到交付 head 的 `notes/` 与 `history/` diff；`review/SG07_DIFF_STAT.txt`、`review/SG07_GIT_LOG.txt`、`review/SG07_IDENTITY_CHECKS.txt`。
6. `notes/SG_HANDOFF.md`、`notes/SG_PROGRESS.md`、`notes/SOURCE_MAP.md`、`notes/CROSS_PROJECT_LOG.md`：最新状态置顶；`CLAUDE.md`：项目指令。
7. `notes/SG_06_REVIEW_PACKET.md`：SG-06 审阅包（本轮仅首修文献表一处措辞）。

## 复现

在锁定工具链与 `lake-manifest.json` 所锁 Mathlib 的已构建缓存下，于仓库根执行 `scripts/sg07_verify.sh <新 run 标签>`（增量构建，不清缓存；不是隔离重建）；
`python3 -I scripts/gen_types_appendix_sg07.py logs/<标签>/audit.log > notes/SG_07_TYPES.md`；
`python3 -I scripts/sg07_identity.py logs/sg06_run2/audit.log logs/<标签>/audit.log <验证源码点> logs/sg05_run1/audit.log`（SG-05 基线日志在仓库中，未随包）；
`scripts/sg07_review_diffs.sh <验证源码点>` 重新生成 diff 与重放检查。

## 文档提及但未随包的文件

- `logs/sg07_dev/`（开发日志）、`logs/sg05_run1/audit.log` 及更早运行日志：在仓库交付 head 中，不入本包。
- 任务包 `/home/disk/lean-work/SingularityLab-SG06-Review-and-SG07-20261030/`（合同、复核报告、`AUTO_HANDOFF.md`、`CHECKS.json`、`SOURCE_REVIEW.html`、evidence 含 Python 设计检查）：
  用户侧文件，不入本包；Python 设计检查未运行、未导入，仅作参考。
- 文献 Harte–Drivas arXiv:1202.0540（HTML/PDF）只在本机临时目录读取，未入仓库或本包；SHA256 与读取范围记在审阅包 §6 与 `notes/SOURCE_MAP.md`。
- `.lake/`（构建缓存、Mathlib）、`scratch/`、`release/`：不入本包。故本包**不能**脱离 Mathlib 缓存独立构建。
"""
out = {f"{ROOT}/{f}": b for f, b in blobs.items()}
out[f"{ROOT}/DELIVERY_README_SG07.md"] = readme.encode()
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
