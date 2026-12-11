#!/usr/bin/env python3
"""Build the SG-08 delivery package from the delivery commit (copied from sg07_package.py;
paths, README and names re-parametrised; the packager now also writes the out-of-package receipt
`/home/disk/lean-work/SingularityLab_SG08_receipt.json`).

Usage (repo root, clean worktree, HEAD = delivery commit):
  python3 -I scripts/sg08_package.py <delivery-commit> <verified-commit> <run-tag> <zip-path>
Every packaged file except DELIVERY_README_SG08.md and SHA256SUMS is copied byte-for-byte from the
blob of the delivery commit (`git show <commit>:<path>`); the README records the actual date, the
verification source point and the delivery head; SHA256SUMS lists every packaged file except
itself.  The ZIP comment is the delivery commit hash.  The packager refuses to overwrite an
existing ZIP.  After writing, the ZIP is re-read and checked (manifest exact, hashes, blobs).
Exit status 1 on any failure.  After the ZIP check the packager writes the out-of-package receipt
(path, SHA256, bytes, members, verification source point, delivery head, run tag and verdict, the
sha256 of the packaged handoff and the local save time); the ZIP itself is never rewritten, so the
receipt does not have to be inside the package.  (SG-05 … SG-07 packagers kept unchanged as history.)
"""
import datetime, hashlib, io, os, subprocess, sys, zipfile

D, V, TAG, ZIP = sys.argv[1:5]
ROOT = "SingularityLab_SG08"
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
         "scripts/sg08_verify.sh", "scripts/sg02_closure.py", "scripts/lean_source_scan.py",
         "scripts/gen_types_appendix_sg08.py", "scripts/sg08_identity.py", "scripts/sg08_package.py",
         "scripts/sg08_review_diffs.sh",
         "notes/SG_08_REVIEW_PACKET.md", "notes/SG_08_TYPES.md", "notes/SG_HANDOFF.md", "notes/SG_PROGRESS.md",
         "notes/SOURCE_MAP.md", "notes/CROSS_PROJECT_LOG.md", "notes/SG_07_REVIEW_PACKET.md",
         f"logs/{TAG}", "logs/sg07_run1/audit.log",
         "review/SG08_SOURCE_DIFF.patch", "review/SG08_DOCS_DIFF.patch", "review/SG08_DIFF_STAT.txt",
         "review/SG08_GIT_LOG.txt", "review/SG08_IDENTITY_CHECKS.txt", "review/SG08_DIFF_REPLAY_CHECK.txt",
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
readme = f"""# SingularityLab SG-08 交付小包（有限窗口指标预算与陷获曲面 HP 分支）

- 打包时间：{now.isoformat(timespec='seconds')}（实际日期 {now.date().isoformat()}）。
- 来源：本地 Git 仓库 `/home/disk/lean-work/Prove2Me-SingularityLab`，分支 `singularity-lab`（无 remote；未 push、未上传、未建 Proposal、未 Submit/Confirm）。
- 起点：SG-07 验证源码 `b33b3445db8951cced36c1c6315ab86c84b1d478`、SG-07 交付 head `956955478ff6c3e0f3923b139eeb98eea2e9c095`、交接提交 `81144b8`（未回退、未 reset）。
- **验证源码点**：`{V}`（最终验证运行 `logs/{TAG}/`，`RUN_INFO.txt` 记 `git_head={run_head}`，结论 `{verdict}`）。
- **交付 head**：`{D}`（ZIP 注释亦为此 hash）。验证源码点之后到交付 head 只增加日志、类型附录、审阅/身份/diff 记录与文档，未改任何 `.lean`、脚本或配置
  （`review/SG08_DIFF_STAT.txt` 末段列出两者之间的文件）。
- 本 README 与 `SHA256SUMS` 为打包时生成，**不在仓库提交中**；包内其余 {len(files)} 个文件逐字取自交付 head 的 Git blob（`scripts/sg08_package.py`）。
- **唯一有效清单**：包根 `SHA256SUMS`，恰好列出包内除它自身以外的全部文件（在包根执行 `sha256sum -c SHA256SUMS`）。`history/manifests/` 下为历史清单（SG-07 及更早交付清单），不在包根执行。
- 包外 receipt：`/home/disk/lean-work/SingularityLab_SG08_receipt.json`（ZIP 路径/hash/字节数/成员数、验证源码点、交付 head、日志标签与结论、包内 HANDOFF 的 SHA256、本地保存时间）。ZIP 封存后不再重写。
- 审阅状态：提交方自审；**待外部复核**（未经外部静态审阅，未经独立内核复验或隔离重建）。

## 一句话状态

在冻结的 C∞ 四维时间定向 Lorentz 时空框架上，SG-08 把“陷获曲面退出”从“所有大半线平台 Ricci 积分最终 ≥ −ε”放松为**一个有限窗口的指标预算**：

`PlateauFocusingBudget d r a θ := ∃ R > 0, d·E(a,R) − Q⁺_r(a,R) < −θ`，其中 `E(a,R) = ∫_a^{{a+2R}} plateau'²` 是固定光滑平台函数的真实能量（`E(a,R) = E(0,1)/R`），`Q⁺` 为 SG-06 的平台加权积分。

- **08A**：`sum_indexForm_half_eq_indexCost`（精确 trace 恒等式，非不等式）、`exists_det_zero_of_indexCost`：`S` 开连通、`[a,a+2R] ⊆ S`、`A'=P`、`P'=−KA`、`K` 对称且在该闭段连续、`det A(a)≠0`、Wronskian 为零、`J_d(tr K,a,R) < −θ(a)` ⟹ `∃ b, a<b ∧ b ≤ a+2R ∧ det A(b)=0`。**不假设 θ 的符号、不假设任何半线条件**；反设段内可逆后由 `index_eq_picone` 保留 a 端边界项直接得 `−θ(a) ≤ J_d`。另有半线⇒预算比较与正仿射协变（`c>0`，宽度 `R ↔ cR`）。
- **08B**：接实际 null screen（`tidalA`，经 `tidalA_trace_null` 与 `indexCost_congr`）；曲面版由 `SurfaceJacobiData.matA_zero`（`A(0)=I`、`P(0)=−II`）给 `0<b≤2R`。法向预算谓词 `SpacelikePatch.HasNullFiniteBudget` 对每个 y、每个与实际 `timeField` 配对的 chart null 法向、每个诱导度规正交归一 u，**若**实际法向测地线 `geodAt x v` 是全 ℝ 测地线，则存在 R>0 使 `2E(0,R) − Q⁺_{{Ric}}(0,R) < Σ_i II_k(u_i,u_i)`；只含实际曲率积分与实际第二基本形式，不含 det=0/焦点/共轭/退出/不完备字段。`exit_of_trapped_normal_budget` 以 `b+1` 的 `exit_of_screen_degenerate` 得实际 `I⁺(Sg)` 退出，**R 可随方向变化**。
- **08C**：`isCompact_EFut_trapped_budget`（复用 `isCompact_EFut_trapped_of_exit`）、未来/过去 trapped set、`NullPlateauAverage.rev`、`CausalGeneric.rev`；主根 `hawking_penrose_surfaceBudget`：
  `IsChronological + TimelikePlateauAverage + NullPlateauAverage + CausalGeneric + IsClosedTrappedSurface Sg + TrappedSurfaceFiniteBudget Sg ⟹ ¬IsCausallyComplete`，
  及其过去版 `hawking_penrose_surfaceBudget_past`（用 `S.rev.TrappedSurfaceFiniteBudget`）与两个 `exists_incomplete_end` 有限最大仿射端点见证。主根只含**全线** null 平均（经 `allCausalGeodesicsConjugate_of_fullavg`），不假设强因果、共轭、焦点、退出或 hcomp。
- **08D**：真实 ODE 严格性控制。`K ≡ −I₂`、`λ = E(0,1)+3`、`A = (cosh t − λ sinh t)I₂`、`P = (sinh t − λ cosh t)I₂`，实际 `A'=P`、`P'=−KA`、`A(0)=1`、`P(0)=−λ·1`、Wronskian=0、`θ₀=−2λ<0`，`J₂ ≤ 2E(0,1)+4 < 2λ` 使 `0<b≤2` 内 `det A(b)=0`；同一条 trace `−2` **不满足** `ForwardHalfPlateauAverage`（`Q⁺ ≤ −2R`）因而也不满足双向版——真实矩阵层上预算严格更弱。负控制 `A₋ = exp(−t)·I₂`（`det = exp(−2t) > 0` 处处、`θ₀=−2<0`）**不满足**任何预算，由有限准则反证。
**层级**：严格性只在标量/矩阵 ODE 层。**含 genericity 的实际时空曲率包（层 2b）与完整奇异性前提包（层 3）仍开放**，本包不以 SG-07 的平面波或本 ODE 控制冒称这些层级的严格性；不称物质模型、Einstein 桥、文献定理等价或最优阈值。
公理闭包 ⊆ {{propext, Classical.choice, Quot.sound}}，无 sorry/admit/新 axiom。

## 建议阅读顺序

1. `notes/SG_08_REVIEW_PACKET.md`：完成范围、合同逐项映射、冻结与依赖分层、严格性层级、文献读取范围与符号对照、未闭项、验证与证据边界。
2. 源码：新增 `SingularityLab/MatrixODE/{{PlateauBudget,PlateauBudgetControls}}.lean`、`SingularityLab/Geometry/{{NullPlateauBudget,SurfaceBudgetHP}}.lean`；原 101 个库模块数学定义与证明未改，
   根 `SingularityLab.lean` 只增 4 行 import；包内共 {n_lean} 个库 `.lean` 文件（导入闭包全部随包）。
3. `notes/SG_08_TYPES.md`：SG-08 新模块全部公开声明的类型、公理、`⋯` 分类；依赖检查；预算谓词与曲面法向预算的完整 `#print`；主根/退出/矩阵层主引理的 `pp.all` 类型。
4. `logs/{TAG}/`：原始最终日志与退出码（`EXIT_CODES.txt`、`VERDICT.txt`、`RUN_INFO.txt`、源码 pre/post 哈希、`SOURCE_IDENTITY.txt`、`versions.txt`、`package_revs.txt`、
   `closure.txt`、逐模块 elaboration、`audit.log`、`audit_sg07_regression.log`、`audit_sg06_regression.log`、SG-06/SG-07/SG-08 单模块 import 正负对照、
   `identity_git_negative_control.log`、`chain_noConfusion.log`、autoImplicit 负对照、SG-04 预期失败回归、禁项扫描、`oleans.sha256`）；`logs/sg07_run1/audit.log` 为身份检查基线输入。
5. `review/SG08_SOURCE_DIFF.patch`：相对 SG-07 交付 head `9569554…` 到验证源码点的代码/审计/脚本/配置/指令文件 diff（可重放，见 `review/SG08_DIFF_REPLAY_CHECK.txt`）；
   `review/SG08_DOCS_DIFF.patch`：同基点到交付 head 的 `notes/` 与 `history/` diff；`review/SG08_DIFF_STAT.txt`、`review/SG08_GIT_LOG.txt`、`review/SG08_IDENTITY_CHECKS.txt`。
6. `notes/SG_HANDOFF.md`、`notes/SG_PROGRESS.md`、`notes/SOURCE_MAP.md`、`notes/CROSS_PROJECT_LOG.md`：最新状态置顶；`CLAUDE.md`：项目指令。
7. `notes/SG_07_REVIEW_PACKET.md`：SG-07 审阅包（本轮未改）。

## 复现

在锁定工具链与 `lake-manifest.json` 所锁 Mathlib 的已构建缓存下，于仓库根执行 `scripts/sg08_verify.sh <新 run 标签>`（增量构建，不清缓存；不是隔离重建）；
`python3 -I scripts/gen_types_appendix_sg08.py logs/<标签>/audit.log > notes/SG_08_TYPES.md`；
`python3 -I scripts/sg08_identity.py logs/sg07_run1/audit.log logs/<标签>/audit.log <验证源码点> logs/sg06_run2/audit.log`（SG-06 基线日志在仓库中，未随包）；
`scripts/sg08_review_diffs.sh <验证源码点>` 重新生成 diff 与重放检查；
`python3 -I scripts/sg08_package.py <交付 head> <验证源码点> <标签> <zip 路径>` 重新打包（会拒绝覆盖已存在的 ZIP，并在包外写 receipt）。

## 文档提及但未随包的文件

- `logs/sg08_dev/`（开发日志）、`logs/sg06_run2/audit.log` 及更早运行日志：在仓库交付 head 中，不入本包。
- 任务包 `/home/disk/lean-work/SingularityLab-SG07-Review-and-SG08-20261030/`（合同、复核报告、`AUTO_HANDOFF.md`、`CHECKS.json`、`SOURCE_REVIEW.html`、evidence）：
  用户侧文件，不入本包。
- 文献（Fewster–Kontou arXiv:1907.13604v1 §2.2、Fewster–Galloway arXiv:1012.6038v3 Thm 5.2）只读参照，未入仓库或本包；读取范围记在审阅包 §6 与 `notes/SOURCE_MAP.md`。
- `.lake/`（构建缓存、Mathlib）、`scratch/`、`release/`：不入本包。故本包**不能**脱离 Mathlib 缓存独立构建。
"""
out = {f"{ROOT}/{f}": b for f, b in blobs.items()}
out[f"{ROOT}/DELIVERY_README_SG08.md"] = readme.encode()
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
zbytes = os.path.getsize(ZIP)
print(f"members={len(names)} listed={len(listed)} delivery_head={D} verified={V} verdict={verdict}")
print(f"{zsha}  {os.path.basename(ZIP)}")
print("PACKAGE CHECK: " + ("PASS" if ok else "FAIL"))
# out-of-package receipt (the sealed ZIP is never rewritten, so it cannot contain its own hash)
if ok:
    import json
    handoff = blobs["notes/SG_HANDOFF.md"]
    receipt = {
        "project": "SingularityLab",
        "stage": "SG-08",
        "zip_path": os.path.abspath(ZIP),
        "zip_sha256": zsha,
        "zip_bytes": zbytes,
        "zip_members": len(names),
        "zip_comment_delivery_head": D,
        "delivery_head": D,
        "verified_source_point": V,
        "verify_run_tag": TAG,
        "verify_verdict": verdict,
        "verify_logs": f"logs/{TAG}/",
        "handoff_path_in_package": f"{ROOT}/notes/SG_HANDOFF.md",
        "handoff_sha256": hashlib.sha256(handoff).hexdigest(),
        "handoff_bytes": len(handoff),
        "manifest_in_package": f"{ROOT}/SHA256SUMS",
        "manifest_sha256": hashlib.sha256(sums.encode()).hexdigest(),
        "packaged_files_excluding_manifest_and_readme": len(files),
        "local_save_time": now.isoformat(timespec="seconds"),
        "receipt_written_at": datetime.datetime.now().astimezone().isoformat(timespec="seconds"),
        "environment": "Lean v4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 (locks unchanged)",
        "external_actions": "no push, no upload, no Proposal/Submit/Confirm, no other-project writes",
    }
    rp = os.path.join(os.path.dirname(os.path.abspath(ZIP)), "SingularityLab_SG08_receipt.json")
    with open(rp, "w", encoding="utf-8") as fh:
        json.dump(receipt, fh, ensure_ascii=False, indent=2)
        fh.write("\n")
    print(f"receipt={rp}")
    print(f"receipt_sha256={hashlib.sha256(open(rp, 'rb').read()).hexdigest()}")
print(f"zip_sha256={zsha} zip_bytes={zbytes}")
sys.exit(0 if ok else 1)
