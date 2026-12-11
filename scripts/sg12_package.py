#!/usr/bin/env python3
"""Build the SG-12 sealed core ZIP (source/log/review archive) from the delivery commit.

Usage (repo root, clean worktree, HEAD = delivery commit D):
  python3 -I scripts/sg12_package.py <delivery-commit D> <verified-commit V> <doc-freeze-commit N> <run-tag> <core-zip>

Carry-over fixes from the SG-08R external review (§3), applied here:
  * **every script the run actually calls is shipped** — the required list below is checked
    explicitly and the packager refuses if any is missing (SG-08R omitted scripts/sg08_identity.py);
  * the code/script/config paths of D must be byte-identical to V, so the sealed core's source
    really is the verified source;
  * the ZIP comment is D, the manifest lists every member except itself;
  * the out-of-package receipt and the FINAL_HANDOFF are written by scripts/sg12_outer.py
    afterwards — the core is never rewritten, and the FINAL_HANDOFF never embeds its own hash.
Exit status 1 on any failure.
"""
import datetime, hashlib, os, subprocess, sys, zipfile, json

def final_verdict(text):
    """The LAST line of FINAL_VERDICT.txt that starts with `FINAL VERDICT:`, stripped; else None."""
    hits = [l.strip() for l in text.splitlines() if l.strip().startswith("FINAL VERDICT:")]
    return hits[-1] if hits else None

SELFTEST = "--selftest" in sys.argv
D = V = N = TAG = ZIP = None
if not SELFTEST:
    D, V, N, TAG, ZIP = sys.argv[1:6]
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


ROOT = "SingularityLab_SG12"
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
N = git('rev-parse', N).strip()
for a_, b_, why_ in ((V, N, 'V is not an ancestor of N'), (N, D, 'N is not an ancestor of D')):
    if subprocess.run(['git', 'merge-base', '--is-ancestor', a_, b_]).returncode != 0:
        sys.exit(why_)
vn_ = git('diff', '--name-only', V, N, '--', *CODE).strip()
if vn_: sys.exit('code/script/config paths differ between V and N: ' + vn_)
nd_ = git('diff', '--name-only', N, D, '--', 'notes', 'history').strip()
if nd_: sys.exit('notes/history differ between N and D (D must be review-only): ' + nd_)
diff = git("diff", "--name-only", V, D, "--", *CODE).strip()
if diff: sys.exit("code/script/config paths differ between V and D:\n" + diff)

# every script that the verification run actually invokes must be shipped (SG-08R carry-over #4)
REQUIRED = [
    'scripts/sg12_verify.sh', 'scripts/sg08r_harness.sh', 'scripts/sg08r_integrity.py',
    'scripts/sg08r_lock_controls.sh', 'scripts/sg12_identity.py', 'scripts/sg12_review_diffs.sh',
    'scripts/sg12_package.py', 'scripts/sg12_outer.py', 'scripts/gen_types_appendix_sg12.py',
    'scripts/sg12_autosave.py', 'scripts/sg02_closure.py', 'scripts/lean_source_scan.py',
    'audit/SG12Audit.lean', 'audit/SG12Expected.lean',
    'audit/SG12ImportControl.lean', 'audit/SG12ImportNegative.lean',
    'audit/SG11RAudit.lean', 'audit/SG11RExpected.lean',
    'audit/SG11RImportControl.lean', 'audit/SG11RImportNegative.lean',
    'notes/SG_12_TYPES.md', 'notes/SG_12_REVIEW_PACKET.md', 'notes/SG12_DIGEST.md',
    'notes/GAP_LEDGER.md', 'notes/CONCEPT_INDEX.csv',
    'logs/sg11r_run4/audit.log', 'logs/sg11_run6/audit.log',
]
# full notes/ and history/ trees are shipped (no partial notes coverage)
PATHS = ['lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'SingularityLab.lean', 'SingularityLab',
         'audit', 'scripts', 'CLAUDE.md', 'notes', 'history',
         f'logs/{TAG}', f'logs/{TAG}.integrity.json', 'logs/sg12_dev',
         'logs/sg11r_run4', 'logs/sg11r_run4.integrity.json',
         'logs/sg11_run6', 'logs/sg11_run6.integrity.json',
         'review/SG12_SOURCE_DIFF.patch', 'review/SG12_DOCS_DIFF.patch', 'review/SG12_DIFF_STAT.txt',
         'review/SG12_GIT_LOG.txt', 'review/SG12_DIFF_REPLAY_CHECK.txt', 'review/SG12_DOCS_REPLAY_CHECK.txt',
         'review/SG12_REPLAY_PATHS.txt', 'review/SG12_LOCK_CONTROLS.txt',
         'review/SG12_MATHLIB_DIRTY_READONLY.txt', 'review/SG12_PACKAGER_SELFTEST.txt']
files = [f for f in git("ls-tree", "-r", "--name-only", D, "--", *PATHS).splitlines() if f]
for p in PATHS + REQUIRED:
    if not any(f == p or f.startswith(p + "/") for f in files): sys.exit(f"missing in {D}: {p}")
blobs = {f: git("show", f"{D}:{f}", binary=True) for f in files}
info = blobs[f"logs/{TAG}/RUN_INFO.txt"].decode()
run_head = next(l.split("=", 1)[1] for l in info.splitlines() if l.startswith("git_head="))
if run_head != V: sys.exit(f"run head {run_head} is not the verified commit {V}")
now = datetime.datetime.now().astimezone()
tstamp = now.isoformat(timespec='seconds')
ndate = now.date().isoformat()
notes_n = sum(1 for f in files if f.startswith('notes/'))
hist_n = sum(1 for f in files if f.startswith('history/'))
readme = f'''# SingularityLab SG-12 封存 core（一般点源光锥的实几何等价桥）

- 打包时间：{tstamp}（实际日期 {ndate}）。
- 来源：本地 Git 仓库 `/home/disk/lean-work/Prove2Me-SingularityLab`，分支 `singularity-lab`（无 remote；未 push、未上传、未建 Proposal、未 Submit/Confirm）。
- **验证源码点 V**：`{V}`（运行 `logs/{TAG}/`，`RUN_INFO.txt` 记 `git_head={run_head}`；`FINAL_VERDICT.txt` = `{verdict}`）。
- **文档冻结点 N**：`{N}`；**交付 head D**：`{D}`（ZIP 注释亦为此 hash；review-only）。D 与 V 的代码/脚本/配置/审计/CLAUDE 路径逐字相同，D 与 N 的 notes/history 逐字相同（打包器强制检查）。
- 基线：SG-11R 交付 D `d2ad301718b048194024f60a94a5856e4390abfb`（其 V `c4517c4` / run `sg11r_run4` 与 N `bb335cf` 不动；身份比较用其 `logs/sg11r_run4/audit.log`，随包）。
- 本 README 与 `SHA256SUMS` 为打包时生成，不在仓库提交中；包内其余 {len(files)} 个文件逐字取自 D 的 Git blob；**notes/ 全部 {notes_n} 个文件与 history/ 全部 {hist_n} 个文件**均随包（不是部分覆盖）。
- **唯一有效清单**：包根 `SHA256SUMS`，恰好列出包内除它自身以外的全部文件（在包根执行 `sha256sum -c SHA256SUMS`）。
- 本 README 不复述打包后才产生的哈希：core、外层包、receipt、FINAL_HANDOFF 的 SHA256 与字节数以外层 receipt 与外层 `SHA256SUMS` 为准。
- 审阅状态：提交方自审，待外部复核（未经独立内核复验或隔离重建；增量构建，未清缓存）。

## 本轮（SG-12）唯一主要科学目标与新增模块

旧 126 个数学模块、3018 个旧公开名的类型与单模块曝光、旧 audit/control、CLAUDE 与三锁冻结；root 只增加 4 行 import（`review/SG12_DIFF_STAT.txt`，运行内身份检查 `logs/{TAG}/identity.log`）。

1. `Geometry/PointConeVariation`：透明定义——合法初始 null frame `IsConeFrame`、方向 `k_F(w)=k+Σw_j f₀_j+(Σw_j²/2)l₀`、实际族 `Ψ_F(w,t)=geodAt p (k_F w) t`、实际角向导数 `coneJ`（`varField`）、Gram `coneGram`（`gA`）、面积 `coneArea=√det`、膨胀 `coneTheta=(log a)'`、`AreaReconvergingWith/Dir`（首焦散前从发散变会聚）、future/past cone 谓词；frame 存在、null 恒等式、w=0 附近 future、最大域上 good point、角向导数是 Jacobi 场且 J(0)=0、D_tJ(0)=f₀（来自 `geodFamily_jacobi`）、坐标相容与初值图无关。
2. `Geometry/PointConeArea`：J⊥G′、纵向分解、B=AᵀA、a=|det A|、正则点 `log a` 的真 `HasDerivAt`、Θ=a′/a=θ(A,P)、顶点 A/t→I、a/t²→1、tΘ→2 与初始发散；null partner / O(2) / 加 k 屏变换 / 图无关；正仿射缩放 a_{{ck}}(t)=c⁻²a_k(ct)、Θ_{{ck}}(t)=cΘ_k(ct)。
3. `Geometry/PointConeTrigger`：任意 b>0∈D，det A(b)=0 ⇔ a(b)=0 ⇔ 与顶点共轭（反向为真实证明）；首焦散论证；**`areaReconvergingDir_iff`：`AreaReconvergingDir S p k ↔ S.IsReconvergingDir p k`**（含旧共轭分支与较早焦散后的负 θ 点）；future/past cone iff；`HPTrappingConditionArea(Dual)`（(i)(iii) 字面不变）↔ 旧 trigger；经典 HP 根与最大仿射域有限端点见证。核心桥不输入 Ricci/NCC、EFE/KG、chronology、genericity、budget、complete。
4. `Geometry/ConeAreaControls`：q=2 平面波**单方向**正控（实际角向导数=sin t·e_j，a=sin²t，Θ=2cos/sin，π/4 正、3π/4 负、π 为焦散/共轭，经一般桥得旧触发；γN 全 ℝ 最大、¬CausalGeneric）；Minkowski 负控（a=t²，Θ=2/t，任意合法 frame 下 Area 为假，经一般桥旧触发为假；顶点面积 0 但无 b>0 共轭）；c=2 缩放与屏反射实例。
5. `audit/SG12Expected.lean`（完整期待类型，生产定理直接匹配）、`audit/SG12Audit.lean`（目标模块非空、全库常量/公理/省略分类、核心定义与桥的依赖排除与 50 条正对照）、`audit/SG12ImportControl.lean`/`SG12ImportNegative.lean`（编译负控，与数学负控分列）、`scripts/sg12_*`。

## 仍未闭（如实）

- C² 版本、一般物理能量/符号字典、高维/双覆盖推广；完整前提包严格见证 H∧New∧¬Old（层 2b/3）；文献新颖性。q2 控制 ¬generic，不是完整前提包严格例。
- 立体角/观测物理释义与本轮面积释义分开记账，未形式化。

## 建议阅读顺序

1. `notes/SG_12_REVIEW_PACKET.md`（合同映射、依赖分层、证据边界）、`notes/SG12_DIGEST.md`（义务→锚点）。
2. `logs/{TAG}/`（本轮唯一有效运行）与 `logs/{TAG}.integrity.json`；`logs/sg12_dev/`（开发期日志、工具冒烟、自动保存回读）。
3. `review/SG12_SOURCE_DIFF.patch`（BASE→V）、`review/SG12_DOCS_DIFF.patch`（BASE→N）、`review/SG12_DIFF_STAT.txt`、`review/SG12_DIFF_REPLAY_CHECK.txt`、`review/SG12_DOCS_REPLAY_CHECK.txt`、`review/SG12_LOCK_CONTROLS.txt`、`review/SG12_MATHLIB_DIRTY_READONLY.txt`、`review/SG12_PACKAGER_SELFTEST.txt`。
4. `notes/SG_12_TYPES.md`、`notes/GAP_LEDGER.md`、`notes/CONCEPT_INDEX.csv`、`notes/SG_HANDOFF.md`、`notes/SG_PROGRESS.md`、`notes/CROSS_PROJECT_LOG.md`。

## 复现

在锁定工具链与 `lake-manifest.json` 所锁 Mathlib 的已构建缓存下，于仓库根执行 `scripts/sg12_verify.sh <新 run 标签>`（增量构建，不清缓存；项目锁被占则非零退出；运行内含身份检查）；
`python3 -I scripts/gen_types_appendix_sg12.py logs/<新标签>/audit.log > notes/SG_12_TYPES.md`；
`bash scripts/sg12_review_diffs.sh <V> <N> <N>`；`bash scripts/sg08r_lock_controls.sh <输出文件>`；
`python3 -I scripts/sg12_package.py <D> <V> <N> <标签> <core zip>`，随后 `python3 -I scripts/sg12_outer.py <core zip> <V> <N> <D> <标签> <输出目录> <外层 zip>`。

## 未随包

- 更早运行日志（SG-11R run1–3、SG-11 run1–5、SG-10 及以前）：在仓库中，不入本包；仅随包身份比较所需的 `logs/sg11r_run4/`、`logs/sg11_run6/`。
- 任务包 `/home/disk/lean-work/SingularityLab-SG11R-Review-and-SG12-20261101/`：用户侧文件，不入本包。
- `.lake/`（构建缓存、Mathlib）、`scratch/`、`release/`：不入本包，故本包不能脱离 Mathlib 缓存独立构建。
'''
out = {f"{ROOT}/{f}": b for f, b in blobs.items()}
out[f"{ROOT}/DELIVERY_README_SG12.md"] = readme.encode()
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
print(f"members={len(names)} listed={len(listed)} delivery={D} docfreeze={N} verified={V} verdict={verdict}")
print(f"core_zip={os.path.abspath(ZIP)}")
print(f"core_sha256={zsha} core_bytes={os.path.getsize(ZIP)}")
print("CORE PACKAGE CHECK: " + ("PASS" if ok else "FAIL"))
sys.exit(0 if ok else 1)
