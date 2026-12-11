#!/usr/bin/env python3
"""Build the SG-10 sealed core ZIP (source/log/review archive) from the delivery commit.

Usage (repo root, clean worktree, HEAD = delivery commit D):
  python3 -I scripts/sg10_package.py <delivery-commit D> <verified-commit V> <doc-freeze-commit N> <run-tag> <core-zip>

Carry-over fixes from the SG-08R external review (§3), applied here:
  * **every script the run actually calls is shipped** — the required list below is checked
    explicitly and the packager refuses if any is missing (SG-08R omitted scripts/sg08_identity.py);
  * the code/script/config paths of D must be byte-identical to V, so the sealed core's source
    really is the verified source;
  * the ZIP comment is D, the manifest lists every member except itself;
  * the out-of-package receipt and the FINAL_HANDOFF are written by scripts/sg10_outer.py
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


ROOT = "SingularityLab_SG10"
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
    'scripts/sg10_verify.sh', 'scripts/sg08r_harness.sh', 'scripts/sg08r_integrity.py',
    'scripts/sg08r_lock_controls.sh', 'scripts/sg10_identity.py', 'scripts/sg09_identity.py',
    'scripts/sg10_package.py', 'scripts/sg10_outer.py', 'scripts/sg10_review_diffs.sh',
    'scripts/gen_types_appendix_sg10.py', 'scripts/gen_types_appendix_sg09.py',
    'scripts/sg02_closure.py', 'scripts/lean_source_scan.py',
    'audit/SG10Audit.lean', 'audit/SG10ImportControl.lean', 'audit/SG10ImportNegative.lean',
]
PATHS = ['lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'SingularityLab.lean', 'SingularityLab',
         'audit', 'scripts', 'CLAUDE.md',
         'notes/SG_10_REVIEW_PACKET.md', 'notes/SG_10_TYPES.md', 'notes/SG_09_REVIEW_PACKET.md',
         'notes/SG_09_TYPES.md', 'notes/SG_09R_REVIEW.md', 'notes/SG_HANDOFF.md',
         'notes/SG_PROGRESS.md', 'notes/SOURCE_MAP.md', 'notes/CROSS_PROJECT_LOG.md',
         f'logs/{TAG}', f'logs/{TAG}.integrity.json', 'logs/sg09_run3', 'logs/sg09_run3.integrity.json',
         'logs/sg10_dev',
         'review/SG10_SOURCE_DIFF.patch', 'review/SG10_DOCS_DIFF.patch', 'review/SG10_DIFF_STAT.txt',
         'review/SG10_GIT_LOG.txt', 'review/SG10_IDENTITY_CHECKS.txt',
         'review/SG10_DIFF_REPLAY_CHECK.txt', 'review/SG10_DOCS_REPLAY_CHECK.txt',
         'review/SG10_REPLAY_PATHS.txt', 'review/SG10_LOCK_CONTROLS.txt',
         'review/SG10_MATHLIB_DIRTY_READONLY.txt', 'history/manifests']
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
readme = f'''# SingularityLab SG-10 封存 core（实际 Einstein—物质条件—有限预算 HP 桥）

- 打包时间：{tstamp}（实际日期 {ndate}）。
- 来源：本地 Git 仓库 `/home/disk/lean-work/Prove2Me-SingularityLab`，分支 `singularity-lab`（无 remote；未 push、未上传、未建 Proposal、未 Submit/Confirm）。
- **验证源码点 V**：`{V}`（运行 `logs/{TAG}/`，`RUN_INFO.txt` 记 `git_head={run_head}`；`FINAL_VERDICT.txt` = `{verdict}`）。
- **文档冻结点 N**：`{N}`（notes/history 的最终文档，含类型附录与回读记录；其后不再改动 notes）。
- **交付 head D**：`{D}`（ZIP 注释亦为此 hash；review-only）。D 与 V 的代码/脚本/配置/审计/指令路径逐字相同，D 与 N 的 notes/history 逐字相同，二者由打包器强制检查。
- 基线：SG-09R 交付 `d86ad95d079c03a33d5fceac8b27f3d3966c0bfc`（有效 V `72076f33…`，run `sg09_run3` 原样保留、不重跑）。
- 本 README 与 `SHA256SUMS` 为打包时生成，不在仓库提交中；包内其余 {len(files)} 个文件逐字取自 D 的 Git blob。
- **唯一有效清单**：包根 `SHA256SUMS`，恰好列出包内除它自身以外的全部文件（在包根执行 `sha256sum -c SHA256SUMS`）。
- 本 README 不复述任何打包后才产生的哈希：core、外层包、receipt、FINAL_HANDOFF 的 SHA256 与字节数以外层 receipt 与外层 `SHA256SUMS` 为准。
- 审阅状态：提交方自审，待外部复核（未经独立内核复验或隔离重建；增量构建，未清缓存）。

## 本轮（SG-10）实际新增模块（旧 110 个数学模块冻结，root 仅增加 imports；身份检查见 `review/SG10_IDENTITY_CHECKS.txt`）

1. `Geometry/EinsteinTrace`：真实度规迹 `traceG = tr(g⁻¹∘B)`（用实际 `g.inverse`，不是坐标对角和）及其对一般可逆 L 的同时 pullback 不变性；`ricciForm`（逐槽等于既有 `M.ricci`）、`scalarCurvature`、`einsteinForm`。
2. `Geometry/StressTensor`：独立的对称应力张量场 `StressTensorField`（每图双线性形式与真实 overlap pullback 兼容，结构中不含 Ricci）；`traceT`、标量曲率与 Einstein 形式的图变换律；完整 Einstein 方程谓词 `EinsteinEquation`（显式假设，非公理）；取度规迹得 `Scal = 4Λ − κ trT`，以及 trace reversal 与其反向。
3. `Geometry/MatterConvergence`：沿实际曲线的物质收缩 `fluxT`、`traceTA`，独立定义的 `TimelikeMatterPlateauAverage`、`NullMatterPlateauAverage`；在完整方程下与 `TimelikePlateauAverage`（经 `timelikePlateauAverage_iff_unit`）和 `NullPlateauAverage`（需 κ>0）等价。
4. `Geometry/MatterBudgetHP`：`matterIndexCost` 与物质有限预算谓词；只用窗口内方程与类光性的桥、物质点源引理（调用 SG-09 A）；曲面与点源预算与原预算的 iff；三分支 `HPMatterBudgetTrappingCondition` 及对偶；主根与对偶根及有限最大仿射端点见证（均调用 SG-09 根，不重证不完备）。
5. `Geometry/MatterControls`：独立 T 的四项控制（Minkowski κ=Λ=1、T=g；q=2 平面波 κ=2、Λ=0、T=du⊗du，经物质点源引理得真实共轭；度规迹符号与可逆非正交剪切；κ=Λ=0、T=−dt⊗dt 的 κ>0 范围控制）与 kinetic one-form 代数桥。
6. `Geometry/MatterKinetic`：图兼容协变向量场与 Λ=0 的 kinetic 完整方程；对所有实际向量 `Ric(v,v) = κ(ωv)²`，κ≥0 时得原 `RicciConvergence` 及其比较推论。
7. 审计 `audit/SG10Audit.lean`、导入正负控制 `audit/SG10ImportControl.lean` / `audit/SG10ImportNegative.lean`，验证与封存工具 `scripts/sg10_*`。

## 未闭 / 边界（如实登记）

- 层 2b、完整前提包层 3、C² 光滑性、GG/Atlas 到本库的全局度规与解的桥：仍开放，本轮未尝试，亦不声称新解或完整严格性。
- 完整 Einstein 方程与物质平均/预算是额外显式假设，不是 Lean axiom；全 ℝ 前件使这些物质平均在没有完整测地线的时空上可能空泛，本轮不构造全局严格例。
- 物质触发与 SG-09 触发在完整方程与 κ>0 下对应，但不声称放松 genericity，也不声称其合取更弱。
- kinetic one-form 只是代数桥：ω=dφ 与 Klein-Gordon 方程未实现，不是完整 Einstein-scalar 理论；T=g 与 κ=0 控制只是代数控制，不主张物质条件或现实物理实现。
- 审计与类型附录只从结构检查通过的运行日志生成。

## 建议阅读顺序

1. `notes/SG_10_REVIEW_PACKET.md`：合同映射、证明链、严格性与证据边界。
2. `logs/{TAG}/`（本轮干净运行）与 `logs/{TAG}.integrity.json`；`logs/sg09_run3/` 为 SG-09 的有效验证（保留）；`logs/sg10_dev/` 为开发期日志与自动保存回读记录（含全部失败与中间记录，原样保留）。
3. `review/SG10_SOURCE_DIFF.patch`（BASE→V）、`review/SG10_DOCS_DIFF.patch`（BASE→N）、`review/SG10_DIFF_STAT.txt`、`review/SG10_DIFF_REPLAY_CHECK.txt`、`review/SG10_DOCS_REPLAY_CHECK.txt`、`review/SG10_IDENTITY_CHECKS.txt`、`review/SG10_LOCK_CONTROLS.txt`、`review/SG10_MATHLIB_DIRTY_READONLY.txt`。
4. `notes/SG_10_TYPES.md`、`notes/SG_HANDOFF.md`、`notes/SG_PROGRESS.md`。

## 复现

在锁定工具链与 `lake-manifest.json` 所锁 Mathlib 的已构建缓存下，于仓库根执行 `scripts/sg10_verify.sh <新 run 标签>`（增量构建，不清缓存；项目锁被占则非零退出）；
`python3 -I scripts/gen_types_appendix_sg10.py logs/<新标签>/audit.log > notes/SG_10_TYPES.md`；
`python3 -I scripts/sg10_identity.py logs/sg09_run3/audit.log logs/<新标签>/audit.log <V> logs/sg08r_run2/audit.log`；
`scripts/sg10_review_diffs.sh <V> <N> <D>`；`scripts/sg08r_lock_controls.sh <输出文件>`；
`python3 -I scripts/sg10_package.py <D> <V> <N> <标签> <core zip>`，随后 `python3 -I scripts/sg10_outer.py ...`。

## 文档提及但未随包的文件

- 更早运行日志：在仓库中，不入本包。
- 任务包 `/home/disk/lean-work/SingularityLab-SG09R-Review-and-SG10-20261031/`：用户侧文件，不入本包。
- `.lake/`（构建缓存、Mathlib）、`scratch/`、`release/`：不入本包，故本包不能脱离 Mathlib 缓存独立构建。
'''
out = {f"{ROOT}/{f}": b for f, b in blobs.items()}
out[f"{ROOT}/DELIVERY_README_SG10.md"] = readme.encode()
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
