#!/usr/bin/env python3
"""Build the SG-13 sealed core ZIP (source/log/review archive) from the delivery commit.

Usage (repo root, clean worktree, HEAD = delivery commit D):
  python3 -I scripts/sg13_package.py <delivery-commit D> <verified-commit V> <doc-freeze-commit N> <run-tag> <core-zip>

Carry-over fixes from the SG-08R external review (§3), applied here:
  * **every script the run actually calls is shipped** — the required list below is checked
    explicitly and the packager refuses if any is missing (SG-08R omitted scripts/sg08_identity.py);
  * the code/script/config paths of D must be byte-identical to V, so the sealed core's source
    really is the verified source;
  * the ZIP comment is D, the manifest lists every member except itself;
  * the out-of-package receipt and the FINAL_HANDOFF are written by scripts/sg13_outer.py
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


ROOT = "SingularityLab_SG13"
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
    'scripts/sg13_verify.sh', 'scripts/sg08r_harness.sh', 'scripts/sg08r_integrity.py',
    'scripts/sg08r_lock_controls.sh', 'scripts/sg13_identity.py', 'scripts/sg13_review_diffs.sh',
    'scripts/sg13_package.py', 'scripts/sg13_outer.py', 'scripts/gen_types_appendix_sg13.py',
    'scripts/sg13_autosave.py', 'scripts/sg12_autosave.py', 'scripts/sg02_closure.py',
    'scripts/lean_source_scan.py',
    'audit/SG13Audit.lean', 'audit/SG13Expected.lean',
    'audit/SG13ImportControl.lean', 'audit/SG13ImportNegative.lean',
    'audit/SG12Audit.lean', 'audit/SG12Expected.lean',
    'audit/SG12ImportControl.lean', 'audit/SG12ImportNegative.lean',
    'notes/SG_13_TYPES.md', 'notes/SG_13_REVIEW_PACKET.md', 'notes/SG13_DIGEST.md',
    'notes/GAP_LEDGER.md', 'notes/CONCEPT_INDEX.csv',
    'logs/sg12_run2/audit.log', 'logs/sg11r_run4/audit.log', 'logs/sg11_run6/audit.log',
]
# full notes/ and history/ trees are shipped (no partial notes coverage)
PATHS = ['lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'SingularityLab.lean', 'SingularityLab',
         'audit', 'scripts', 'CLAUDE.md', 'notes', 'history',
         f'logs/{TAG}', f'logs/{TAG}.integrity.json', 'logs/sg13_dev',
         'logs/sg12_run1', 'logs/sg12_run1.integrity.json',
         'logs/sg12_run2', 'logs/sg12_run2.integrity.json',
         'logs/sg11r_run4', 'logs/sg11r_run4.integrity.json',
         'logs/sg11_run6', 'logs/sg11_run6.integrity.json',
         'scratch/sg13_expected_types.lean', 'scratch/sg13/gen',
         'review/SG13_SOURCE_DIFF.patch', 'review/SG13_DOCS_DIFF.patch', 'review/SG13_DIFF_STAT.txt',
         'review/SG13_GIT_LOG.txt', 'review/SG13_DIFF_REPLAY_CHECK.txt', 'review/SG13_DOCS_REPLAY_CHECK.txt',
         'review/SG13_REPLAY_PATHS.txt', 'review/SG13_SOURCE_BASE.tar', 'review/SG13_DOCS_BASE.tar',
         'review/SG13_LOCK_CONTROLS.txt',
         'review/SG13_MATHLIB_DIRTY_READONLY.txt', 'review/SG13_PACKAGER_SELFTEST.txt']
# every SG-13 run directory present at D (failed runs included) is shipped with its structure report
import re as _re
_logs = git("ls-tree", "--name-only", f"{D}:logs").splitlines()
SG13_RUNS = sorted(n for n in _logs if _re.fullmatch(r'sg13_run\d+', n))
for n in SG13_RUNS:
    PATHS.append(f'logs/{n}')
    if f'{n}.integrity.json' in _logs: PATHS.append(f'logs/{n}.integrity.json')
PATHS = list(dict.fromkeys(PATHS))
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
readme = f'''# SingularityLab SG-13 封存 core（固定 H/Old/New 的同一实际时空联合严格见证，含空真机制）

- 打包时间：{tstamp}（实际日期 {ndate}）。
- 来源：本地 Git 仓库 `/home/disk/lean-work/Prove2Me-SingularityLab`，分支 `singularity-lab`（无 remote；未 push、未上传、未建 Proposal、未 Submit/Confirm）。
- **验证源码点 V**：`{V}`（运行 `logs/{TAG}/`，`RUN_INFO.txt` 记 `git_head={run_head}`；`FINAL_VERDICT.txt` = `{verdict}`）。
- **文档冻结点 N**：`{N}`；**交付 head D**：`{D}`（ZIP 注释亦为此 hash；review-only）。D 与 V 的代码/脚本/配置/审计/CLAUDE 路径逐字相同，D 与 N 的 notes/history 逐字相同（打包器强制检查）。
- 基线：SG-12 交付 D `32f5395830fbf37a570d91d44edcdc960464c9fd`（其 V `abccc37` / 有效 run `sg12_run2` 与 N `249a20b` 不动；身份比较用其 `logs/sg12_run2/audit.log`，随包）。
- 本 README 与 `SHA256SUMS` 为打包时生成，不在仓库提交中；包内其余 {len(files)} 个文件逐字取自 D 的 Git blob；**notes/ 全部 {notes_n} 个文件与 history/ 全部 {hist_n} 个文件**均随包。
- **唯一有效清单**：包根 `SHA256SUMS`，恰好列出包内除它自身以外的全部文件（在包根执行 `sha256sum -c SHA256SUMS`）。
- 本 README 不复述打包后才产生的哈希：core、外层包、receipt、FINAL_HANDOFF 的 SHA256 与字节数以外层 receipt 与外层 `SHA256SUMS` 为准。
- 审阅状态：提交方自审，待外部复核（未经独立内核复验或隔离重建；增量构建，未清缓存）。

## 本轮（SG-13）唯一科学目标

固定原定义：H = `IsChronological ∧ CausalGeneric ∧ HPTrappingCondition`，Old = `RicciConvergence`，New = `TimelikePlateauAverage ∧ NullHalfLinePlateauAverage`。
在**同一**实际时空 S₂ = `Flrw.spacetime`（全 E4，g = −e^{{2τ}}dτ² + e^{{4τ}}d𝐱²，timeField −∂_τ，T = −e^τ，g = −dT² + T⁴d𝐱²，a(T)=T²）上证明 H ∧ New ∧ ¬Old，并实际调用 SG-06 一般根与最大仿射域见证。
旧 129 个非 root 数学模块逐字冻结（运行内身份检查逐 blob 比较）、3164 个旧公开名的类型与单模块曝光不变、旧 audit/control、CLAUDE 与三锁不变；root 只增加 5 行 import。

1. `Geometry/FlrwMetric`：透明模型数据（度规、timeField、`globalSpacetime` 封装、时钟、球面、立体投影、null 法向场、显式候选 Γ/DΓ/R、坐标矩阵、局部控制曲线）；只含结构字段必需的证明（Lorentz 号差、光滑、timeField 类时）。
2. `Geometry/FlrwCurvature`：由 Koszul 构造的 Γ = Gam（Γ⁰₀₀=1、Γ⁰ᵢᵢ=2e^{{2τ}}、Γⁱ₀ᵢ=2，其余 0），DΓ、R、**Ric(V,W) = −6V⁰W⁰ + 10e^{{2τ}}𝐕·𝐖**（实际 trace），gᵃᵇR_ab = 36e^{{−2τ}}（逆矩阵已证）；future ⇔ V⁰<0；p=0（T=−1）、v=−∂_τ 为 future timelike 且 Ric(v,v) = −6 ⇒ **¬RicciConvergence（同一 S₂）**；future null 上 Ric = 4(v⁰)² > 0 ⇒ NCC。
3. `Geometry/FlrwCausal`：时钟沿**任意**分段 C¹ future causal 曲线严格增 ⇒ chronology；实际潮汐型公式与两类横向见证 ⇒ 每个 v⁰≠0 的向量 generic ⇒ 原量词 `CausalGeneric`；守恒量 Pᵢ = e^{{4τ}}xᵢ′、ε = e^{{2τ}}τ′² − e^{{4τ}}|𝐱′|² 与 T′² = ε + |P|²/T⁴；**不存在定义在全 ℝ 上的 future 因果（类时或零）仿射测地线**（ε>0：T′≥√ε；ε=0：|P|>0、(T³)′=3|P|；不使用任何 HP 定理，审计依赖排除）；TimelikePlateauAverage（空真）与 NullHalfLinePlateauAverage（经 NCC；其量词亦为空）；G(s)=(log(−s),0,0,0) 在 s<0 上为实际单位 future timelike 仿射测地线（局部测地线非空）。
4. `Geometry/FlrwTrapped`：球面非空紧；两个立体投影 patch（显式导数、类空、像恒等式、连续逆）⇒ 无边嵌入类空 2-面；对**任意** patch 的任意 null 法向与任意诱导正交基，由参数化与实际 Γ 得第二基本形式迹 −4k⁰ − 2(𝐤·𝐱)/r²（法向两分支经库 `null_normal_dichotomy`），future null 法向 λ=−k⁰>0 时膨胀 λ(−4 ± 2/r)；r=1 时 −2λ、−6λ ⇒ 单位球每个 patch 陷获、`IsClosedTrappedSurface`、原 `HPTrappingCondition` 第一支。**数学负控**：同 S₂、同 T=−1、r=1/4：任意 patch 任意点有实际 future null 外法向与实际正交基使迹 = −4（外向膨胀 +4）⇒ 不是 closed trapped surface（Lean 定理，不是编译失败）。
5. `Geometry/FlrwPackage`：`flrw_H_new_not_old`；`flrw_sg06_root`（实际调用 `hawking_penrose_halfline` 与 `_witness`：¬IsCausallyComplete 与实际最大 future causal 测地线，其最大仿射域有有限不达到的 LUB/GLB）；`package_strict`（Old⇒New 对一切 S 成立 + 本见证 ⇒ {{H∧Old}} ⊊ {{H∧New}}）；`vacuous_strictness`；`quarter_control`；`controlP_scope`（复用 controlP：New ∧ ¬Old 但 ¬CausalGeneric，不能进入固定 H）；`sg13_package`（同 S₂ 汇总）。
6. `audit/SG13Expected.lean`（59 条完整期待类型，由 checkpoint 陈述机械转换，生产定理精确匹配）、`audit/SG13Audit.lean`（全库常量/公理/省略分类；模型数据不含曲率对象与包内概念；空真诊断不依赖任何 HP 定理或包内概念；57 条正对照）、`audit/SG13ImportControl.lean`/`SG13ImportNegative.lean`（编译负控，与数学负控分列）、`scripts/sg13_*`。

## 结论口径（如实）

- 本轮在**固定全 ℝ 平均定义**下给出含**空真机制**（VACUOUS_STRICTNESS）的完整包严格见证：S₂ 上全 ℝ future timelike 与 null 仿射测地线族均为空，New 的两项量词为空。
- 它认证的是当前精确定义下的集合严格包含；**不是**非空测试族上的负曲率平均补偿，**不是**新的奇异性预测（空真本身先由独立测地线分析得出），**不是**原论文 C² 全范围；符号核算（任务包 `tools/model_calculation.py`）不是 Lean 证明，本包所有结论以 Lean 定理为准。

## 仍未闭

- 非空全 ℝ 测试族上的严格性（层 3 的更强版本）；负曲率获平均补偿的适用性；C² 版本；一般物理能量/压力/Λ 符号字典；高维/双覆盖；与 Tipler/Fewster 等平均条件的精确包含关系与新颖性。
- 一般 HP 定理保持任意 S；一个 FLRW 见证不替代一般定理，也不宣布原范围全覆盖。

## 建议阅读顺序

1. `notes/SG_13_REVIEW_PACKET.md`（合同映射、依赖分层、证据边界）、`notes/SG13_DIGEST.md`。
2. `logs/{TAG}/`（本轮有效运行）与 `logs/{TAG}.integrity.json`；`logs/sg13_dev/`（开发期日志、冒烟、自动保存回读）。
3. `review/SG13_SOURCE_DIFF.patch`（BASE→V）、`review/SG13_DOCS_DIFF.patch`（BASE→N）、`review/SG13_SOURCE_BASE.tar`/`SG13_DOCS_BASE.tar`（BASE 全部字节，可独立重放）、`review/SG13_DIFF_STAT.txt`、两份重放检查、`review/SG13_LOCK_CONTROLS.txt`、`review/SG13_MATHLIB_DIRTY_READONLY.txt`、`review/SG13_PACKAGER_SELFTEST.txt`。
4. `notes/SG_13_TYPES.md`、`notes/GAP_LEDGER.md`、`notes/CONCEPT_INDEX.csv`、`notes/SG_HANDOFF.md`、`notes/SG_PROGRESS.md`、`notes/CROSS_PROJECT_LOG.md`；`scratch/sg13_expected_types.lean`（checkpoint 陈述原件）。

## 复现

在锁定工具链与 `lake-manifest.json` 所锁 Mathlib 的已构建缓存下，于仓库根执行 `scripts/sg13_verify.sh <新 run 标签>`（增量构建，不清缓存；项目锁被占则非零退出；运行内含身份检查）；
`python3 -I scripts/gen_types_appendix_sg13.py logs/<新标签>/audit.log > notes/SG_13_TYPES.md`；
`bash scripts/sg13_review_diffs.sh <V> <N> <N>`；`bash scripts/sg08r_lock_controls.sh <输出文件>`；
`python3 -I scripts/sg13_package.py <D> <V> <N> <标签> <core zip>`，随后 `python3 -I scripts/sg13_outer.py <core zip> <V> <N> <D> <标签> <输出目录> <外层 zip>`。

## 随包 / 未随包

- 随包运行：本轮有效运行 `logs/{TAG}/`；D 中全部 SG-13 运行目录 {SG13_RUNS}（含失败运行，各带结构报告）；SG-12 的失败运行 `logs/sg12_run1/` 与有效运行 `logs/sg12_run2/`、身份比较所需 `logs/sg11r_run4/`、`logs/sg11_run6/`。
- 未随包：更早运行日志（SG-11R run1–3、SG-11 run1–5、SG-10 及以前；在仓库中）；任务包 `/home/disk/lean-work/SingularityLab-SG12-Review-and-SG13-20261101/`（用户侧文件）；`.lake/`（构建缓存、Mathlib）、`release/`、`scratch/` 中除 `scratch/sg13_expected_types.lean` 与 `scratch/sg13/gen/`（期待类型/工具生成器）以外部分（含 `sorry` 的开发原型 `scratch/sg13/t*.lean` 未提交、不随包）。故本包不能脱离 Mathlib 缓存独立构建。
'''
out = {f"{ROOT}/{f}": b for f, b in blobs.items()}
out[f"{ROOT}/DELIVERY_README_SG13.md"] = readme.encode()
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
