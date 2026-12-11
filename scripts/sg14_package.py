#!/usr/bin/env python3
"""Build the SG-14 sealed core ZIP (source/log/review archive) from the delivery commit.

Usage (repo root, clean worktree, HEAD = delivery commit D):
  python3 -I scripts/sg14_package.py <delivery-commit D> <verified-commit V> <doc-freeze-commit N> <run-tag> <core-zip>

Carry-over fixes from the SG-08R external review (§3), applied here:
  * **every script the run actually calls is shipped** — the required list below is checked
    explicitly and the packager refuses if any is missing (SG-08R omitted scripts/sg08_identity.py);
  * the code/script/config paths of D must be byte-identical to V, so the sealed core's source
    really is the verified source;
  * the ZIP comment is D, the manifest lists every member except itself;
  * the out-of-package receipt and the FINAL_HANDOFF are written by scripts/sg14_outer.py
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


ROOT = "SingularityLab_SG14"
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
    'scripts/sg14_verify.sh', 'scripts/sg08r_harness.sh', 'scripts/sg08r_integrity.py',
    'scripts/sg08r_lock_controls.sh', 'scripts/sg14_identity.py', 'scripts/sg14_review_diffs.sh',
    'scripts/sg14_package.py', 'scripts/sg14_outer.py', 'scripts/gen_types_appendix_sg14.py',
    'scripts/sg14_autosave.py', 'scripts/sg13_autosave.py', 'scripts/sg02_closure.py',
    'scripts/lean_source_scan.py',
    'audit/SG14Audit.lean', 'audit/SG14Expected.lean',
    'audit/SG14ImportControl.lean', 'audit/SG14ImportNegative.lean',
    'audit/SG13Audit.lean', 'audit/SG13Expected.lean',
    'audit/SG13ImportControl.lean', 'audit/SG13ImportNegative.lean',
    'notes/SG_14_TYPES.md', 'notes/SG_14_REVIEW_PACKET.md', 'notes/SG14_DIGEST.md',
    'notes/GAP_LEDGER.md', 'notes/CONCEPT_INDEX.csv',
    'logs/sg13_run1/audit.log', 'logs/sg12_run2/audit.log',
    'history/autosave/20261101_234039/receipt.json', 'history/autosave/20261101_234039/SG_HANDOFF.md',
]
# full notes/ and history/ trees are shipped (no partial notes coverage)
PATHS = ['lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'SingularityLab.lean', 'SingularityLab',
         'audit', 'scripts', 'CLAUDE.md', 'notes', 'history',
         f'logs/{TAG}', f'logs/{TAG}.integrity.json', 'logs/sg14_dev',
         'logs/sg13_run1', 'logs/sg13_run1.integrity.json', 'logs/sg13_dev/autosave_sealed.json',
         'logs/sg12_run2', 'logs/sg12_run2.integrity.json',
         'scratch/sg14_expected_types.lean', 'scratch/sg14/gen',
         'review/SG14_SOURCE_DIFF.patch', 'review/SG14_DOCS_DIFF.patch', 'review/SG14_DIFF_STAT.txt',
         'review/SG14_GIT_LOG.txt', 'review/SG14_DIFF_REPLAY_CHECK.txt', 'review/SG14_DOCS_REPLAY_CHECK.txt',
         'review/SG14_REPLAY_PATHS.txt', 'review/SG14_SOURCE_BASE.tar', 'review/SG14_DOCS_BASE.tar',
         'review/SG14_LOCK_CONTROLS.txt',
         'review/SG14_MATHLIB_DIRTY_READONLY.txt', 'review/SG14_PACKAGER_SELFTEST.txt']
# every SG-14 run directory present at D (superseded/failed runs included) is shipped with its structure report
import re as _re
_logs = git("ls-tree", "--name-only", f"{D}:logs").splitlines()
SG14_RUNS = sorted(n for n in _logs if _re.fullmatch(r'sg14_run\d+', n))
for n in SG14_RUNS:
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
readme = f'''# SingularityLab SG-14 封存 core（全宇宙固有时间平直 FLRW：非空平均刚性与候选类排除）

- 打包时间：{tstamp}（实际日期 {ndate}）。
- 来源：本地 Git 仓库 `/home/disk/lean-work/Prove2Me-SingularityLab`，分支 `singularity-lab`（无 remote；未 push、未上传、未建 Proposal、未 Submit/Confirm）。
- **验证源码点 V**：`{V}`（有效运行 `logs/{TAG}/`，`RUN_INFO.txt` 记 `git_head={run_head}`；`FINAL_VERDICT.txt` = `{verdict}`）。
- **文档冻结点 N**：`{N}`；**交付 head D**：`{D}`（ZIP 注释亦为此 hash；review-only）。D 与 V 的代码/脚本/配置/审计/CLAUDE 路径逐字相同，D 与 N 的 notes/history 逐字相同（打包器强制检查）。
- 基线：SG-13 交付 D `f1b91ecb2ecdf920cfddfe7e44f0f8f46a02274b`（其 V `45489af` / 有效 run `sg13_run1` / N `72981db` 不动；身份比较用 `logs/sg13_run1/audit.log` 与 `logs/sg12_run2/audit.log`，均随包）。
- SG-13 封存后后继 `928ac4f`（保留，未 reset）：`history/autosave/20261101_234039/`（23:40:39 +08:00 四文件快照与其 `receipt.json`；其中 SG_HANDOFF 103627 bytes / `406040bd35e59aecb2466b632dfbf1f03e9d975fc0bd7a123f3898b32d7d2abd`）随本包 history/ 原字节交付，标为**SG-13 后继记录**；它不同于 SG-13 core 内 N 快照的 SG_HANDOFF（101992 bytes / `f480cbdd…252a`），不回填旧 D，也不是旧 core 的一部分。
- 本 README 与 `SHA256SUMS` 为打包时生成，不在仓库提交中；包内其余 {len(files)} 个文件逐字取自 D 的 Git blob；**notes/ 全部 {notes_n} 个文件与 history/ 全部 {hist_n} 个文件**均随包。
- **唯一有效清单**：包根 `SHA256SUMS`，恰好列出包内除它自身以外的全部文件（在包根执行 `sha256sum -c SHA256SUMS`）。
- 本 README 不复述打包后才产生的哈希：core、外层包、receipt、FINAL_HANDOFF 的 SHA256 与字节数以外层 receipt 与外层 `SHA256SUMS` 为准。
- 审阅状态：提交方自审，待外部复核（未经独立内核复验或隔离重建；增量构建，未清缓存）。

## 本轮（SG-14）唯一科学目标

对任意 `a : ℝ → ℝ`、`ha : ContDiff ℝ (⊤ : ℕ∞) a`（C∞）、`hpos : ∀ t, 0 < a t`，在 E4 上实际构造 S_a = `CosmicFlrw.spacetime a ha hpos`：g = −dt² + a(t)²d𝐱²，timeField e₀，t ∈ ℝ 为宇宙固有时间（lapse 1）。
主定理 `CosmicFlrw.timelikePlateauAverage_iff`：**S_a.TimelikePlateauAverage ↔ ∃ c > 0, ∀ t, a t = c**；推论 `not_TPA_and_causalGeneric`：**¬(TimelikePlateauAverage ∧ CausalGeneric)**，故该族无 H∧New∧¬Old 见证（`no_H_new_not_old`）。
输入只有光滑性与全 ℝ 正性；H/Old/New 与一切旧定义不变；NV 未加入 New。旧 134 个非 root 模块逐字冻结（运行内逐 blob），3345 个旧公开名类型/曝光不变，旧 audit/control、CLAUDE、三锁不变；root 只增加 4 行 import。

1. `Geometry/CosmicFlrwMetric`：透明数据（度规、`metric`、timeField、`globalSpacetime` 封装、comoving 线 `line y s = (s, y)`、候选 Γ/DΓ/R、矩阵数据 A=aI₃、P=a′I₃、K=−(a″/a)I₃、屏标架 a⁻¹e_i）；只含结构字段必需证明。
2. `Geometry/CosmicFlrwCurvature`：Koszul 构造的 Γ = Gam（Γ⁰₀₀=0、Γ(e₀,e_j)=(a′/a)e_j、Γ(e_i,e_j)=δ_ij aa′e₀），DΓ、R，**Ric(V,W) = −3(a″/a)V⁰W⁰ + (aa″+2a′²)𝐕·𝐖**（实际 trace）；潮汐型 ρ_{{e₀}}(v,w) = −aa″𝐯·𝐰，正交屏标架读数 = K。
3. `Geometry/CosmicFlrwRigidity`：每条 comoving 线是全 ℝ 实际测地线（最大）、future timelike、g(G′,G′)=−1，实际 **ricA G_y = −3a″/a = tr K**（平均条件在 S_a 上非空真）；路线 A：A′=P、P′=−KA、K 连续对称、PA⁻¹ 对称、det A=a³≠0 ⇒ 旧 `index_nonneg_regular` 给一切有限区间 index ≥ 0 ⇒ 旧 `tidal_eq_zero_of_index_avg` 由 PlateauAverageNonneg(tr K) 得 K≡0 ⇒ a″≡0 ⇒ 全 ℝ 仿射 + 全 ℝ 正性排除非零斜率 ⇒ 正常数；逆向：常 a 时实际 Ricci（与 Riemann）为零 ⇒ 一切全 ℝ future timelike 测地线平均成立；常 a 时 e₀ 方向实际 genTensor 为零 ⇒ 任一 comoving 最大线无 generic 点 ⇒ 原 CausalGeneric 失败。A 仅为正则同质束数据，不是点源 Jacobi tensor，未套 SG-12 点源初值；HP 根未被调用（审计依赖排除）。
4. `Geometry/CosmicFlrwControls`：a≡1：度规逐项读数 = `Minkowski.eta`（由两边显式公式证，非结构 rfl），G₀ 为实际完整单位 future timelike 最大测地线，New 成立，¬CausalGeneric；a=exp：实际 ricA G₀ ≡ −3，**直接加权积分证据 Q_{{−3}}(t₀,R) ≤ −6R**（中心长 2R 上 plateau=1，外侧权非负）⇒ ¬PlateauAverageNonneg ⇒ ¬TimelikePlateauAverage（审计确认此直接证据不经主 iff 与矩阵路线），另经主 iff 同结论；SG-13 范围：其 proper clock 取值恰为 (−∞,0)、无全 ℝ future timelike 测地线，τ 为对数时间（lapse e^τ）不是本轮输入；未声称两模型坐标同构。
5. `audit/SG14Expected.lean`（50 条 checkpoint 完整期待类型机械转换 + 1 条标注追加，生产定理精确匹配）、`audit/SG14Audit.lean`（全库常量/公理/省略分类；模型数据不含曲率对象/包内概念/HP/矩阵层结论；刚性不达 HP/genericity/chronology/trapping/逐点 Ricci 收敛/点源引理；exp 直接证据不达主 iff；正对照）、`audit/SG14ImportControl.lean`/`SG14ImportNegative.lean`、`scripts/sg14_*`。

## 结论口径（如实）

- 只排除“空间平直、全宇宙固有时间 t ∈ ℝ、正 C∞ scale”的 FLRW 候选类：该类中平均条件等价于 a 为正常数，从而与原 CausalGeneric 不相容，不能提供 H∧New 的非空严格见证。
- **不**排除所有 FLRW（空间曲率非零、有限宇宙时间、半线时间模型均不在内），**不**排除一般非齐次时空，**不**声称任意时空 New⇒Old；不是新的奇异性预测，不是原论文 C² 全范围；新颖性未经精确文献比较，不称首次。
- P-07：CLOSED — fixed full-line definitions / VACUOUS_STRICTNESS（SG-13，不变）。P-07+：**OPEN** — nonempty full-line test families / averaged compensation applicability（细分 timelike 族非空、null 族非空、负 Ricci 沿测试曲线确被平均补偿三项，强弱不混称）。本轮是 P-07+ 方向的一个候选类判别，不是非空完整包严格见证。

## 仍未闭

- P-07+（非空测试族严格性与平均补偿适用性）；非齐次/不同几何候选（须分别记录 timelike/null 非空与负 Ricci 实际发生的测试线）；原 C² 版本；一般物理能量/压力/Λ 字典；高维/双覆盖；与 Tipler/Fewster 等平均条件的精确包含关系与新颖性。

## 建议阅读顺序

1. `notes/SG_14_REVIEW_PACKET.md`（合同映射、依赖分层、证据边界、V1/V2 说明）、`notes/SG14_DIGEST.md`。
2. `logs/{TAG}/`（本轮有效运行）与 `logs/{TAG}.integrity.json`；D 中全部 SG-14 运行 {SG14_RUNS}；`logs/sg14_dev/`（开发日志、冒烟、身份预检）。
3. `review/SG14_SOURCE_DIFF.patch`（BASE→V）、`review/SG14_DOCS_DIFF.patch`（BASE→N）、`review/SG14_SOURCE_BASE.tar`/`SG14_DOCS_BASE.tar`（BASE 全部字节，可独立重放）、`review/SG14_DIFF_STAT.txt`、两份重放检查、`review/SG14_LOCK_CONTROLS.txt`、`review/SG14_MATHLIB_DIRTY_READONLY.txt`、`review/SG14_PACKAGER_SELFTEST.txt`。
4. `notes/SG_14_TYPES.md`、`notes/GAP_LEDGER.md`、`notes/CONCEPT_INDEX.csv`、`notes/SG_HANDOFF.md`、`notes/SG_PROGRESS.md`、`notes/CROSS_PROJECT_LOG.md`；`scratch/sg14_expected_types.lean`（checkpoint 陈述原件，提交 `4fa03fe` 早于全部证明）。

## 复现

在锁定工具链与 `lake-manifest.json` 所锁 Mathlib 的已构建缓存下，于仓库根执行 `scripts/sg14_verify.sh <新 run 标签>`（增量构建，不清缓存；项目锁被占则非零退出；运行内含身份检查）；
`python3 -I scripts/gen_types_appendix_sg14.py logs/<新标签>/audit.log > notes/SG_14_TYPES.md`；
`bash scripts/sg14_review_diffs.sh <V> <N> <N>`；`bash scripts/sg08r_lock_controls.sh <输出文件>`；
`python3 -I scripts/sg14_package.py <D> <V> <N> <标签> <core zip>`，随后 `python3 -I scripts/sg14_outer.py <core zip> <V> <N> <D> <标签> <输出目录> <外层 zip>`。

## 随包 / 未随包

- 随包运行：D 中全部 SG-14 运行目录 {SG14_RUNS}（各带结构报告）；身份比较所需 `logs/sg13_run1/`、`logs/sg12_run2/`。
- 未随包：更早运行日志（在仓库中）；任务包 `/home/disk/lean-work/SingularityLab-SG13-Review-and-SG14-20261101/`（用户侧文件）；`.lake/`（构建缓存、Mathlib）、`release/`、`scratch/` 中除 `scratch/sg14_expected_types.lean` 与 `scratch/sg14/gen/` 以外部分。故本包不能脱离 Mathlib 缓存独立构建。
'''
out = {f"{ROOT}/{f}": b for f, b in blobs.items()}
out[f"{ROOT}/DELIVERY_README_SG14.md"] = readme.encode()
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
