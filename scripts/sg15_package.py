#!/usr/bin/env python3
"""Build the SG-15 sealed core ZIP (source/log/review archive) from the delivery commit.

Usage (repo root, clean worktree, HEAD = delivery commit D):
  python3 -I scripts/sg15_package.py <delivery-commit D> <verified-commit V> <doc-freeze-commit N> <run-tag> <core-zip>

Carry-over fixes from the SG-08R external review (§3), applied here:
  * **every script the run actually calls is shipped** — the required list below is checked
    explicitly and the packager refuses if any is missing (SG-08R omitted scripts/sg08_identity.py);
  * the code/script/config paths of D must be byte-identical to V, so the sealed core's source
    really is the verified source;
  * the ZIP comment is D, the manifest lists every member except itself;
  * the out-of-package receipt and the FINAL_HANDOFF are written by scripts/sg15_outer.py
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


ROOT = "SingularityLab_SG15"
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
    'scripts/sg15_verify.sh', 'scripts/sg08r_harness.sh', 'scripts/sg08r_integrity.py',
    'scripts/sg08r_lock_controls.sh', 'scripts/sg15_identity.py', 'scripts/sg15_review_diffs.sh',
    'scripts/sg15_package.py', 'scripts/sg15_outer.py', 'scripts/gen_types_appendix_sg15.py',
    'scripts/sg15_autosave.py', 'scripts/sg14_autosave.py', 'scripts/sg02_closure.py',
    'scripts/lean_source_scan.py',
    'audit/SG15Audit.lean', 'audit/SG15Expected.lean',
    'audit/SG15ImportControl.lean', 'audit/SG15ImportNegative.lean',
    'audit/SG14Audit.lean', 'audit/SG14Expected.lean',
    'audit/SG14ImportControl.lean', 'audit/SG14ImportNegative.lean',
    'notes/SG_15_TYPES.md', 'notes/SG_15_REVIEW_PACKET.md', 'notes/SG15_DIGEST.md',
    'notes/SG15_CONTRACT_INDEX.md', 'notes/GAP_LEDGER.md', 'notes/CONCEPT_INDEX.csv',
    'logs/sg14_run2/audit.log', 'logs/sg13_run1/audit.log',
]
# full notes/ and history/ trees are shipped (no partial notes coverage)
PATHS = ['lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'SingularityLab.lean', 'SingularityLab',
         'audit', 'scripts', 'CLAUDE.md', 'notes', 'history',
         f'logs/{TAG}', f'logs/{TAG}.integrity.json', 'logs/sg15_dev',
         'logs/sg14_run2', 'logs/sg14_run2.integrity.json',
         'logs/sg13_run1', 'logs/sg13_run1.integrity.json',
         'scratch/sg15_expected_types.lean', 'scratch/sg15/gen',
         'review/SG15_SOURCE_DIFF.patch', 'review/SG15_DOCS_DIFF.patch', 'review/SG15_DIFF_STAT.txt',
         'review/SG15_GIT_LOG.txt', 'review/SG15_DIFF_REPLAY_CHECK.txt', 'review/SG15_DOCS_REPLAY_CHECK.txt',
         'review/SG15_REPLAY_PATHS.txt', 'review/SG15_SOURCE_BASE.tar', 'review/SG15_DOCS_BASE.tar',
         'review/SG15_LOCK_CONTROLS.txt',
         'review/SG15_MATHLIB_DIRTY_READONLY.txt', 'review/SG15_PACKAGER_SELFTEST.txt']
# every SG-15 run directory present at D (superseded/failed runs included) is shipped with its structure report
import re as _re
_logs = git("ls-tree", "--name-only", f"{D}:logs").splitlines()
SG15_RUNS = sorted(n for n in _logs if _re.fullmatch(r'sg15_run\d+', n))
for n in SG15_RUNS:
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
_audit = blobs[f"logs/{TAG}/audit.log"].decode()
_ident = blobs[f"logs/{TAG}/identity.log"].decode()
_integ = json.loads(blobs[f"logs/{TAG}.integrity.json"].decode())
def _line(text, prefix):
    hits = [l.strip() for l in text.splitlines() if l.strip().startswith(prefix)]
    if not hits: sys.exit(f"missing line {prefix!r} in the run logs")
    return hits[-1]
audit_pass = _line(_audit, "SG-AUDIT PASS:").split("; every axiom")[0]
dep_pass_head = _line(_audit, "SG-DEP PASS:").split(";")[0]
id_nonroot = _line(_ident, "## non-root modules byte identical")
id_counts = _line(_ident, "## public constants by module ownership").split(": ", 1)[1]
id_changed = _line(_ident, "## common constants with changed printed type")
id_absent = _line(_ident, "## constants of the sg14 audit absent from the sg15 audit")
id_verdict = _line(_ident, "IDENTITY VERDICT:").split(": ", 1)[1]
n_elab = _integ.get("elaboration_rows"); n_cmd = _integ.get("command_rows"); n_closure = _integ.get("closure_modules")
struct_verdict = _integ.get("verdict")
if id_verdict != "PASS": sys.exit("run identity verdict is not PASS")
now = datetime.datetime.now().astimezone()
tstamp = now.isoformat(timespec='seconds')
ndate = now.date().isoformat()
notes_n = sum(1 for f in files if f.startswith('notes/'))
hist_n = sum(1 for f in files if f.startswith('history/'))
readme = f'''# SingularityLab SG-15 封存 core（HP1970 能量—主压力—Λ 精确一般字典）

- 打包时间：{tstamp}（实际日期 {ndate}）。
- 来源：本地 Git 仓库 `/home/disk/lean-work/Prove2Me-SingularityLab`，分支 `singularity-lab`（无 remote；未 push、未上传、未建 Proposal、未 Submit/Confirm）。
- **验证源码点 V**：`{V}`（有效运行 `logs/{TAG}/`，`RUN_INFO.txt` 记 `git_head={run_head}`；`FINAL_VERDICT.txt` = `{verdict}`）。
- **文档冻结点 N**：`{N}`；**交付 head D**：`{D}`（ZIP 注释亦为此 hash；review-only）。D 与 V 的代码/脚本/配置/审计/CLAUDE 路径逐字相同，D 与 N 的 notes/history 逐字相同（打包器强制检查）。
- 基线：SG-14 交付 D `33ed2679057489385a9b4f1ce67ca90dcccf0cf5`（其 V `6fbb1ca` / 有效 run `sg14_run2` / N `cd1b22c` 不动）；SG-14 post-seal 后继 `33070d3`（history/notes 记录，保留未 reset）。身份比较用 `logs/sg14_run2/audit.log` 与 `logs/sg13_run1/audit.log`，均随包。
- 本 README 与 `SHA256SUMS` 为打包时生成，不在仓库提交中；包内其余 {len(files)} 个文件逐字取自 D 的 Git blob；**notes/ 全部 {notes_n} 个文件与 history/ 全部 {hist_n} 个文件**均随包。
- **唯一有效清单**：包根 `SHA256SUMS`，恰好列出包内除它自身以外的全部文件（在包根执行 `sha256sum -c SHA256SUMS`）。
- 本 README 不复述打包后才产生的哈希：core、外层包、receipt、FINAL_HANDOFF 的 SHA256 与字节数以外层 receipt 与外层 `SHA256SUMS` 为准。
- 审阅状态：提交方自审，待外部复核（未经独立内核复验或隔离重建；增量构建，未清缓存）。

## 运行实测计数（打包器从运行日志读取，不是预设）

- `{audit_pass}`
- `{dep_pass_head}`
- 身份（运行内 `logs/{TAG}/identity.log`）：`{id_nonroot}`；`{id_counts}`；`{id_changed}`；`{id_absent}`；`IDENTITY VERDICT` = `{id_verdict}`。
- 结构检查：{n_elab} 条唯一 elaboration、{n_cmd} 条命令行、{n_closure} 个闭包模块；结构结论 `{struct_verdict}`。

## 本轮（SG-15）唯一科学目标

在任意当前 C∞ 四维实际时空 `S : LorentzSpacetime E X` 与独立 `T : StressTensorField`（从不由 Ricci 定义）上，以完整 Einstein 方程 `Ric − Scal/2·g + Λg = κT`（每个 atlas 图、每点）为前提，完成 HP1970 p539–540 (3.4)–(3.9) 的能量—主压力—Λ 字典并接到一般 `RicciConvergence`（Old）。
旧 138 个非 root 模块逐字冻结（运行内逐 blob），旧 3449 个不同公开名类型/曝光不变，旧 audit/control/scripts、CLAUDE、三锁不变；root 只增加 5 行 import。H/Old/New 定义不变，NV 未加入。

1. `Geometry/EnergyConditions`（只含定义）：type-I 读数 `TypeI.IsFrame G B b ρ p`（Basis(Fin 4)，g00/g0i/gij/T00/T0i/Tij）、`frameVec`、`dCoef`=κ/2(ρ+Σp)−Λ、三种压力判据与锥谓词；`MatterNEC(At)`、`MatterSEC(At)`、`MatterSECUnit(At)`、`LambdaThreshold(At)`、`RicciConvergenceAt`、`NullRicciConvergenceAt`；结构 `TypeIFrame`（逐点 b, ρ, p, 读数, b₀ future）。无 Ricci/EFE/判据/trace 等式字段（审计依赖排除）。
2. `Geometry/PrincipalPressure`：任意 E 上 **实际 metric trace** `tr(G⁻¹∘B) = −ρ+Σp`（`IsFrame.formTrace_eq`：在 b 基下 `LinearMap.trace_eq_matrix_trace`，`G⁻¹(B bₐ)=cₐbₐ` 由真实逆证）；`decomp`、`metric_quad`(−α²+Σβ²)、`stress_quad`(ρα²+Σpβ²)、`sec_quad`、`ricci_quad`（`Q(v)=D(α²−Σβ²)+Σκ(ρ+pᵢ)βᵢ²`）；真实见证 `null_witness`（b₀+bᵢ 非零、null、与 τ 同锥，`cone_same`）与 `boost_witness`（l>1，`l b₀+bᵢ` timelike，`G=1−l²`）；**点态必要充分判据**覆盖全部因果方向：NEC ↔ ∀i ρ+pᵢ≥0；SEC ↔ ρ+Σp≥0 ∧ ∀i ρ+pᵢ≥0（压力符号只用 timelike boost 取得，不假设 null 量词）；κ>0 时因果 Ricci 收敛 ↔ D≥0 ∧ ∀i ρ+pᵢ≥0；null Ricci 收敛 ↔ ∀i ρ+pᵢ≥0（任意 Λ）。在任意 S 的任意 chart 点：`TypeIFrame.traceT_eq`（实际 `traceT`）、`metric_quad`、`stress_quad`、`ricci_quad`（经旧 `ricci_eq_traceReversed`）；在点 x（preferred chart）：`matterNECAt/matterSECAt/ricciConvergenceAt/nullRicciConvergenceAt_iff_typeI`。
3. `Geometry/EnergyDictionary`：**一般 S、任意 T（不输入 type-I）**：单位 SEC ↔ 任意 timelike SEC（`matterSECUnit_iff_matterSEC`）；κ>0：NEC ↔ `NullRicciConvergence`（任意 Λ）；任意 κ、Λ：精确门槛 `Λ ≤ κ(T(u,u)+tr_gT/2)` ↔ Old（`lambdaThreshold_iff_ricciConvergence`，null 方向经旧 `ricciConvergence_iff_timelike`）；Λ=0、κ>0：SEC ↔ Old；κ≥0、Λ≤0：SEC ⇒ Old（仅充分）。逐点 type-I frame（无连续性要求）下：Old ↔ ∀x[D≥0 ∧ ∀i ρ+pᵢ≥0]，NCC ↔ ∀x∀i ρ+pᵢ≥0，NEC/SEC 的全局 iff。HP 约定字典（同一切空间代数，不构造反号 LorentzSpacetime）：`tr_{{−g}}B = −tr_gB`（真实逆 (−G)⁻¹=−G⁻¹）、Scal_HP=Scal、Ein_HP=−Ein、HP 场方程 ↔ 本库场方程（chart 点 `einsteinEquationAt_iff_hp`）、单位/timelike/收敛/(3.6) 符号翻转、有效应力 T−(Λ/κ)g 的单位 SEC ↔ Λ 门槛。Ric_HP=−Ric 是 HP 曲率约定条目，不是由 g↦−g 推出（常数反号不改 LC 联络与混合 Ricci 收缩）。一条闭合应用 `hawking_penrose_matterSEC`：chronology+CausalGeneric+HPTrappingCondition+完整 EFE+κ≥0+Λ≤0+物质 SEC ⇒ 最大仿射域有限未达端点（旧 `hawking_penrose_classical_witness`）。
4. `Geometry/EnergyControlData`/`EnergyControls`：A：旧 Minkowski `minkowskiT=η`、κ=Λ=1、全 EFE；标准基 type-I 读数 ρ=−1、pᵢ=1，实际 trace=4（另与旧独立 `traceT` 交叉），D=0，判据与 Old 成立（经 type-I iff），Λ=1>0 时 SEC 与 Old 同真（Λ≤0 非必要）；B：SG-14 实际 `CosmicFlrw.spacetime exp`、独立零应力、κ=1、Λ=3：实际 Ric=3g（构造 Ricci 公式）、Scal=12（真实 tr_g g=4）、**所有 chart 完整 EFE**、零应力 SEC/NEC 真、实际完整单位 comoving 线 Ric=−3 ⇒ ¬Old、¬门槛，并否定“任意 Λ 下 SEC⇒Old”（不称完整/最大 de Sitter，不称全时空因果完备）；C：η 向量空间上 diag(1,−1,−1,−1)（ρ+pᵢ=0、ρ+Σp=−2、trace −4，b₀ 破 SEC，NEC 成立）与 diag(0,−1,1,1)（ρ+Σp=1、ρ+p₁=−1、trace 1，null b₀+b₁ 破 NEC，unit √2b₀+b₁ 破 SEC），并作为实际 Minkowski 上的常应力场；未称满足 EFE/H；D：旧 κ=0 `negDtT`：全 EFE、NCC 真（Ric=0）、物质 NEC 在实际 null kN 失败。
5. `audit/SG15Expected.lean`（C1 检查点 60 条完整期待类型的机械转换，提交 `0d36317` 早于全部证明）、`audit/SG15Audit.lean`（全库常量/公理/省略；定义与控制数据不达曲率/EFE/收敛/HP/任何 SG-15 定理；一般桥不达 type-I；判据与约定不达 HP；HP 应用不达 type-I 与面积/半线根；exp 直接失败不经一般桥与 type-I iff；正对照）、`audit/SG15ImportControl.lean`/`SG15ImportNegative.lean`、`scripts/sg15_*`、`scripts/gen_types_appendix_sg15.py`。

## 结论口径（如实）

- 这是原文物理能量/压力/Λ 条件到几何 Old 的**等价翻译/适用判别**，在当前 C∞ 四维范畴内闭合；压力表达只对逐点 type-I 本征标架成立（Hawking–Ellis type I 是谱型范围，不声称所有 Lorentz 对称张量可实正交对角化）；一般 SEC/NEC 定理不受 type-I 缩窄。
- 不是条件严格放松，不是新奇异性定理；压力公式与 Λ 符号为已知数学（HP1970 p539–540；Maeda–Martínez arXiv:1810.02487v5 §3.1 Prop.1/3），不称新颖。原文 (3.9) 所称 weak energy condition 按公式即 NCC（κ>0 EFE 下等价物质 NEC），不同于现代 WEC。
- P-07：CLOSED — fixed full-line definitions / VACUOUS_STRICTNESS（不变）。P-07+：**OPEN**。C²、高维/双覆盖、与 Tipler/Fewster 等平均条件的精确包含与新颖性：未闭。

## 建议阅读顺序

1. `notes/SG_15_REVIEW_PACKET.md`（合同逐项映射、依赖分层、证据边界、SG-14 勘误）、`notes/SG15_DIGEST.md`、`notes/SG15_CONTRACT_INDEX.md`。
2. `logs/{TAG}/`（本轮有效运行）与 `logs/{TAG}.integrity.json`；D 中全部 SG-15 运行 {SG15_RUNS}；`logs/sg15_dev/`（开发日志、冒烟、身份预检）。
3. `review/SG15_SOURCE_DIFF.patch`（BASE→V）、`review/SG15_DOCS_DIFF.patch`（BASE→N）、`review/SG15_SOURCE_BASE.tar`/`SG15_DOCS_BASE.tar`（BASE 全部字节，可独立重放）、`review/SG15_DIFF_STAT.txt`、两份重放检查、`review/SG15_LOCK_CONTROLS.txt`、`review/SG15_MATHLIB_DIRTY_READONLY.txt`、`review/SG15_PACKAGER_SELFTEST.txt`、`review/SG15_GIT_LOG.txt`。
4. `notes/SG_15_TYPES.md`、`notes/GAP_LEDGER.md`、`notes/CONCEPT_INDEX.csv`、`notes/SG_HANDOFF.md`、`notes/SG_PROGRESS.md`、`notes/CROSS_PROJECT_LOG.md`；`scratch/sg15_expected_types.lean`（checkpoint 陈述原件）、`scratch/sg15/gen/`（工具生成器）。

## 复现

在锁定工具链与 `lake-manifest.json` 所锁 Mathlib 的已构建缓存下，于仓库根执行 `scripts/sg15_verify.sh <新 run 标签>`（增量构建，不清缓存；项目锁被占则非零退出；运行内含身份检查）；
`python3 -I scripts/gen_types_appendix_sg15.py logs/<新标签>/audit.log > notes/SG_15_TYPES.md`；
`bash scripts/sg15_review_diffs.sh <V> <N> <N>`；`bash scripts/sg08r_lock_controls.sh <输出文件>`；
`python3 -I scripts/sg15_package.py <D> <V> <N> <标签> <core zip>`，随后 `python3 -I scripts/sg15_outer.py <core zip> <V> <N> <D> <标签> <输出目录> <外层 zip>`。

## 随包 / 未随包

- 随包运行：D 中全部 SG-15 运行目录 {SG15_RUNS}（各带结构报告）；运行实际读取的身份基线 `logs/sg14_run2/`、`logs/sg13_run1/`（整目录）。SG-15 运行的 sources 快照只列运行实际读取的两个旧 audit 日志；SG-14 快照所列 `logs/sg11r_run4/audit.log`、`logs/sg11_run6/audit.log` 不再被读取，故不再列入（口径变化在 REVIEW_PACKET 记录）。
- 未随包：更早运行日志（在仓库中）；任务包 `/home/disk/lean-work/SingularityLab-SG14-Review-and-SG15-20261102/`（用户侧文件）；`.lake/`（构建缓存、Mathlib）、`release/`、`scratch/` 中除 `scratch/sg15_expected_types.lean` 与 `scratch/sg15/gen/` 以外部分。
'''
out = {f"{ROOT}/{f}": b for f, b in blobs.items()}
out[f"{ROOT}/DELIVERY_README_SG15.md"] = readme.encode()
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
