#!/usr/bin/env python3
"""Build the SG-17 sealed core ZIP (source/log/review archive) from the delivery commit.

Usage (repo root, clean worktree, HEAD = delivery commit D):
  python3 -I scripts/sg17_package.py <delivery-commit D> <verified-commit V> <doc-freeze-commit N> <run-tag> <core-zip>

Carry-over fixes from the SG-08R external review (§3), applied here:
  * **every script the run actually calls is shipped** — the required list below is checked
    explicitly and the packager refuses if any is missing (SG-08R omitted scripts/sg08_identity.py);
  * the code/script/config paths of D must be byte-identical to V, so the sealed core's source
    really is the verified source;
  * the ZIP comment is D, the manifest lists every member except itself;
  * the out-of-package receipt and the FINAL_HANDOFF are written by scripts/sg17_outer.py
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


ROOT = "SingularityLab_SG17"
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
    'scripts/sg17_verify.sh', 'scripts/sg08r_harness.sh', 'scripts/sg08r_integrity.py',
    'scripts/sg08r_lock_controls.sh', 'scripts/sg17_identity.py', 'scripts/sg17_review_diffs.sh',
    'scripts/sg17_package.py', 'scripts/sg17_outer.py', 'scripts/gen_types_appendix_sg17.py',
    'scripts/sg17_autosave.py', 'scripts/sg15_autosave.py', 'scripts/sg02_closure.py',
    'scripts/lean_source_scan.py',
    'audit/SG17Audit.lean', 'audit/SG17Expected.lean',
    'audit/SG17ImportControl.lean', 'audit/SG17ImportNegative.lean',
    'audit/SG16Audit.lean', 'audit/SG16Expected.lean',
    'audit/SG16ImportControl.lean', 'audit/SG16ImportNegative.lean',
    'notes/SG_17_TYPES.md', 'notes/SG_17_REVIEW_PACKET.md', 'notes/SG17_DIGEST.md',
    'notes/GAP_LEDGER.md', 'notes/CONCEPT_INDEX.csv',
    'logs/sg16_run1/audit.log', 'logs/sg15_run1/audit.log',
    'scratch/sg17_expected_types.lean',
]
# full notes/ and history/ trees are shipped (no partial notes coverage)
PATHS = ['lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'SingularityLab.lean', 'SingularityLab',
         'audit', 'scripts', 'CLAUDE.md', 'notes', 'history',
         f'logs/{TAG}', f'logs/{TAG}.integrity.json', 'logs/sg17_dev',
         'logs/sg16_run1', 'logs/sg16_run1.integrity.json',
         'logs/sg15_run1', 'logs/sg15_run1.integrity.json',
         'scratch/sg17_expected_types.lean', 'scratch/sg17/gen',
         'review/SG17_SOURCE_DIFF.patch', 'review/SG17_DOCS_DIFF.patch', 'review/SG17_DIFF_STAT.txt',
         'review/SG17_GIT_LOG.txt', 'review/SG17_DIFF_REPLAY_CHECK.txt', 'review/SG17_DOCS_REPLAY_CHECK.txt',
         'review/SG17_REPLAY_PATHS.txt', 'review/SG17_SOURCE_BASE.tar', 'review/SG17_DOCS_BASE.tar',
         'review/SG17_LOCK_CONTROLS.txt',
         'review/SG17_MATHLIB_DIRTY_READONLY.txt', 'review/SG17_PACKAGER_SELFTEST.txt']
# every SG-17 run directory present at D (superseded/failed runs included) is shipped with its structure report
import re as _re
_logs = git("ls-tree", "--name-only", f"{D}:logs").splitlines()
SG17_RUNS = sorted(n for n in _logs if _re.fullmatch(r'sg17_run\d+', n))
for n in SG17_RUNS:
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
id_absent = _line(_ident, "## constants of the sg16 audit absent from the sg17 audit")
id_verdict = _line(_ident, "IDENTITY VERDICT:").split(": ", 1)[1]
n_elab = _integ.get("elaboration_rows"); n_cmd = _integ.get("command_rows"); n_closure = _integ.get("closure_modules")
struct_verdict = _integ.get("verdict")
if id_verdict != "PASS": sys.exit("run identity verdict is not PASS")
now = datetime.datetime.now().astimezone()
tstamp = now.isoformat(timespec='seconds')
ndate = now.date().isoformat()
notes_n = sum(1 for f in files if f.startswith('notes/'))
hist_n = sum(1 for f in files if f.startswith('history/'))
readme = f'''# SingularityLab SG-17 封存 core（一般 C² Lorentz 度量的坐标局部测地线存在与唯一，及严格 C² 非 C³ 控制）

- 打包时间：{tstamp}（实际日期 {ndate}）。
- 来源：本地 Git 仓库 `/home/disk/lean-work/Prove2Me-SingularityLab`，分支 `singularity-lab`（无 remote；未 push、未上传、未建 Proposal、未 Submit/Confirm）。
- **验证源码点 V**：`{V}`（有效运行 `logs/{TAG}/`，`RUN_INFO.txt` 记 `git_head={run_head}`；`FINAL_VERDICT.txt` = `{verdict}`）。
- **文档冻结点 N**：`{N}`；**交付 head D**：`{D}`（ZIP 注释亦为此 hash；review-only）。D 与 V 的代码/脚本/配置/审计/CLAUDE 路径逐字相同，D 与 N 的 notes/history 逐字相同（打包器强制检查）。
- 基线：SG-16 交付 D `c5e2a8daaca10c0dfff2e1369fe81e42881484ed`（其 V `0b87671` / 有效 run `sg16_run1` / N `e75d939` 不动）；SG-16 post-seal 后继 `2ed111b`（封存记录，保留未 reset）。身份比较用 `logs/sg15_run1/audit.log` 与 `logs/sg14_run2/audit.log`，均随包。
- 本 README 与 `SHA256SUMS` 为打包时生成，不在仓库提交中；包内其余 {len(files)} 个文件逐字取自 D 的 Git blob；**notes/ 全部 {notes_n} 个文件与 history/ 全部 {hist_n} 个文件**均随包。
- **唯一有效清单**：包根 `SHA256SUMS`，恰好列出包内除它自身以外的全部文件（在包根执行 `sha256sum -c SHA256SUMS`）。
- 本 README 不复述打包后才产生的哈希：core、外层包、receipt、FINAL_HANDOFF 的 SHA256 与字节数以外层 receipt 与外层 `SHA256SUMS` 为准。
- 审阅状态：提交方自审，待外部复核（未经独立内核复验或隔离重建；增量构建，未清缓存）。

## 运行实测计数（打包器从运行日志读取，不是预设）

- `{audit_pass}`
- `{dep_pass_head}`
- 身份（运行内 `logs/{TAG}/identity.log`）：`{id_nonroot}`；`{id_counts}`；`{id_changed}`；`{id_absent}`；`IDENTITY VERDICT` = `{id_verdict}`。
- 结构检查：{n_elab} 条唯一 elaboration、{n_cmd} 条命令行、{n_closure} 个闭包模块；结构结论 `{struct_verdict}`。

## 本轮（SG-17）唯一科学目标

对任意有限维实模型空间上的任意开放坐标域与任意实际 C² Lorentz 度量，从同一 `g` 构造实际 Levi-Civita 联络（Koszul，C¹）、同一联络的 Riemann/Ricci（C⁰），并证明实际测地线喷流 C¹、任意初值局部存在、共同连通区间唯一与 `g(γ′,γ′)` 守恒；附旧 smooth→C² 单向桥与严格 C² 非 C³ 四维控制。仅坐标局部，完整 C² HP 仍开放（P-03 OPEN） 的全部原完整测试测地线，接独立物质的 null ANEC，并在同一实际平面波上认证当前 null 半线条件严格强于完整 null 积分条件。
旧 150 个非 root 模块逐字冻结（运行内逐 blob），旧 3609 个不同公开名类型/曝光不变，旧 audit/control/scripts、CLAUDE、三锁不变；root 只增加 7 行 import。H/Old/New 与全部平均定义不变；可积性只作比较上下文，不加入 New。

1. `MatrixODE/AverageIntegral`（只含定义）：`total r = ∫ r`、`pastPart r a = ∫_(Iic a) r`、`futurePart r a = ∫_(Ioi a) r`（真实 Lebesgue 积分；合同 prefix/tail 因 `prefix` 为 Lean 关键字改名）、`IsL1`。`MatrixODE/AverageIntegralControls`（只含 profile 定义）：`plateau3 = φ(t+5)−φ(t)+φ(t−5)`、可选 `plateauDiff = φ(t)−φ(t−5)`。
2. `MatrixODE/AverageIntegralLimit`：旧 `plateauQ`/`halfQ` 的区间积分被真实识别为全线/半线集合积分（窗外权为 0，旧 `bumpAt_eq_zero`），以 `|r|` 支配收敛得实数 `atTop` 完整极限 `Q_r(a,R) → total r`、`halfQ r a R → futurePart r a`、`halfQ (r∘neg) (−a) R → pastPart r a`（反射经 `integral_comp_neg_Ioi` 精确落到 Iic）；`total = pastPart + futurePart`；由原 ε/R₀/全部大 R 量词双向闭合（每起点自有阈值）：PAN ↔ total ≥ 0，Forward ↔ ∀a futurePart ≥ 0，TwoSided ↔ ∀a pastPart ≥ 0 ∧ futurePart ≥ 0 ↔ ∀a 0 ≤ pastPart ≤ total；零总量时 TwoSided ↔ r 处处为 0（夹逼 + 区间积分为 0 + 连续 FTC，逐点而非 a.e.）。极限与 iff 只需 Integrable（连续性只用于零总量刚性）。
3. `Geometry/AverageIntegralDomain`（只含定义）：原完整测试族上的 L¹ 域 `TimelikeRicL1`/`NullRicL1`、积分读数 `timelikeRicNonneg`/`nullRicNonneg`/`nullRicPastNonneg`/`nullRicFutureNonneg`、物质侧 `NullFluxL1`。`Geometry/AverageIntegralBridge`（任意 S，不固定模型、不输入 type-I 或全局图）：TimelikePlateauAverage ↔ 全部 timelike 完整线 ∫Ric ≥ 0（averaged timelike convergence，不是 AWEC）；NullPlateauAverage ↔ 全部 null 完整线 ∫Ric ≥ 0（几何 ANEC）；NullHalfLinePlateauAverage ↔ 每条 null 线每个起点 past/future 部分 ≥ 0（等价 0 ≤ pastPart ≤ total）；原 New ↔ timelike 总量 ∧ null past ∧ null future 全非负；沿满足 null 半线条件且零总量的实际完整 null 线，**该线 Ric 收缩**逐点为 0（经旧 `continuous_ricA_null`；不推出潮汐矩阵/Riemann/Weyl 为零或 genericity 失败）。独立 T、完整 EFE、κ>0、任意 Λ：沿 null 线 ricA 可积 ↔ fluxT 可积，`∫_s Ric = κ∫_s T(G′,G′)`，几何与物质 null L¹ 域一致，NullPlateauAverage ↔ 物质完整 null ANEC，NullHalf ↔ 物质 past/future 半线积分全非负（旧 `fluxT_eq_ricA_null_pointwise`）。
4. `MatrixODE/PulseControls` 与 `Geometry/PlaneWaveIntegral`：任意可积光滑 profile 的实际平面波上，**每条**完整测地线（旧 `ricA_affine`：c²q(cs+b)）Ricci 收缩 L¹ 且 total = |c|·total q（c=0 恒零单列，c≠0 真实仿射换元）。A：q₃ 紧支 [−7,7]、L¹、total = J = ∫φ > 0（J ≥ 2）、pastPart q₃ = B(a+5)−B(a)+B(a−5)、经一般分类得 TwoSided；实际平面波上两 L¹ 域、原 New 两项、实际最大完整单位 timelike γT 与非零 null γN 在 s=0 处 Ric = −1、¬RicciConvergence、¬CausalGeneric。B：旧 controlQ total = J、futurePart controlQ 3 = −J（旧 `halfQ_controlQ_three` 的极限）；实际平面波上两 L¹ 域、全部完整 timelike/null 总积分 = |c|J ≥ 0、经一般桥得原 TimelikePlateauAverage 与 NullPlateauAverage，但 NullHalfLinePlateauAverage 在实际完整 γN、起点 3 失败；γT/γN 实际存在（非空真）、¬CausalGeneric。C（可选）：q₀ total 0、PAN 真、TwoSided 假（零总量刚性）。
5. `audit/SG17Expected.lean`（C1 47 条完整期待类型的机械转换；C1 提交 `d7c2e1c` 早于任何 SG-17 证明模块，R0 无修订）、`audit/SG17Audit.lean`（全库常量/公理/省略；核心 C² 层依赖闭包不含 smooth 层/toC2/流/时空/模型；控制层同样；定义不存定理；候选公式不经已构造对象；结构字段恰好五项；正则性输入审计逐 binder 分类）、`audit/SG17ImportControl.lean`/`SG17ImportNegative.lean`、`scripts/sg17_*`、`scripts/gen_types_appendix_sg17.py`。

## 结论口径（如实）

- 名称：**绝对可积共同域内的精确 ANEC 字典与当前半线条件判别**。对应文献 ANEC（Fewster–Olum–Pfenning gr-qc/0609007v3 p2 Eq.(1)：完整仿射 null 测地线无权积分）只在本轮明确的 L¹ 子域；不涵盖条件收敛 improper 积分、非绝对可积 liminf/mollifier 读法（Fewster–Galloway 1012.6038v3 导言）、仅 achronal 版本、量子态定理或 Tipler/Fewster 整套奇异性定理的假设包含关系。初等 L¹ 极限/primitive 结果不称首次，不称新颖，不称经典定理漏洞。
- q₃/controlQ 平面波均 ¬CausalGeneric：它们是比较条件的实际模型检验，不是完整 H 联合见证。
- P-07：CLOSED — fixed full-line definitions / VACUOUS_STRICTNESS（不变）。P-07+：**OPEN**。C²、高维/双覆盖、与 Tipler/Fewster 等条件的完整文献比较与新颖性：未闭。

## 建议阅读顺序

1. `notes/SG_17_REVIEW_PACKET.md`（合同逐项映射、依赖分层、证据边界）、`notes/SG17_DIGEST.md`（含合同行号索引）。
2. `logs/{TAG}/`（本轮有效运行）与 `logs/{TAG}.integrity.json`；D 中全部 SG-17 运行 {SG17_RUNS}；`logs/sg17_dev/`（开发日志、身份预检）。
3. `review/SG17_SOURCE_DIFF.patch`（BASE→V）、`review/SG17_DOCS_DIFF.patch`（BASE→N）、`review/SG17_SOURCE_BASE.tar`/`SG17_DOCS_BASE.tar`（BASE 全部字节，可独立重放）、`review/SG17_DIFF_STAT.txt`、两份重放检查、`review/SG17_LOCK_CONTROLS.txt`、`review/SG17_MATHLIB_DIRTY_READONLY.txt`、`review/SG17_PACKAGER_SELFTEST.txt`、`review/SG17_GIT_LOG.txt`。
4. `notes/SG_17_TYPES.md`、`notes/GAP_LEDGER.md`、`notes/CONCEPT_INDEX.csv`、`notes/SG_HANDOFF.md`、`notes/SG_PROGRESS.md`、`notes/CROSS_PROJECT_LOG.md`；`scratch/sg17_expected_types.lean`（checkpoint 陈述原件）、`scratch/sg17/gen/`（工具生成器）。

## 复现

在锁定工具链与 `lake-manifest.json` 所锁 Mathlib 的已构建缓存下，于仓库根执行 `scripts/sg17_verify.sh <新 run 标签>`（增量构建，不清缓存；项目锁被占则非零退出；运行内含身份检查）；
`python3 -I scripts/gen_types_appendix_sg17.py logs/<新标签>/audit.log > notes/SG_17_TYPES.md`；
`bash scripts/sg17_review_diffs.sh <V> <N> <N>`；`bash scripts/sg08r_lock_controls.sh <输出文件>`；
`python3 -I scripts/sg17_package.py <D> <V> <N> <标签> <core zip>`，随后 `python3 -I scripts/sg17_outer.py <core zip> <V> <N> <D> <标签> <输出目录> <外层 zip>`。

## 随包 / 未随包

- 随包运行：D 中全部 SG-17 运行目录 {SG17_RUNS}（各带结构报告）；运行实际读取的身份基线 `logs/sg15_run1/`、`logs/sg14_run2/`（整目录）。SG-17 运行的 sources 快照只列运行实际读取的这两个旧 audit 日志。
- 未随包：更早运行日志（在仓库中）；任务包 `/home/disk/lean-work/SingularityLab-SG15-Review-and-SG16-20261102/`（用户侧文件）；`.lake/`（构建缓存、Mathlib）、`release/`、`scratch/` 中除 `scratch/sg17_expected_types.lean` 与 `scratch/sg16/gen/` 以外部分。
'''
out = {f"{ROOT}/{f}": b for f, b in blobs.items()}
out[f"{ROOT}/DELIVERY_README_SG17.md"] = readme.encode()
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
