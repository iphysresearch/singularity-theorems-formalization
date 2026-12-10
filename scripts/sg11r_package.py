#!/usr/bin/env python3
"""Build the SG-11R sealed core ZIP (source/log/review archive) from the delivery commit.

Usage (repo root, clean worktree, HEAD = delivery commit D):
  python3 -I scripts/sg11r_package.py <delivery-commit D> <verified-commit V> <doc-freeze-commit N> <run-tag> <core-zip>

Carry-over fixes from the SG-08R external review (§3), applied here:
  * **every script the run actually calls is shipped** — the required list below is checked
    explicitly and the packager refuses if any is missing (SG-08R omitted scripts/sg08_identity.py);
  * the code/script/config paths of D must be byte-identical to V, so the sealed core's source
    really is the verified source;
  * the ZIP comment is D, the manifest lists every member except itself;
  * the out-of-package receipt and the FINAL_HANDOFF are written by scripts/sg11r_outer.py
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


ROOT = "SingularityLab_SG11R"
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
    'scripts/sg11r_verify.sh', 'scripts/sg08r_harness.sh', 'scripts/sg08r_integrity.py',
    'scripts/sg08r_lock_controls.sh', 'scripts/sg11r_identity.py', 'scripts/sg11_identity.py',
    'scripts/sg10_identity.py', 'scripts/sg09_identity.py',
    'scripts/sg11r_package.py', 'scripts/sg11r_outer.py', 'scripts/sg11r_review_diffs.sh',
    'scripts/sg11_package.py', 'scripts/sg11_outer.py', 'scripts/sg11_review_diffs.sh',
    'scripts/gen_types_appendix_sg11r.py', 'scripts/gen_types_appendix_sg11.py',
    'scripts/sg02_closure.py', 'scripts/lean_source_scan.py',
    'audit/SG11RAudit.lean', 'audit/SG11RExpected.lean',
    'audit/SG11RImportControl.lean', 'audit/SG11RImportNegative.lean',
    'audit/SG11Audit.lean', 'audit/SG11ImportControl.lean', 'audit/SG11ImportNegative.lean',
    'audit/SG10Audit.lean', 'audit/SG10ImportControl.lean', 'audit/SG10ImportNegative.lean',
]
PATHS = ['lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'SingularityLab.lean', 'SingularityLab',
         'audit', 'scripts', 'CLAUDE.md',
         'notes/SG_11R_REVIEW_PACKET.md', 'notes/SG_11R_TYPES.md',
         'notes/SG_11_REVIEW_PACKET.md', 'notes/SG_11_TYPES.md', 'notes/SG_10_REVIEW_PACKET.md',
         'notes/SG_10_TYPES.md', 'notes/SG_09_REVIEW_PACKET.md',
         'notes/SG_09_TYPES.md', 'notes/SG_09R_REVIEW.md', 'notes/SG_HANDOFF.md',
         'notes/SG_PROGRESS.md', 'notes/SOURCE_MAP.md', 'notes/CROSS_PROJECT_LOG.md',
         'notes/CROSS_PROJECT_PROTOCOL.md', 'notes/CONCEPT_INDEX.csv', 'notes/GAP_LEDGER.md',
         f'logs/{TAG}', f'logs/{TAG}.integrity.json', 'logs/sg09_run3', 'logs/sg09_run3.integrity.json',
         'logs/sg11_run1', 'logs/sg11_run1.integrity.json', 'logs/sg11_run2', 'logs/sg11_run2.integrity.json',
         'logs/sg11_run3', 'logs/sg11_run3.integrity.json',
         'logs/sg11_run4', 'logs/sg11_run4.integrity.json', 'logs/sg11_run5', 'logs/sg11_run5.integrity.json',
         'logs/sg11_run6', 'logs/sg11_run6.integrity.json', 'logs/sg11r_dev',
         'logs/sg11r_run1', 'logs/sg11r_run1.integrity.json',
         'logs/sg11r_run2', 'logs/sg11r_run2.integrity.json',
         'logs/sg11r_dev/verify_run1_console.log', 'logs/sg11r_dev/verify_run2_console.log',
         'logs/sg11r_dev/identity_pre_fix_fail.txt', 'logs/sg11r_dev/review_pre_fix',
         'logs/sg10_run2', 'logs/sg10_run2.integrity.json',
         'logs/sg10_run1', 'logs/sg11_dev',
         'review/SG11R_SOURCE_DIFF.patch', 'review/SG11R_DOCS_DIFF.patch', 'review/SG11R_DIFF_STAT.txt',
         'review/SG11R_GIT_LOG.txt', 'review/SG11R_IDENTITY_CHECKS.txt',
         'review/SG11R_DIFF_REPLAY_CHECK.txt', 'review/SG11R_DOCS_REPLAY_CHECK.txt',
         'review/SG11R_REPLAY_PATHS.txt', 'review/SG11R_LOCK_CONTROLS.txt',
         'review/SG11R_MATHLIB_DIRTY_READONLY.txt', 'history/manifests', 'history/autosave']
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
readme = f'''# SingularityLab SG-11 封存 core（真实标量 dφ、势能应力、协变 Hessian/KG 与原三触发 HP 桥）

- 打包时间：{tstamp}（实际日期 {ndate}）。
- 来源：本地 Git 仓库 `/home/disk/lean-work/Prove2Me-SingularityLab`，分支 `singularity-lab`（无 remote；未 push、未上传、未建 Proposal、未 Submit/Confirm）。
- **验证源码点 V**：`{V}`（运行 `logs/{TAG}/`，`RUN_INFO.txt` 记 `git_head={run_head}`；`FINAL_VERDICT.txt` = `{verdict}`）。
- **文档冻结点 N**：`{N}`（notes/history 的最终文档，含类型附录与回读记录；其后不再改动 notes）。
- **交付 head D**：`{D}`（ZIP 注释亦为此 hash；review-only）。D 与 V 的代码/脚本/配置/审计/指令路径逐字相同，D 与 N 的 notes/history 逐字相同，二者由打包器强制检查。
- 基线：SG-11 交付 `645c47099fc1f00499a57807195f83313fa24ba6`（其有效验证 V `6c5c9ca` / run `sg10_run2` 原样保留、不重跑；失败历史 `logs/sg10_run1` 亦原样保留）。
- 本轮被取代的验证运行（各自 PASS，原样随包）：`sg11_run1`（V1 `78fa5fa`）、`sg11_run2`（V2 `1b6761c`）、`sg11_run3`（V3 `92b8c9e`）、`sg11_run4`（V5 `907dc6a`）、`sg11_run5`（`051c2cb`，由另一个并发本地会话启动，见 `notes/SG_HANDOFF.md`）；源码点 V4 `c90a324` 未单独验证。它们之后各发现真实**工具/文案**缺陷（类型附录生成器未定义变量、外层清单 core 名、README 的 f-string 花括号、交接仍含 SG-10 条目、README 声称随包但未导出的历史日志、被删去的“复现”标题），数学源零改动。
- 本 README 与 `SHA256SUMS` 为打包时生成，不在仓库提交中；包内其余 {len(files)} 个文件逐字取自 D 的 Git blob。
- **唯一有效清单**：包根 `SHA256SUMS`，恰好列出包内除它自身以外的全部文件（在包根执行 `sha256sum -c SHA256SUMS`）。
- 本 README 不复述任何打包后才产生的哈希：core、外层包、receipt、FINAL_HANDOFF 的 SHA256 与字节数以外层 receipt 与外层 `SHA256SUMS` 为准。
- 审阅状态：提交方自审，待外部复核（未经独立内核复验或隔离重建；增量构建，未清缓存）。

## 本轮（SG-11R）实际新增模块（SG-11 的 122 个数学模块与全部旧公开类型/单模块曝光冻结，root 仅增加 4 行 import；身份检查见 `review/SG11R_IDENTITY_CHECKS.txt`）

1. `Geometry/ScalarMatterTrigger`（R1）：完整标量 EFE 与 κ>0 下，**原** `HPTrappingCondition` / `HPTrappingConditionDual` 推出实际 `S.scalarStress φ U` 的物质预算触发（`originalTrigger_implies_matterBudget` / `…Dual…`）；转换不输入 chronology、平均、genericity 或 complete，预算由已证明的标量 NCC → 半线 → 旧预算 iff 供给。另名原触发路线 `hawking_penrose_scalar_via_matter`、`_dual` 与两个有限端点见证**实际调用** SG-10 `hawking_penrose_matterBudget` / `_dual`。
2. `Geometry/ScalarPotential`（R4）：`SmoothPotential`（`ContDiff ℝ ⊤` 字段被实际用于可微性与 `HasDerivAt U (deriv U u) u` 的导数绑定）；`SmoothEinsteinKGSystem` 透明等于旧完整标量 EFE ∧ KG（对 `U.toFun`）；三个常势的真实光滑性；两个正控制给出光滑系统，`U≡+1` 负控制仍为 EFE 失败。旧任意 U 的代数定理保留不变。
3. `Geometry/ScalarKGHP`（R2）：以光滑系统为输入的 HP 主根、对偶根与两个有限端点见证（κ≥0），以及 κ>0 时经 SG-10 物质根的系统版本；**HP 证明只消费系统的 EFE 半边**，不声称 EFE 推出 KG。
4. `Geometry/ScalarPointControls`（R3）：实际 `pw.scalarStress phiU UZero` 的点源预算（由 `phiU_scalarEFE` 的窗口成本等式运输），随后**直接调用** SG-10 `exists_conjugate_of_matterPointBudget_along` 得到真实共轭点与 `b ≤ 3π/4 + 2R` 上界；保持 γN 全 ℝ 最大、future null、¬CausalGeneric，不作不完备或整个光锥触发断言。
5. 固定期待类型 `audit/SG11RExpected.lean`（完整类型 + 直接应用定理的精确匹配，非名字存在检查），审计 `audit/SG11RAudit.lean`（含 4 个目标模块非空断言、私有/生成常量对照、正对照与 KG 是否被消费的记录），导入正负控制 `audit/SG11RImportControl.lean` / `audit/SG11RImportNegative.lean`，工具 `scripts/sg11r_*`。SG11Audit 与 SG10…SG06 审计作回归继续执行。

## 建议阅读顺序

1. `notes/SG_11_REVIEW_PACKET.md`：合同映射、依赖分层与证据边界。
2. `logs/{TAG}/`（本轮有效运行）与 `logs/{TAG}.integrity.json`；随包的历史运行：`logs/sg11_run1/` … `logs/sg11_run5/` 与各自 `integrity.json`（本轮被取代的验证，各自 PASS，原样保留）、`logs/sg10_run1/`（SG-10 失败历史）、`logs/sg10_run2/`、`logs/sg09_run3/`；`logs/sg11_dev/` 为开发期日志与自动保存回读记录。
3. `review/SG11R_SOURCE_DIFF.patch`（BASE→V）、`review/SG11R_DOCS_DIFF.patch`（BASE→N）、`review/SG11R_DIFF_STAT.txt`、`review/SG11R_DIFF_REPLAY_CHECK.txt`、`review/SG11R_DOCS_REPLAY_CHECK.txt`、`review/SG11R_IDENTITY_CHECKS.txt`、`review/SG11R_LOCK_CONTROLS.txt`、`review/SG11R_MATHLIB_DIRTY_READONLY.txt`。
4. `notes/SG_11_TYPES.md`、`notes/SG_HANDOFF.md`、`notes/SG_PROGRESS.md`、`notes/CROSS_PROJECT_LOG.md`。

## 复现

在锁定工具链与 `lake-manifest.json` 所锁 Mathlib 的已构建缓存下，于仓库根执行 `scripts/sg11r_verify.sh <新 run 标签>`（增量构建，不清缓存；项目锁被占则非零退出）；
`python3 -I scripts/gen_types_appendix_sg11r.py logs/<新标签>/audit.log > notes/SG_11R_TYPES.md`；
`python3 -I scripts/sg11r_identity.py logs/sg11_run6/audit.log logs/<新标签>/audit.log <V> logs/sg10_run2/audit.log`；
`bash scripts/sg11r_review_diffs.sh <V> <N> <D>`；`bash scripts/sg08r_lock_controls.sh <输出文件>`；
`python3 -I scripts/sg11r_package.py <D> <V> <N> <标签> <core zip>`，随后 `python3 -I scripts/sg11r_outer.py <core zip> <V> <N> <D> <标签> <输出目录> <外层 zip>`。

## 文档提及但未随包的文件

- 更早运行日志：在仓库中，不入本包。
- 任务包 `/home/disk/lean-work/SingularityLab-SG10-Review-and-SG11-20261031/`：用户侧文件，不入本包。
- `notes/` 下 SG-00…SG-09R 的旧文档共 24 份：未导出到本包（本轮未改动它们），本包的 notes 覆盖范围是 `notes/SG_09R_REVIEW.md`、`SG_09*`、`SG_10*`、`SG_11*`、`SG_HANDOFF.md`、`SG_PROGRESS.md`、`SOURCE_MAP.md`、`CROSS_PROJECT_LOG.md` 与 `history/manifests`；不得把"未导出"与"已核验"混淆。
- `.lake/`（构建缓存、Mathlib）、`scratch/`、`release/`：不入本包，故本包不能脱离 Mathlib 缓存独立构建。
'''
out = {f"{ROOT}/{f}": b for f, b in blobs.items()}
out[f"{ROOT}/DELIVERY_README_SG11R.md"] = readme.encode()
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
