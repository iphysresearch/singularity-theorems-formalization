#!/usr/bin/env python3
"""Build the SG-09 sealed core ZIP (source/log/review archive) from the delivery commit.

Usage (repo root, clean worktree, HEAD = delivery commit D):
  python3 -I scripts/sg09_package.py <delivery-commit> <verified-commit> <run-tag> <core-zip>

Carry-over fixes from the SG-08R external review (§3), applied here:
  * **every script the run actually calls is shipped** — the required list below is checked
    explicitly and the packager refuses if any is missing (SG-08R omitted scripts/sg08_identity.py);
  * the code/script/config paths of D must be byte-identical to V, so the sealed core's source
    really is the verified source;
  * the ZIP comment is D, the manifest lists every member except itself;
  * the out-of-package receipt and the FINAL_HANDOFF are written by scripts/sg09_outer.py
    afterwards — the core is never rewritten, and the FINAL_HANDOFF never embeds its own hash.
Exit status 1 on any failure.
"""
import datetime, hashlib, os, subprocess, sys, zipfile, json

def final_verdict(text):
    """The LAST line of FINAL_VERDICT.txt that starts with `FINAL VERDICT:`, stripped; else None."""
    hits = [l.strip() for l in text.splitlines() if l.strip().startswith("FINAL VERDICT:")]
    return hits[-1] if hits else None

SELFTEST = "--selftest" in sys.argv
D = V = TAG = ZIP = None
if not SELFTEST:
    D, V, TAG, ZIP = sys.argv[1:5]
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


ROOT = "SingularityLab_SG09"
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
diff = git("diff", "--name-only", V, D, "--", *CODE).strip()
if diff: sys.exit("code/script/config paths differ between V and D:\n" + diff)

# every script that the verification run actually invokes must be shipped (SG-08R carry-over #4)
REQUIRED = [
    "scripts/sg09_verify.sh", "scripts/sg08r_harness.sh", "scripts/sg08r_integrity.py",
    "scripts/sg08r_lock_controls.sh", "scripts/sg09_identity.py", "scripts/sg08_identity.py",
    "scripts/sg08r_identity.py", "scripts/sg09_package.py", "scripts/sg09_outer.py",
    "scripts/sg09_review_diffs.sh", "scripts/gen_types_appendix_sg09.py",
    "scripts/gen_types_appendix_sg08.py", "scripts/sg02_closure.py", "scripts/lean_source_scan.py",
    "audit/SG09Audit.lean", "audit/SG09ImportControl.lean", "audit/SG09ImportNegative.lean",
]
PATHS = ["lakefile.toml", "lake-manifest.json", "lean-toolchain", "SingularityLab.lean", "SingularityLab",
         "audit", "scripts", "CLAUDE.md",
         "notes/SG_09_REVIEW_PACKET.md", "notes/SG_09_TYPES.md", "notes/SG_08_REVIEW_PACKET.md",
         "notes/SG_08_TYPES.md", "notes/SG_08R_REVIEW.md", "notes/SG_HANDOFF.md",
         "notes/SG_PROGRESS.md", "notes/SOURCE_MAP.md", "notes/CROSS_PROJECT_LOG.md",
         "notes/SG_07_REVIEW_PACKET.md",
         f"logs/{TAG}", f"logs/{TAG}.integrity.json", "logs/sg08r_run2", "logs/sg08_run1",
         "logs/sg08r_run1", "logs/sg07_run1/audit.log", "logs/sg06_run2/audit.log",
         "review/SG09_SOURCE_DIFF.patch", "review/SG09_DOCS_DIFF.patch", "review/SG09_DIFF_STAT.txt",
         "review/SG09_GIT_LOG.txt", "review/SG09_IDENTITY_CHECKS.txt",
         "review/SG09_DIFF_REPLAY_CHECK.txt", "review/SG09_REPLAY_PATHS.txt",
         "review/SG09_LOCK_CONTROLS.txt", "history/manifests"]
files = [f for f in git("ls-tree", "-r", "--name-only", D, "--", *PATHS).splitlines() if f]
for p in PATHS + REQUIRED:
    if not any(f == p or f.startswith(p + "/") for f in files): sys.exit(f"missing in {D}: {p}")
blobs = {f: git("show", f"{D}:{f}", binary=True) for f in files}
info = blobs[f"logs/{TAG}/RUN_INFO.txt"].decode()
run_head = next(l.split("=", 1)[1] for l in info.splitlines() if l.startswith("git_head="))
if run_head != V: sys.exit(f"run head {run_head} is not the verified commit {V}")
now = datetime.datetime.now().astimezone()
readme = f"""# SingularityLab SG-09 封存 core（点源有限预算与三分支 HP 统一）

- 打包时间：{now.isoformat(timespec='seconds')}（实际日期 {now.date().isoformat()}）。
- 来源：本地 Git 仓库 `/home/disk/lean-work/Prove2Me-SingularityLab`，分支 `singularity-lab`（无 remote；未 push、未上传、未建 Proposal、未 Submit/Confirm）。
- **验证源码点 V**：`{V}`（运行 `logs/{TAG}/`，`RUN_INFO.txt` 记 `git_head={run_head}`；`FINAL_VERDICT.txt` = `{verdict}`）。
- **交付 head D**：`{D}`（ZIP 注释亦为此 hash）。D 与 V 的代码/脚本/配置/审计/指令路径逐字相同（`git diff V D -- <code paths>` 为空，由打包器强制检查）；
  V 之后只增加日志、类型附录、文档与审阅记录。
- 基线：SG-08R 交付 `df124d210db1024f82228390d380dba67ebe9c3e`（有效验证 `beeda175…`，run `sg08r_run2`）。
- 本 README 与 `SHA256SUMS` 为打包时生成，**不在仓库提交中**；包内其余 {len(files)} 个文件逐字取自 D 的 Git blob（`scripts/sg09_package.py`）。
- **唯一有效清单**：包根 `SHA256SUMS`，恰好列出包内除它自身以外的全部文件（在包根执行 `sha256sum -c SHA256SUMS`）。
- 审阅状态：提交方自审；**待外部复核**（未经外部静态审阅，未经独立内核复验或隔离重建）。

## 本轮（SG-09）实际新增

1. **09A** `Geometry/PointSourceBudgetAlong`：点源有限窗口共轭判据 `conjugate_of_finiteWindow_null_along`
   （点源初值 `J(a)=0`、`DJ(a)=e(a)`，窗口 `[t₁,t₁+2R]` 在域内，`det A(t₁)≠0` 且 `J₂(Ric,t₁,R) < −θ(t₁)`
   ⟹ 存在 `a` 的共轭点 `b ∈ (t₁, t₁+2R]`）。**不在 `a` 处取 `A` 逆**，不用半线聚焦/退出或旧点态捷径。
2. **09B** `Geometry/PointPlateauBudget`：`ReconvergingFiniteBudget` 谓词（真实未来 null 方向、点源标架与
   Jacobi 族、`t₁>0` 可逆负膨胀、全 ℝ 测地前件下的有限预算），`NullHalfLinePlateauAverage` 的比较蕴含，
   真实退出 `exit_of_reconverging_pointBudget`，紧 EFut、future singleton trapped set，未来/过去点源根与见证。
3. **09C** `Geometry/FiniteBudgetHP`：三选一触发 `HPFiniteBudgetTrappingCondition`、时间对偶、主根
   `hawking_penrose_finiteBudget` 与对偶根及 `exists_incomplete_end` 见证；旧半线条件 ⟹ 新触发的比较，
   并重导 SG-06 三分支根（新名，旧证明体不改）。
4. **09D** `Geometry/PointBudgetControls`：实际 `q≡2` 平面波上沿 `γN` 的真实 Jacobi 族 `J_j = sin·e_j`
   （`A = sin·I`、`P = cos·I`、`θ = 2cos/sin`，`t₁ = 3π/4` 处负膨胀），经实际曲率（非半线捷径）得到有限预算并调用
   09A 取得真实共轭点；同一时空 `¬CausalGeneric`、`γN` 仍全 ℝ 最大未来 null。`K=0`、`A = t·I`、`P = I`
   点源矩阵负对照：`θ(a)=2/a>0` 且 `¬PlateauFocusingBudget`。
5. **审计** `audit/SG09Audit.lean`：全常量审计（110 模块、3385 常量）、SG-DEP tier A 86 / tier B 5、
   31 个禁用常量、24 条正对照、三个新谓词完整正文、`pp.all` 主根类型、自覆盖检查。

## 建议阅读顺序

1. `notes/SG_09_REVIEW_PACKET.md`：本轮合同映射、证明链、严格性与证据边界。
2. `logs/{TAG}/`：新干净运行（`STEP_MANIFEST.tsv`、`EXIT_CODES.txt`、逐模块 elaboration、审计与回归、
   import 正负控制、`FINAL_VERDICT.txt`）与 `logs/{TAG}.integrity.json`（外部结构报告）。
   `logs/sg08r_run2/` 为 SG-08R 的有效验证（本包保留），`logs/sg08_run1` 与 `logs/sg08r_run1` 为历史。
3. `review/SG09_SOURCE_DIFF.patch`（BASE→V）、`review/SG09_DOCS_DIFF.patch`（BASE→D 文档）、
   `review/SG09_DIFF_STAT.txt`、`review/SG09_DIFF_REPLAY_CHECK.txt`、`review/SG09_IDENTITY_CHECKS.txt`、
   `review/SG09_LOCK_CONTROLS.txt`、`review/SG09_GIT_LOG.txt`。
4. `notes/SG_09_TYPES.md`（只从结构检查通过的运行日志生成）、`notes/SG_HANDOFF.md`、`notes/SG_PROGRESS.md`。

## 复现

在锁定工具链与 `lake-manifest.json` 所锁 Mathlib 的已构建缓存下，于仓库根执行
`scripts/sg09_verify.sh <新 run 标签>`（增量构建，不清缓存；不是隔离重建；项目锁被占则非零退出）；
`python3 -I scripts/gen_types_appendix_sg09.py logs/<新标签>/audit.log > notes/SG_09_TYPES.md`；
`python3 -I scripts/sg09_identity.py logs/sg08r_run2/audit.log logs/<新标签>/audit.log <V> logs/sg07_run1/audit.log`；
`scripts/sg09_review_diffs.sh <V> <D>`；`scripts/sg08r_lock_controls.sh <输出文件>`；
`python3 -I scripts/sg09_package.py <D> <V> <标签> <core zip>`，随后 `python3 -I scripts/sg09_outer.py ...`。

## 文档提及但未随包的文件

- `logs/sg09_dev/`、更早运行日志：在仓库中，不入本包。
- 任务包 `/home/disk/lean-work/SingularityLab-SG08R-Review-and-SG09-20261030/`：用户侧文件，不入本包。
- `.lake/`（构建缓存、Mathlib）、`scratch/`、`release/`：不入本包。故本包**不能**脱离 Mathlib 缓存独立构建。
"""
out = {f"{ROOT}/{f}": b for f, b in blobs.items()}
out[f"{ROOT}/DELIVERY_README_SG09.md"] = readme.encode()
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
print(f"members={len(names)} listed={len(listed)} delivery={D} verified={V} verdict={verdict}")
print(f"core_zip={os.path.abspath(ZIP)}")
print(f"core_sha256={zsha} core_bytes={os.path.getsize(ZIP)}")
print("CORE PACKAGE CHECK: " + ("PASS" if ok else "FAIL"))
sys.exit(0 if ok else 1)
