#!/usr/bin/env python3
"""Build the SG-21 sealed core ZIP (source/log/review archive) from the delivery commit.

Usage (repo root, clean worktree, HEAD = delivery commit D):
  python3 -I scripts/sg21_package.py <delivery-commit D> <verified-commit V> <doc-freeze-commit N> <run-tag> <core-zip>
  python3 -I scripts/sg21_package.py --selftest

New file, derived from the frozen scripts/sg19_package.py (which stays unchanged); same design as SG-18/19:
the frozen SG-17 packager and outer tool carried **hard-coded scientific prose** from SG-16 (ANEC /
half-line / q₃ / controlQ) into SG-17 deliverables; hash/CRC checks could not detect it.  This
packager therefore contains **no scientific prose of its own**:
  * the scientific part of DELIVERY_README_SG21.md is copied verbatim from the block between
    `<!-- SG21-SCIENCE:BEGIN -->` and `<!-- SG21-SCIENCE:END -->` of `notes/SG_21_REVIEW_PACKET.md`
    at D (written at N from the current SG-21 contract and digest);
  * a **semantic gate** (`semantic_gate`, also used by scripts/sg21_outer.py) refuses the package
    unless that block has the required sections (goal / general results / controls / C1 chain /
    open items / status), names every headline SG-21 theorem that actually occurs in the run's
    `#print axioms` output, states the real number of expected targets of `audit/SG21Expected.lean`
    and the real C1 commit (first commit of SingularityLab/Geometry/SG21Spec.lean), cites the SG-21
    contract hash, keeps P-03 and P-07+ OPEN, and contains none of the stale SG-16 … SG-20
    markers.  Byte checks remain as before and are not a substitute.
Carried over unchanged: every script the run calls is shipped; code/script/config paths of D are
byte-identical to V; notes/history of D equal N; ZIP comment = D; manifest lists every member
except itself; the receipt and the FINAL_HANDOFF are written afterwards by scripts/sg21_outer.py.
Exit status 1 on any failure.
"""
import datetime, hashlib, os, re, subprocess, sys, zipfile, json

CONTRACT_SHA = "b80ba17a0eb55fee36583dba92b28a6a99b30fe81652055fd40018b3c3ffef39"
BEGIN, END = "<!-- SG21-SCIENCE:BEGIN -->", "<!-- SG21-SCIENCE:END -->"
SECTIONS = ["### 状态", "### 唯一科学目标", "### 一般结果", "### 控制", "### C1 链", "### 未闭"]
HEADLINE = ["spray_derivative", "local_phase_flow", "chart_variation", "phase_chart",
            "variation_jacobi", "jacobi_realization", "exists_c1_flow", "exists_localPhaseFlow",
            "variation_of_flow", "variationJacobi_of_flow", "jacobiRealization", "control_position",
            "control_correction", "control_velocity", "negative_spray", "negative_linear",
            "bField_isJacobi", "famL_not_geodesic"]
STALE = ["ANEC", "q₃", "controlQ", "07eee86", "37→42", "AverageIntegral", "plateau3",
         "PlaneWaveIntegral", "NullHalf", "d7c2e1c", "47 条期待类型", "q₀", "195ef99",
         "51 条期待类型", "科学目标全部 Lean 证明", "74730dd", "16 条期待类型", "a3eb00d",
         "18 条期待类型", "全区间变分已证", "C2HP 已闭"]
ANCHORS = ["C²", "LorentzSpacetimeC2", "相流", "Jacobi", "变分", "P-03", "P-07+", "OPEN",
           CONTRACT_SHA[:16]]


def science_block(packet_text):
    """The text strictly between the two markers (exactly one pair), else None."""
    if packet_text.count(BEGIN) != 1 or packet_text.count(END) != 1:
        return None
    a = packet_text.index(BEGIN) + len(BEGIN)
    b = packet_text.index(END)
    return packet_text[a:b].strip("\n") if b > a else None


def semantic_gate(block, audit_log, n_expected, c1_commit):
    """Return a list of failures (empty = pass).  `audit_log` is the run's audit log text."""
    fails = []
    if block is None:
        return ["science block markers missing or not unique"]
    for s in SECTIONS:
        if not re.search("^" + re.escape(s) + r"\b", block, re.M):
            fails.append(f"missing section {s}")
    for m in STALE:
        if m in block:
            fails.append(f"stale marker {m!r} present")
    for a in ANCHORS:
        if a not in block:
            fails.append(f"anchor {a!r} missing")
    printed = set(re.findall(r"^'([^']+)' depends on axioms", audit_log, re.M))
    last = {p.rsplit(".", 1)[-1] for p in printed}
    for h in HEADLINE:
        if h not in last:
            fails.append(f"headline {h} is not a declaration of the run audit")
        if not re.search(r"`(?:[\w.]*\.)?" + re.escape(h) + r"`", block):
            fails.append(f"headline {h} not named in the science block")
    if f"{n_expected} 条" not in block:
        fails.append(f"expected-type count {n_expected} not stated")
    if c1_commit and c1_commit not in block:
        fails.append(f"C1 commit {c1_commit} not stated")
    if not re.search(r"P-03[^\n]*OPEN", block) or not re.search(r"P-07\+[^\n]*OPEN", block):
        fails.append("P-03 / P-07+ not stated as OPEN")
    status = re.search(r"^### 状态\n+(.+)$", block, re.M)
    if not status or not ("完成" in status.group(1) or "PARTIAL" in status.group(1)):
        fails.append("status line states neither completion nor PARTIAL")
    return fails


def final_verdict(text):
    """The LAST line of FINAL_VERDICT.txt that starts with `FINAL VERDICT:`, stripped; else None."""
    hits = [l.strip() for l in text.splitlines() if l.strip().startswith("FINAL VERDICT:")]
    return hits[-1] if hits else None


if "--selftest" in sys.argv:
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
    # semantic gate controls: a well-formed synthetic block passes; each defect is rejected
    fake_audit = "".join(f"'SingularityLab.X.{h}' depends on axioms: [propext]\n" for h in HEADLINE)
    good_block = "\n".join([
        "### 状态", "", "合同口径内完成（synthetic）。", "",
        "### 唯一科学目标", "", "C² LorentzSpacetimeC2 共同局部 C¹ 相流、Jacobi 场的真实变分实现；合同 SHA "
        + CONTRACT_SHA[:16] + "。", "",
        "### 一般结果", "", " ".join(f"`{h}`" for h in HEADLINE), "",
        "### 控制", "", "two charts", "",
        "### C1 链", "", "11 条，提交 abc1234。", "",
        "### 未闭", "", "P-03 OPEN；P-07+ OPEN。"])
    sem_cases = [
        ("well-formed block", good_block, True),
        ("missing markers", None, False),
        ("stale SG-16 marker", good_block + "\nANEC", False),
        ("stale SG-17 C1 commit", good_block + "\nd7c2e1c", False),
        ("wrong expected count", good_block.replace("11 条", "10 条"), False),
        ("stale SG-18 over-claim", good_block + "\n科学目标全部 Lean 证明", False),
        ("stale SG-18 C1 commit", good_block + "\n195ef99", False),
        ("stale SG-19 C1 commit", good_block + "\n74730dd", False),
        ("stale SG-21 C1 commit", good_block + "\na3eb00d", False),
        ("over-claim whole-I variation", good_block + "\n全区间变分已证", False),
        ("missing section", good_block.replace("### 控制", "### Controls"), False),
        ("headline not named", good_block.replace("`control_velocity`", "control velocity"), False),
        ("P-07+ not open", good_block.replace("P-07+ OPEN", "P-07+ CLOSED"), False),
        ("no status claim", good_block.replace("合同口径内完成", "状态未写"), False),
    ]
    for name, blk, want in sem_cases:
        got = not semantic_gate(blk, fake_audit, 11, "abc1234")
        ok_ = got == want
        bad += 0 if ok_ else 1
        print(f"semantic gate: {name:24s} expected_pass={want!s:5s} got_pass={got!s:5s} {'OK' if ok_ else 'FAILED'}")
    print("PACKAGER SELFTEST: " + ("PASS" if bad == 0 and gate else "FAIL"))
    sys.exit(0 if bad == 0 and gate else 1)

D, V, N, TAG, ZIP = sys.argv[1:6]
ROOT = "SingularityLab_SG21"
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

# every script that the verification run actually invokes must be shipped
REQUIRED = [
    'scripts/sg21_verify.sh', 'scripts/sg08r_harness.sh', 'scripts/sg08r_integrity.py',
    'scripts/sg08r_lock_controls.sh', 'scripts/sg21_identity.py', 'scripts/sg21_review_diffs.sh',
    'scripts/sg21_package.py', 'scripts/sg21_outer.py', 'scripts/gen_types_appendix_sg21.py',
    'scripts/sg21_autosave.py', 'scripts/sg21_run_logged.sh', 'scripts/sg21_omitted_logs.py',
    'scripts/sg20_autosave.py', 'scripts/sg02_closure.py', 'scripts/lean_source_scan.py',
    'scripts/sg21_gen_audit.py',
    'audit/SG21Audit.lean', 'audit/SG21Expected.lean',
    'audit/SG21ImportControl.lean', 'audit/SG21ImportNegative.lean',
    'audit/SG20Audit.lean', 'audit/SG20Expected.lean',
    'audit/SG20ImportControl.lean', 'audit/SG20ImportNegative.lean',
    'SingularityLab/Geometry/SG21Spec.lean',
    'notes/SG_21_TYPES.md', 'notes/SG_21_REVIEW_PACKET.md', 'notes/SG21_DIGEST.md',
    'notes/SG21_C1.md', 'notes/SG21_AUTOSAVE.md', 'notes/GAP_LEDGER.md', 'notes/CONCEPT_INDEX.csv',
    'logs/sg20_run2/audit.log', 'logs/sg19_run1/audit.log', f'logs/{TAG}.console.log',
]
PATHS = ['lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'SingularityLab.lean', 'SingularityLab',
         'audit', 'scripts', 'CLAUDE.md', 'notes', 'history',
         f'logs/{TAG}', f'logs/{TAG}.integrity.json', f'logs/{TAG}.console.log', 'logs/sg21_dev',
         'logs/sg20_run2', 'logs/sg20_run2.integrity.json',
         'logs/sg19_run1', 'logs/sg19_run1.integrity.json',
         'review/SG21_SOURCE_DIFF.patch', 'review/SG21_DOCS_DIFF.patch', 'review/SG21_DIFF_STAT.txt',
         'review/SG21_GIT_LOG.txt', 'review/SG21_DIFF_REPLAY_CHECK.txt', 'review/SG21_DOCS_REPLAY_CHECK.txt',
         'review/SG21_REPLAY_PATHS.txt', 'review/SG21_SOURCE_BASE.tar', 'review/SG21_DOCS_BASE.tar',
         'review/SG21_LOCK_CONTROLS.txt', 'review/SG21_OMITTED_LOGS.tsv',
         'review/SG21_MATHLIB_DIRTY_READONLY.txt', 'review/SG21_PACKAGER_SELFTEST.txt']
_logs = git("ls-tree", "--name-only", f"{D}:logs").splitlines()
SG21_RUNS = sorted(n for n in _logs if re.fullmatch(r'sg21_run\d+', n))
for n in SG21_RUNS:
    PATHS.append(f'logs/{n}')
    if f'{n}.integrity.json' in _logs: PATHS.append(f'logs/{n}.integrity.json')
    if f'{n}.console.log' in _logs: PATHS.append(f'logs/{n}.console.log')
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
reg_pass_head = _line(_audit, "SG-REG-INPUT PASS:").split(":")[1].split(" over")[0].strip()
id_nonroot = _line(_ident, "## non-root modules byte identical")
id_counts = _line(_ident, "## public constants by module ownership").split(": ", 1)[1]
id_changed = _line(_ident, "## common constants with changed printed type")
id_absent = _line(_ident, "## constants of the sg20 audit absent from the sg21 audit")
id_verdict = _line(_ident, "IDENTITY VERDICT:").split(": ", 1)[1]
n_elab = _integ.get("elaboration_rows"); n_cmd = _integ.get("command_rows"); n_closure = _integ.get("closure_modules")
struct_verdict = _integ.get("verdict")
if id_verdict != "PASS": sys.exit("run identity verdict is not PASS")
n_expected = len(re.findall(r"^(?:noncomputable )?example", blobs["audit/SG21Expected.lean"].decode(), re.M))
c1_commit = git("log", "--diff-filter=A", "--format=%h", D, "--",
                "SingularityLab/Geometry/SG21Spec.lean").split()[-1]
block = science_block(blobs["notes/SG_21_REVIEW_PACKET.md"].decode())
fails = semantic_gate(block, _audit, n_expected, c1_commit)
if fails:
    sys.exit("SEMANTIC GATE FAIL (science block of notes/SG_21_REVIEW_PACKET.md):\n  " + "\n  ".join(fails))
now = datetime.datetime.now().astimezone()
tstamp = now.isoformat(timespec='seconds')
ndate = now.date().isoformat()
notes_n = sum(1 for f in files if f.startswith('notes/'))
hist_n = sum(1 for f in files if f.startswith('history/'))
readme = f'''# SingularityLab SG-21 封存 core

- 打包时间：{tstamp}（实际日期 {ndate}）。
- 来源：本地 Git 仓库 `/home/disk/lean-work/Prove2Me-SingularityLab`，分支 `singularity-lab`（无 remote；未 push、未上传、未建 Proposal、未 Submit/Confirm）。
- **验证源码点 V**：`{V}`（有效运行 `logs/{TAG}/`，`RUN_INFO.txt` 记 `git_head={run_head}`；`FINAL_VERDICT.txt` = `{verdict}`）。
- **文档冻结点 N**：`{N}`；**交付 head D**：`{D}`（ZIP 注释亦为此 hash；review-only）。D 与 V 的代码/脚本/配置/审计/CLAUDE 路径逐字相同，D 与 N 的 notes/history 逐字相同（打包器强制检查）。
- 基线：已审 SG-20 交付 D2 `be98f276f74ad2124134c6ec64f6b5778232b936`（其 C1 / M / V2 / 有效 run `sg20_run2` / N2 不动）；SG-20 post-seal 后继 `ed922a9`（封存记录，保留未 reset，与 D2 只差 notes/history）。身份比较用 `logs/sg20_run2/audit.log` 与 `logs/sg19_run1/audit.log`，均随包。
- 本 README 与 `SHA256SUMS` 为打包时生成，不在仓库提交中；包内其余 {len(files)} 个文件逐字取自 D 的 Git blob；**notes/ 全部 {notes_n} 个文件与 history/ 全部 {hist_n} 个文件**均随包。
- **唯一有效清单**：包根 `SHA256SUMS`，恰好列出包内除它自身以外的全部文件（在包根执行 `sha256sum -c SHA256SUMS`）。
- 本 README 不复述打包后才产生的哈希：core、外层包、receipt、FINAL_HANDOFF 的 SHA256 与字节数以外层 receipt 与外层 `SHA256SUMS` 为准。
- 审阅状态：提交方自审，待外部复核（未经独立内核复验或隔离重建；增量构建，未清缓存）。
- 本节以下“科学内容”逐字取自 D 中 `notes/SG_21_REVIEW_PACKET.md` 的 SG21-SCIENCE 块，并通过打包器语义闸（{len(SECTIONS)} 个必需小节、{len(HEADLINE)} 个头条定理名均为本次运行审计中的真实声明、期待目标 {n_expected} 条 = `audit/SG21Expected.lean`、C1 提交 `{c1_commit}`、合同 SHA256 `{CONTRACT_SHA}`、P-03/P-07+ OPEN、无 SG-16 … SG-20 陈旧标记）。语义闸不代替人工逐段对照。

## 运行实测计数（打包器从运行日志读取，不是预设）

- `{audit_pass}`
- `{dep_pass_head}`
- 正则性输入审计：{reg_pass_head}
- 身份（运行内 `logs/{TAG}/identity.log`）：`{id_nonroot}`；`{id_counts}`；`{id_changed}`；`{id_absent}`；`IDENTITY VERDICT` = `{id_verdict}`。
- 结构检查：{n_elab} 条唯一 elaboration、{n_cmd} 条命令行、{n_closure} 个闭包模块；结构结论 `{struct_verdict}`。

## 科学内容（SG21-SCIENCE 块原文）

{block}

## 建议阅读顺序

1. `notes/SG_21_REVIEW_PACKET.md`（合同逐项映射、依赖分层、证据边界）、`notes/SG21_DIGEST.md`（合同行号索引）、`notes/SG21_C1.md`（C1 记录）、`SingularityLab/Geometry/SG21Spec.lean`（C1 目标原件）、`notes/SG21_AUTOSAVE.md`（自动保存回读回执表）。
2. `logs/{TAG}/`（本轮有效运行）与 `logs/{TAG}.integrity.json`；D 中全部 SG-21 运行 {SG21_RUNS}；`logs/sg21_dev/`（开发日志，含全部失败/被取代的构建日志与身份预检）。
3. `review/SG21_SOURCE_DIFF.patch`（BASE→V）、`review/SG21_DOCS_DIFF.patch`（BASE→N）、`review/SG21_SOURCE_BASE.tar`/`SG21_DOCS_BASE.tar`（BASE 全部字节，可独立重放）、`review/SG21_DIFF_STAT.txt`、两份重放检查、`review/SG21_LOCK_CONTROLS.txt`、`review/SG21_MATHLIB_DIRTY_READONLY.txt`、`review/SG21_PACKAGER_SELFTEST.txt`、`review/SG21_GIT_LOG.txt`、`review/SG21_OMITTED_LOGS.tsv`（未随包旧日志精确清单）。
4. `notes/SG_21_TYPES.md`、`notes/GAP_LEDGER.md`、`notes/CONCEPT_INDEX.csv`、`notes/SG_HANDOFF.md`、`notes/SG_PROGRESS.md`、`notes/CROSS_PROJECT_LOG.md`；审计生成器 `scripts/sg21_gen_audit.py`。

## 复现

在锁定工具链与 `lake-manifest.json` 所锁 Mathlib 的已构建缓存下，于仓库根执行 `scripts/sg21_verify.sh <新 run 标签>`（增量构建，不清缓存；项目锁被占则非零退出；运行内含身份检查）；
`python3 -I scripts/gen_types_appendix_sg21.py logs/<新标签>/audit.log > notes/SG_21_TYPES.md`；
`bash scripts/sg21_review_diffs.sh <V> <N> <N>`；`bash scripts/sg08r_lock_controls.sh <输出文件>`；
`python3 -I scripts/sg21_package.py <D> <V> <N> <标签> <core zip>`，随后 `python3 -I scripts/sg21_outer.py <core zip> <V> <N> <D> <标签> <输出目录> <外层 zip>`。

## 随包 / 未随包

- 随包运行：D 中全部 SG-21 运行目录 {SG21_RUNS}（各带结构报告与**本轮 console 原件** `logs/<run>.console.log`）；运行实际读取的身份基线 `logs/sg20_run2/`、`logs/sg19_run1/`（整目录）。
- 未随包：其余更早运行与开发日志——**精确清单**见 `review/SG21_OMITTED_LOGS.tsv`（逐文件：D 中路径、SHA256、字节数，以及是否以相同字节存在于前包 SG-20 core r2 `21420cd34812f435a93779c61e934b83011017a661e97946ee1d48ad38b0a8de` / SG-19 core `d9da91ef3f3f928f17029f65c73e59ec49ac1b6e127f7d1deae1a550990e1fd1` 的成员中；不在前包者仅以本仓库 D 的 Git 路径定位——Git-only 指针不代表原字节已附或已独立核验）。本 core 不包含、也不核验这些未附文件。
- 另未随包：任务包 `/home/disk/lean-work/SingularityLab-SG21-Review-and-SG21-20261104/`（用户侧文件）；`.lake/`（构建缓存、Mathlib）、`release/`、`scratch/`（未跟踪；公理读回探针的输出日志在 `logs/sg21_dev/`）。
'''
rfails = [m for m in STALE if m in readme]
if rfails: sys.exit(f"SEMANTIC GATE FAIL: stale markers in the assembled README: {rfails}")
out = {f"{ROOT}/{f}": b for f, b in blobs.items()}
out[f"{ROOT}/DELIVERY_README_SG21.md"] = readme.encode()
sums = "".join(f"{hashlib.sha256(b).hexdigest()}  ./{n[len(ROOT) + 1:]}\n" for n, b in sorted(out.items()))
out[f"{ROOT}/SHA256SUMS"] = sums.encode()
with zipfile.ZipFile(ZIP, "x", zipfile.ZIP_DEFLATED) as z:
    for n in sorted(out):
        z.writestr(zipfile.ZipInfo(n, date_time=now.timetuple()[:6]), out[n], compress_type=zipfile.ZIP_DEFLATED)
    z.comment = D.encode()
ok = True
with zipfile.ZipFile(ZIP) as z:
    if z.testzip() is not None: ok = False; print("core CRC failure")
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
print(f"semantic_gate=PASS sections={len(SECTIONS)} headline={len(HEADLINE)} expected_types={n_expected} c1={c1_commit}")
print(f"members={len(names)} listed={len(listed)} delivery={D} docfreeze={N} verified={V} verdict={verdict}")
print(f"core_zip={os.path.abspath(ZIP)}")
print(f"core_sha256={zsha} core_bytes={os.path.getsize(ZIP)}")
print("CORE PACKAGE CHECK: " + ("PASS" if ok else "FAIL"))
sys.exit(0 if ok else 1)
