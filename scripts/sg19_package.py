#!/usr/bin/env python3
"""Build the SG-19 sealed core ZIP (source/log/review archive) from the delivery commit.

Usage (repo root, clean worktree, HEAD = delivery commit D):
  python3 -I scripts/sg19_package.py <delivery-commit D> <verified-commit V> <doc-freeze-commit N> <run-tag> <core-zip>
  python3 -I scripts/sg19_package.py --selftest

Derived from the frozen scripts/sg18_package.py (which stays unchanged); same design as SG-18:
the frozen SG-17 packager and outer tool carried **hard-coded scientific prose** from SG-16 (ANEC /
half-line / q₃ / controlQ) into SG-17 deliverables; hash/CRC checks could not detect it.  This
packager therefore contains **no scientific prose of its own**:
  * the scientific part of DELIVERY_README_SG19.md is copied verbatim from the block between
    `<!-- SG19-SCIENCE:BEGIN -->` and `<!-- SG19-SCIENCE:END -->` of `notes/SG_19_REVIEW_PACKET.md`
    at D (written at N from the current SG-19 contract and digest);
  * a **semantic gate** (`semantic_gate`, also used by scripts/sg19_outer.py) refuses the package
    unless that block has the required sections (goal / general results / controls / C1 chain /
    open items / status), names every headline SG-19 theorem that actually occurs in the run's
    `#print axioms` output, states the real number of expected targets of `audit/SG19Expected.lean`
    and the real C1 commit (first commit of SingularityLab/Geometry/SG19Spec.lean), cites the SG-19
    contract hash, keeps P-03 and P-07+ OPEN, and contains none of the stale SG-16/SG-17/SG-18
    markers.  Byte checks remain as before and are not a substitute.
Carried over unchanged: every script the run calls is shipped; code/script/config paths of D are
byte-identical to V; notes/history of D equal N; ZIP comment = D; manifest lists every member
except itself; the receipt and the FINAL_HANDOFF are written afterwards by scripts/sg19_outer.py.
Exit status 1 on any failure.
"""
import datetime, hashlib, os, re, subprocess, sys, zipfile, json

CONTRACT_SHA = "093c18d4c6ad17eef8d208753d10a90948e748a285deeae9a630d7211feb9c63"
BEGIN, END = "<!-- SG19-SCIENCE:BEGIN -->", "<!-- SG19-SCIENCE:END -->"
SECTIONS = ["### 状态", "### 唯一科学目标", "### 一般结果", "### 控制", "### C1 链", "### 未闭"]
HEADLINE = ["metric_germ", "Γ_transition", "geodesic_transition", "riem_transition",
            "ricci_transition", "hasDerivAt_chart", "vel_eq_iff_deriv", "gA_vel_chart",
            "gA_vel_const", "exists_spacetimeGeodesic", "exists_maximal_spacetimeGeodesic",
            "toC2_bridge", "g_velocity", "Γ_pullback_e0_ne_zero", "control_atlas", "control_metric",
            "control_curve", "control_maximal", "control_chartBoundary",
            "gamma_isSpacetimeGeodesic", "eMinus_coord_maximal", "maximal_eq_gamma"]
STALE = ["ANEC", "q₃", "controlQ", "07eee86", "37→42", "AverageIntegral", "plateau3",
         "PlaneWaveIntegral", "NullHalf", "d7c2e1c", "47 条期待类型", "q₀", "195ef99",
         "51 条期待类型", "科学目标全部 Lean 证明"]
ANCHORS = ["C²", "LorentzSpacetimeC2", "跨图", "最大", "P-03", "P-07+", "OPEN",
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
        "### 唯一科学目标", "", "C² LorentzSpacetimeC2 跨图测地线局部存在、唯一与最大延拓；合同 SHA "
        + CONTRACT_SHA[:16] + "。", "",
        "### 一般结果", "", " ".join(f"`{h}`" for h in HEADLINE), "",
        "### 控制", "", "two charts", "",
        "### C1 链", "", "16 条，提交 abc1234。", "",
        "### 未闭", "", "P-03 OPEN；P-07+ OPEN。"])
    sem_cases = [
        ("well-formed block", good_block, True),
        ("missing markers", None, False),
        ("stale SG-16 marker", good_block + "\nANEC", False),
        ("stale SG-17 C1 commit", good_block + "\nd7c2e1c", False),
        ("wrong expected count", good_block.replace("16 条", "15 条"), False),
        ("stale SG-18 over-claim", good_block + "\n科学目标全部 Lean 证明", False),
        ("stale SG-18 C1 commit", good_block + "\n195ef99", False),
        ("missing section", good_block.replace("### 控制", "### Controls"), False),
        ("headline not named", good_block.replace("`control_curve`", "control curve"), False),
        ("P-07+ not open", good_block.replace("P-07+ OPEN", "P-07+ CLOSED"), False),
        ("no status claim", good_block.replace("合同口径内完成", "状态未写"), False),
    ]
    for name, blk, want in sem_cases:
        got = not semantic_gate(blk, fake_audit, 16, "abc1234")
        ok_ = got == want
        bad += 0 if ok_ else 1
        print(f"semantic gate: {name:24s} expected_pass={want!s:5s} got_pass={got!s:5s} {'OK' if ok_ else 'FAILED'}")
    print("PACKAGER SELFTEST: " + ("PASS" if bad == 0 and gate else "FAIL"))
    sys.exit(0 if bad == 0 and gate else 1)

D, V, N, TAG, ZIP = sys.argv[1:6]
ROOT = "SingularityLab_SG19"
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
    'scripts/sg19_verify.sh', 'scripts/sg08r_harness.sh', 'scripts/sg08r_integrity.py',
    'scripts/sg08r_lock_controls.sh', 'scripts/sg19_identity.py', 'scripts/sg19_review_diffs.sh',
    'scripts/sg19_package.py', 'scripts/sg19_outer.py', 'scripts/gen_types_appendix_sg19.py',
    'scripts/sg19_autosave.py', 'scripts/sg18_autosave.py', 'scripts/sg02_closure.py',
    'scripts/lean_source_scan.py',
    'audit/SG19Audit.lean', 'audit/SG19Expected.lean',
    'audit/SG19ImportControl.lean', 'audit/SG19ImportNegative.lean',
    'audit/SG18Audit.lean', 'audit/SG18Expected.lean',
    'audit/SG18ImportControl.lean', 'audit/SG18ImportNegative.lean',
    'SingularityLab/Geometry/SG19Spec.lean',
    'notes/SG_19_TYPES.md', 'notes/SG_19_REVIEW_PACKET.md', 'notes/SG19_DIGEST.md',
    'notes/SG19_C1.md', 'notes/GAP_LEDGER.md', 'notes/CONCEPT_INDEX.csv',
    'logs/sg18_run2/audit.log', 'logs/sg17_run1/audit.log',
]
PATHS = ['lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'SingularityLab.lean', 'SingularityLab',
         'audit', 'scripts', 'CLAUDE.md', 'notes', 'history',
         f'logs/{TAG}', f'logs/{TAG}.integrity.json', 'logs/sg19_dev',
         'logs/sg18_run2', 'logs/sg18_run2.integrity.json',
         'logs/sg17_run1', 'logs/sg17_run1.integrity.json',
         'scratch/sg19',
         'review/SG19_SOURCE_DIFF.patch', 'review/SG19_DOCS_DIFF.patch', 'review/SG19_DIFF_STAT.txt',
         'review/SG19_GIT_LOG.txt', 'review/SG19_DIFF_REPLAY_CHECK.txt', 'review/SG19_DOCS_REPLAY_CHECK.txt',
         'review/SG19_REPLAY_PATHS.txt', 'review/SG19_SOURCE_BASE.tar', 'review/SG19_DOCS_BASE.tar',
         'review/SG19_LOCK_CONTROLS.txt',
         'review/SG19_MATHLIB_DIRTY_READONLY.txt', 'review/SG19_PACKAGER_SELFTEST.txt']
_logs = git("ls-tree", "--name-only", f"{D}:logs").splitlines()
SG19_RUNS = sorted(n for n in _logs if re.fullmatch(r'sg19_run\d+', n))
for n in SG19_RUNS:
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
reg_pass_head = _line(_audit, "SG-REG-INPUT PASS:").split(":")[1].split(" over")[0].strip()
id_nonroot = _line(_ident, "## non-root modules byte identical")
id_counts = _line(_ident, "## public constants by module ownership").split(": ", 1)[1]
id_changed = _line(_ident, "## common constants with changed printed type")
id_absent = _line(_ident, "## constants of the sg18 audit absent from the sg19 audit")
id_verdict = _line(_ident, "IDENTITY VERDICT:").split(": ", 1)[1]
n_elab = _integ.get("elaboration_rows"); n_cmd = _integ.get("command_rows"); n_closure = _integ.get("closure_modules")
struct_verdict = _integ.get("verdict")
if id_verdict != "PASS": sys.exit("run identity verdict is not PASS")
n_expected = len(re.findall(r"^(?:noncomputable )?example", blobs["audit/SG19Expected.lean"].decode(), re.M))
c1_commit = git("log", "--diff-filter=A", "--format=%h", D, "--",
                "SingularityLab/Geometry/SG19Spec.lean").split()[-1]
block = science_block(blobs["notes/SG_19_REVIEW_PACKET.md"].decode())
fails = semantic_gate(block, _audit, n_expected, c1_commit)
if fails:
    sys.exit("SEMANTIC GATE FAIL (science block of notes/SG_19_REVIEW_PACKET.md):\n  " + "\n  ".join(fails))
now = datetime.datetime.now().astimezone()
tstamp = now.isoformat(timespec='seconds')
ndate = now.date().isoformat()
notes_n = sum(1 for f in files if f.startswith('notes/'))
hist_n = sum(1 for f in files if f.startswith('history/'))
readme = f'''# SingularityLab SG-19 封存 core

- 打包时间：{tstamp}（实际日期 {ndate}）。
- 来源：本地 Git 仓库 `/home/disk/lean-work/Prove2Me-SingularityLab`，分支 `singularity-lab`（无 remote；未 push、未上传、未建 Proposal、未 Submit/Confirm）。
- **验证源码点 V**：`{V}`（有效运行 `logs/{TAG}/`，`RUN_INFO.txt` 记 `git_head={run_head}`；`FINAL_VERDICT.txt` = `{verdict}`）。
- **文档冻结点 N**：`{N}`；**交付 head D**：`{D}`（ZIP 注释亦为此 hash；review-only）。D 与 V 的代码/脚本/配置/审计/CLAUDE 路径逐字相同，D 与 N 的 notes/history 逐字相同（打包器强制检查）。
- 基线：已验收 SG-18 交付 D `c0fc2937b0621ac845b6c1057868c24e0c2efb2c`（其 V `e55474e` / 有效 run `sg18_run2` / N `1978137` 不动；`sg18_run1` 中断历史保留）；SG-18 post-seal 后继 `c059a1d`（封存记录，保留未 reset）。身份比较用 `logs/sg18_run2/audit.log` 与 `logs/sg17_run1/audit.log`，均随包。
- 本 README 与 `SHA256SUMS` 为打包时生成，不在仓库提交中；包内其余 {len(files)} 个文件逐字取自 D 的 Git blob；**notes/ 全部 {notes_n} 个文件与 history/ 全部 {hist_n} 个文件**均随包。
- **唯一有效清单**：包根 `SHA256SUMS`，恰好列出包内除它自身以外的全部文件（在包根执行 `sha256sum -c SHA256SUMS`）。
- 本 README 不复述打包后才产生的哈希：core、外层包、receipt、FINAL_HANDOFF 的 SHA256 与字节数以外层 receipt 与外层 `SHA256SUMS` 为准。
- 审阅状态：提交方自审，待外部复核（未经独立内核复验或隔离重建；增量构建，未清缓存）。
- 本节以下“科学内容”逐字取自 D 中 `notes/SG_19_REVIEW_PACKET.md` 的 SG19-SCIENCE 块，并通过打包器语义闸（{len(SECTIONS)} 个必需小节、{len(HEADLINE)} 个头条定理名均为本次运行审计中的真实声明、期待目标 {n_expected} 条 = `audit/SG19Expected.lean`、C1 提交 `{c1_commit}`、合同 SHA256 `{CONTRACT_SHA}`、P-03/P-07+ OPEN、无 SG-16/SG-17/SG-18 陈旧标记）。语义闸不代替人工逐段对照。

## 运行实测计数（打包器从运行日志读取，不是预设）

- `{audit_pass}`
- `{dep_pass_head}`
- 正则性输入审计：{reg_pass_head}
- 身份（运行内 `logs/{TAG}/identity.log`）：`{id_nonroot}`；`{id_counts}`；`{id_changed}`；`{id_absent}`；`IDENTITY VERDICT` = `{id_verdict}`。
- 结构检查：{n_elab} 条唯一 elaboration、{n_cmd} 条命令行、{n_closure} 个闭包模块；结构结论 `{struct_verdict}`。

## 科学内容（SG19-SCIENCE 块原文）

{block}

## 建议阅读顺序

1. `notes/SG_19_REVIEW_PACKET.md`（合同逐项映射、依赖分层、证据边界）、`notes/SG19_DIGEST.md`（合同行号索引）、`notes/SG19_C1.md`（C1 记录）、`SingularityLab/Geometry/SG19Spec.lean`（C1 目标原件）。
2. `logs/{TAG}/`（本轮有效运行）与 `logs/{TAG}.integrity.json`；D 中全部 SG-19 运行 {SG19_RUNS}；`logs/sg19_dev/`（开发日志，含失败草稿与身份预检）。
3. `review/SG19_SOURCE_DIFF.patch`（BASE→V）、`review/SG19_DOCS_DIFF.patch`（BASE→N）、`review/SG19_SOURCE_BASE.tar`/`SG19_DOCS_BASE.tar`（BASE 全部字节，可独立重放）、`review/SG19_DIFF_STAT.txt`、两份重放检查、`review/SG19_LOCK_CONTROLS.txt`、`review/SG19_MATHLIB_DIRTY_READONLY.txt`、`review/SG19_PACKAGER_SELFTEST.txt`、`review/SG19_GIT_LOG.txt`。
4. `notes/SG_19_TYPES.md`、`notes/GAP_LEDGER.md`、`notes/CONCEPT_INDEX.csv`、`notes/SG_HANDOFF.md`、`notes/SG_PROGRESS.md`、`notes/CROSS_PROJECT_LOG.md`；`scratch/sg19/`（API 探针、C1 公理读回、审计生成器 `gen/`）。

## 复现

在锁定工具链与 `lake-manifest.json` 所锁 Mathlib 的已构建缓存下，于仓库根执行 `scripts/sg19_verify.sh <新 run 标签>`（增量构建，不清缓存；项目锁被占则非零退出；运行内含身份检查）；
`python3 -I scripts/gen_types_appendix_sg19.py logs/<新标签>/audit.log > notes/SG_19_TYPES.md`；
`bash scripts/sg19_review_diffs.sh <V> <N> <N>`；`bash scripts/sg08r_lock_controls.sh <输出文件>`；
`python3 -I scripts/sg19_package.py <D> <V> <N> <标签> <core zip>`，随后 `python3 -I scripts/sg19_outer.py <core zip> <V> <N> <D> <标签> <输出目录> <外层 zip>`。

## 随包 / 未随包

- 随包运行：D 中全部 SG-19 运行目录 {SG19_RUNS}（各带结构报告）；运行实际读取的身份基线 `logs/sg18_run2/`、`logs/sg17_run1/`（整目录）。
- 未随包：更早运行日志（在仓库中）；任务包 `/home/disk/lean-work/SingularityLab-SG18-Review-and-SG19-20261103/`（用户侧文件）；`.lake/`（构建缓存、Mathlib）、`release/`、`scratch/` 中除 `scratch/sg19/` 以外部分。
'''
rfails = [m for m in STALE if m in readme]
if rfails: sys.exit(f"SEMANTIC GATE FAIL: stale markers in the assembled README: {rfails}")
out = {f"{ROOT}/{f}": b for f, b in blobs.items()}
out[f"{ROOT}/DELIVERY_README_SG19.md"] = readme.encode()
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
