#!/usr/bin/env python3
"""Build the SG-30 sealed core ZIP (source/log/review archive) from the delivery commit SG30_D.

Usage (repo root, clean worktree, HEAD = delivery commit D):
  python3 -I scripts/sg30_package.py <delivery-commit D> <verified-commit V> <doc-freeze-commit N> <run-tag> <core-zip>
  python3 -I scripts/sg30_package.py --selftest

New file, derived from the frozen scripts/sg29r_package.py (which stays unchanged); same design: no scientific
prose of its own (the science part of DELIVERY_README_SG30.md is the block between
`<!-- SG30-SCIENCE:BEGIN -->` and `<!-- SG30-SCIENCE:END -->` of `notes/SG_30_REVIEW_PACKET.md` at D, checked
by a semantic gate), self-containment of every run input, code/scripts of D byte-identical to V, notes/history
of D equal to N, ZIP comment = D, member paths from scripts/sg30_paths.py, omitted-logs table set-equal to the
not-shipped tracked logs, explicit V recorded by the run and HEAD == V at start and end.
Exit status 1 on any failure.
"""
import datetime, hashlib, os, re, subprocess, sys, zipfile, json

CONTRACT_SHA = "30e666e823d3c185911f50cf0eefb2ffa9bc89d38cfebed441ca4a705fd8ff06"  # task SG30_CONTRACT.md
BEGIN, END = "<!-- SG30-SCIENCE:BEGIN -->", "<!-- SG30-SCIENCE:END -->"
SECTIONS = ["### 状态", "### 唯一科学目标", "### 一般结果", "### 控制", "### C1 链", "### 未闭"]
HEADLINE = ["pw3Props", "familyStayIn", "conjugateScaleProps", "unitTLConjugateLongerIn",
            "nullConjugateLongerIn", "causalConjugateLongerIn", "maximalCausalNoInteriorConjugate",
            "spliceNoInteriorConjugate", "mainRoot30", "controlPWTimelike30", "controlPWNull30",
            "controlPWNonUnit30", "controlPWEndpoint30", "controlSHTLNoConj30", "controlSHNullNoConj30",
            "controlTwoChartNoConj30"]
STALE = ["ANEC", "q₃", "controlQ", "07eee86", "37→42", "AverageIntegral", "plateau3",
         "PlaneWaveIntegral", "NullHalf", "d7c2e1c", "47 条期待类型", "q₀", "195ef99",
         "51 条期待类型", "科学目标全部 Lean 证明", "74730dd", "16 条期待类型", "a3eb00d",
         "18 条期待类型", "全区间变分已证", "C2HP 已闭", "ad7a91d", "11 条期待类型",
         "指数映射已证", "无界 I 已证", "最大联合流域已证", "d1e2f43", "5 条期待类型",
         "共轭点非极大已证", "null 非极大已证", "完整 C²HP 已闭", "分段场已证",
         "bc5d02c", "7 条期待类型", "全局 C¹ 已证", "全局C¹已证", "平滑化已证", "63a9a48",
         "null 共轭非极大已证", "null 共轭非极大性已证", "因果关系已证", "聚焦已证", "三触发已证",
         "e526409", "12 条期待类型", "测地凸已证", "全局逆已证", "全球 inverse 已证",
         "a687b00", "全局 Chron 已证", "全局因果已证", "小球凸已证", "Lipschitz a.e. 已证", "push-up 已证",
         "唯一最大曲线已证", "全局极大已证", "完整 HP 已闭",
         "c9a174a", "e481f9f", "4fd920b", "8 条期待类型",
         "SG29R 已被外部复核", "SG30 已被外部复核", "不完备已证", "末端共轭已排除", "SG31",
         "无共轭推出最大", "完整 pregeodesic 已证"]
ANCHORS = ["C²", "LorentzSpacetimeC2", "LengthMaxIn", "IsConjugateAlong", "t₁ < b", "corrSlice",
           "Cpw", "gamT2", "Rm", "Rp", "null", "P-03", "P-07+", "OPEN", "SG29R", CONTRACT_SHA[:16]]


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
        "### 唯一科学目标", "", "C² LorentzSpacetimeC2：LengthMaxIn ⇒ 无 IsConjugateAlong（t₁ < b），corrSlice、null、Cpw、gamT2、Rm/Rp、SG29R；合同 SHA "
        + CONTRACT_SHA[:16] + "。", "",
        "### 一般结果", "", " ".join(f"`{h}`" for h in HEADLINE), "",
        "### 控制", "", "two charts", "",
        "### C1 链", "", "5 条，提交 abc1234。", "",
        "### 未闭", "", "P-03 OPEN；P-07+ OPEN。"])
    sem_cases = [
        ("well-formed block", good_block, True),
        ("missing markers", None, False),
        ("stale SG-16 marker", good_block + "\nANEC", False),
        ("stale SG-17 C1 commit", good_block + "\nd7c2e1c", False),
        ("wrong expected count", good_block.replace("5 条", "4 条"), False),
        ("stale SG-18 over-claim", good_block + "\n科学目标全部 Lean 证明", False),
        ("stale SG-18 C1 commit", good_block + "\n195ef99", False),
        ("stale SG-19 C1 commit", good_block + "\n74730dd", False),
        ("stale SG-20 C1 commit", good_block + "\na3eb00d", False),
        ("stale SG-21 C1 commit", good_block + "\nad7a91d", False),
        ("over-claim conjugate non-maximality", good_block + "\n共轭点非极大已证", False),
        ("stale SG-22 C1 commit", good_block + "\nd1e2f43", False),
        ("over-claim whole-I variation", good_block + "\n全区间变分已证", False),
        ("stale SG-23 C1 commit", good_block + "\nbc5d02c", False),
        ("over-claim global C1", good_block + "\n全局 C¹ 已证", False),
        ("stale SG-24 C1 commit", good_block + "\n63a9a48", False),
        ("over-claim causal relation", good_block + "\n因果关系已证", False),
        ("stale SG-25 C1 commit", good_block + "\ne526409", False),
        ("over-claim convex ball", good_block + "\n测地凸已证", False),
        ("stale SG-26 C1 commit", good_block + "\na687b00", False),
        ("stale SG-27 C1 commit", good_block + "\nc9a174a", False),
        ("over-claim global causality", good_block + "\n全局因果已证", False),
        ("missing section", good_block.replace("### 控制", "### Controls"), False),
        ("headline not named", good_block.replace("`controlTwoChartNoConj30`", "control TwoChart"), False),
        ("missing anchor Rp", good_block.replace("Rm/Rp", "Rm"), False),
        ("P-07+ not open", good_block.replace("P-07+ OPEN", "P-07+ CLOSED"), False),
        ("no status claim", good_block.replace("合同口径内完成", "状态未写"), False),
    ]
    for name, blk, want in sem_cases:
        got = not semantic_gate(blk, fake_audit, 5, "abc1234")
        ok_ = got == want
        bad += 0 if ok_ else 1
        print(f"semantic gate: {name:24s} expected_pass={want!s:5s} got_pass={got!s:5s} {'OK' if ok_ else 'FAILED'}")
    print("PACKAGER SELFTEST: " + ("PASS" if bad == 0 and gate else "FAIL"))
    sys.exit(0 if bad == 0 and gate else 1)

D, V, N, TAG, ZIP = sys.argv[1:6]
ROOT = "SingularityLab_SG30"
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
    'scripts/sg30_verify.sh', 'scripts/sg08r_harness.sh', 'scripts/sg08r_integrity.py',
    'scripts/sg08r_lock_controls.sh', 'scripts/sg30_identity.py', 'scripts/sg30_review_diffs.sh',
    'scripts/sg30_package.py', 'scripts/sg30_outer.py', 'scripts/gen_types_appendix_sg30.py',
    'scripts/sg30_autosave.py', 'scripts/sg30_run_logged.sh', 'scripts/sg30_omitted_logs.py',
    'scripts/sg30_guard.py', 'scripts/sg30_paths.py', 'scripts/sg02_closure.py',
    'scripts/lean_source_scan.py', 'scripts/sg30_gen_audit.py',
    'audit/SG30Audit.lean', 'audit/SG30Expected.lean', 'audit/SG29RAudit.lean', 'audit/SG29RExpected.lean',
    'audit/SG28ImportControl.lean', 'audit/SG28ImportNegative.lean',
    'SingularityLab/Geometry/SG30Spec.lean', 'SingularityLab/Geometry/SG30CtlSpec.lean',
    'SingularityLab/Geometry/SG30Main.lean', 'SingularityLab/Geometry/SG30Roots.lean',
    'notes/SG_HANDOFF.md', 'notes/SG_PROGRESS.md', 'notes/CROSS_PROJECT_LOG.md', 'notes/SG30_DIGEST.md',
    'notes/SG30_C1.md', 'notes/SG30_TODO.md', 'notes/SG30_AUTOSAVE.md', 'notes/GAP_LEDGER.md',
    'notes/CONCEPT_INDEX.csv', 'notes/SG_30_REVIEW_PACKET.md', 'notes/SG_30_TYPES.md',
    'notes/SG30_PREP_REVIEW.md', 'notes/SG29_ERRATA.md', 'notes/SG29R_CLOSEOUT.md',
    'logs/sg29r_run1/audit.log', 'logs/sg29_run3/audit.log', f'logs/{TAG}.console.log',
]
import importlib.util as _ilu
sys.dont_write_bytecode = True
_sp = _ilu.spec_from_file_location("sg30_paths", os.path.join(os.path.dirname(os.path.abspath(__file__)), "sg30_paths.py"))
_paths = _ilu.module_from_spec(_sp); _sp.loader.exec_module(_paths)
_logs = git("ls-tree", "--name-only", f"{D}:logs").splitlines()
PATHS = _paths.shipped_prefixes(TAG, set(_logs))
SG30_RUNS = sorted(n for n in _logs if re.fullmatch(r'sg30_run\d+', n))
PATHS = list(dict.fromkeys(PATHS))
files = [f for f in git("ls-tree", "-r", "--name-only", D, "--", *PATHS).splitlines() if f]
# exact omitted-logs table: every tracked logs/ file of D that is not a member, and nothing else
_tracked_logs = [f for f in git("ls-tree", "-r", "--name-only", D, "--", "logs").splitlines() if f]
_not_shipped = {f for f in _tracked_logs if not _paths.is_member(f, PATHS)}
_tsv = git("show", f"{D}:review/SG30_OMITTED_LOGS.tsv")
_rows = {l.split("\t", 1)[0] for l in _tsv.splitlines() if l and not l.startswith("#") and not l.startswith("path\t")}
_inter = _rows & set(files)
if _inter: sys.exit(f"OMITTED TABLE FAIL: {len(_inter)} listed paths are package members, e.g. {sorted(_inter)[:3]}")
if _rows != _not_shipped:
    sys.exit(f"OMITTED TABLE FAIL: table {len(_rows)} rows != not-shipped tracked logs {len(_not_shipped)} "
             f"(missing {sorted(_not_shipped - _rows)[:3]}, extra {sorted(_rows - _not_shipped)[:3]})")
n_omitted = len(_rows)
for p in PATHS + REQUIRED:
    if not any(f == p or f.startswith(p + "/") for f in files): sys.exit(f"missing in {D}: {p}")
blobs = {f: git("show", f"{D}:{f}", binary=True) for f in files}
# self-containment: every input hashed by the run (sources_pre.sha256) is shipped byte-identically
_pre = blobs[f"logs/{TAG}/sources_pre.sha256"].decode().splitlines()
_selfmiss = []
for _l in _pre:
    _h, _p = _l.split("  ", 1)
    if _p not in blobs or hashlib.sha256(blobs[_p]).hexdigest() != _h:
        _selfmiss.append(_p)
if _selfmiss:
    sys.exit("SELF-CONTAINMENT FAIL: run inputs not shipped byte-identically: " + ", ".join(_selfmiss))
n_selfcontained = len(_pre)
info = blobs[f"logs/{TAG}/RUN_INFO.txt"].decode()
run_head = next(l.split("=", 1)[1] for l in info.splitlines() if l.startswith("git_head="))
if run_head != V: sys.exit(f"run head {run_head} is not the verified commit {V}")
run_v = next((l.split("=", 1)[1] for l in info.splitlines() if l.startswith("verified_commit_V=")), None)
if run_v != V: sys.exit(f"run was not started with the explicit V {V} (RUN_INFO verified_commit_V={run_v})")
if f"head_frozen HEAD == V at start and end ({V})" not in blobs[f"logs/{TAG}/ANNOTATIONS.txt"].decode():
    sys.exit("run annotations do not record HEAD == V at start and end")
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
id_absent = _line(_ident, "## constants of the sg29r audit absent from the sg30 audit")
id_verdict = _line(_ident, "IDENTITY VERDICT:").split(": ", 1)[1]
n_elab = _integ.get("elaboration_rows"); n_cmd = _integ.get("command_rows"); n_closure = _integ.get("closure_modules")
struct_verdict = _integ.get("verdict")
if id_verdict != "PASS": sys.exit("run identity verdict is not PASS")
n_expected = len(re.findall(r"^(?:noncomputable )?example", blobs["audit/SG30Expected.lean"].decode(), re.M))
c1_commit = git("log", "--diff-filter=A", "--format=%h", D, "--",
                "SingularityLab/Geometry/SG30Spec.lean").split()[-1]
block = science_block(blobs["notes/SG_30_REVIEW_PACKET.md"].decode())
fails = semantic_gate(block, _audit, n_expected, c1_commit)
if fails:
    sys.exit("SEMANTIC GATE FAIL (SG30 science block of notes/SG_30_REVIEW_PACKET.md):\n  " + "\n  ".join(fails))
now = datetime.datetime.now().astimezone()
tstamp = now.isoformat(timespec='seconds')
ndate = now.date().isoformat()
notes_n = sum(1 for f in files if f.startswith('notes/'))
hist_n = sum(1 for f in files if f.startswith('history/'))
readme = f'''# SingularityLab SG-30 封存 core

- 打包时间：{tstamp}（实际日期 {ndate}）。
- 来源：本地 Git 仓库 `/home/disk/lean-work/Prove2Me-SingularityLab`，分支 `singularity-lab`（无 remote；未 push、未上传、未建 Proposal、未 Submit/Confirm）。
- **验证源码点 SG30_V**：`{V}`（有效运行 `logs/{TAG}/`，`RUN_INFO.txt` 记 `git_head={run_head}`、`verified_commit_V={run_v}`；运行注记记录开始与结束 HEAD == V；`FINAL_VERDICT.txt` = `{verdict}`）。
- **文档冻结点 SG30_N**：`{N}`；**交付 head SG30_D**：`{D}`（ZIP 注释亦为此 hash；review-only）。D 与 V 的代码/脚本/配置/审计/CLAUDE 路径逐字相同，D 与 N 的 notes/history 逐字相同（打包器强制检查）。
- 基线：已正式封存的 SG29R 交付 R_D `e7ab0d97db2dfe7639d52b3aaf61cfacb7641272`（SG29R 原包 `/home/disk/lean-work/SingularityLab_SG29R_review.zip`，66582795 B，SHA256 `1ab261d4be42b2fa752e16ad2c42ec0f7b2d80c2f743c4efb91b76eecd639636`；本包不嵌套该包）；身份比较用 `logs/sg29r_run1/audit.log` 与 `logs/sg29_run3/audit.log`，均随包（单文件）。
- **自包含**：运行 `sources_pre.sha256` 所列全部 {n_selfcontained} 个输入均以相同字节随包（打包器逐项哈希强制）。
- 本 README 与 `SHA256SUMS` 为打包时生成，不在仓库提交中；包内其余 {len(files)} 个文件逐字取自 D 的 Git blob；**notes/ 全部 {notes_n} 个文件与 history/ 全部 {hist_n} 个文件**均随包。
- **唯一有效清单**：包根 `SHA256SUMS`。
- 本 README 不复述打包后才产生的哈希。
- 审阅状态：提交方自审，待外部复核（未经独立内核复验或隔离重建；增量构建，未清缓存）。
- 本节以下"科学内容"逐字取自 D 中 `notes/SG_30_REVIEW_PACKET.md` 的 SG30-SCIENCE 块，并通过打包器语义闸（{len(SECTIONS)} 个必需小节、{len(HEADLINE)} 个头条定理名均为本次运行审计中的真实声明、期待目标 {n_expected} 条 = `audit/SG30Expected.lean`、C1 提交 `{c1_commit}`、合同 SHA256 `{CONTRACT_SHA}`、P-03/P-07+ OPEN、无陈旧标记）。语义闸不代替人工逐段对照。

## 运行实测计数（打包器从运行日志读取，不是预设）

- `{audit_pass}`
- `{dep_pass_head}`
- 正则性输入审计：{reg_pass_head}
- 身份（运行内 `logs/{TAG}/identity.log`）：`{id_nonroot}`；`{id_counts}`；`{id_changed}`；`{id_absent}`；`IDENTITY VERDICT` = `{id_verdict}`。
- 结构检查：{n_elab} 条唯一 elaboration、{n_cmd} 条命令行、{n_closure} 个闭包模块；结构结论 `{struct_verdict}`。

## 科学内容（SG30-SCIENCE 块原文）

{block}

## 建议阅读顺序

1. `notes/SG_30_REVIEW_PACKET.md`、`notes/SG30_DIGEST.md`、`notes/SG30_C1.md`、`SingularityLab/Geometry/SG30Spec.lean` 与 `SG30CtlSpec.lean`（C1 原件）、`SG30PW`/`SG30Scale`/`SG30Roots`/`SG30Main` 与三个控制模块。
2. `logs/{TAG}/` 与 `logs/{TAG}.integrity.json`；D 中全部 SG-30 运行 {', '.join(SG30_RUNS)}；`logs/sg30_dev/`（本轮开发包装日志、guard 记录与自动保存回读文本）。
3. `review/SG30_*`（R_D→V 源码补丁、R_D→N 文档补丁、两套 BASE tar 与重放检查、锁控、Mathlib 只读核查、打包器自检、git log、未随包日志精确清单）。
4. `notes/SG_30_TYPES.md`、`notes/GAP_LEDGER.md`、`notes/CONCEPT_INDEX.csv`、`notes/SG_HANDOFF.md`、`notes/SG_PROGRESS.md`、`notes/CROSS_PROJECT_LOG.md`、`notes/SG30_AUTOSAVE.md`。

## 复现

在锁定工具链与已构建缓存下，于仓库根执行 `scripts/sg30_verify.sh <新 run 标签> <V>`（V 须为显式 40 位提交且等于 HEAD）；
`bash scripts/sg30_review_diffs.sh <V> <N> <D>`；`bash scripts/sg08r_lock_controls.sh <输出文件>`；
`python3 -I scripts/sg30_package.py <D> <V> <N> <标签> <core zip>`，随后 `python3 -I scripts/sg30_outer.py <core zip> <V> <N> <D> <标签> <输出目录> <外层 zip>`。

## 随包 / 未随包

- 随包运行：D 中全部 SG-30 运行 {', '.join(SG30_RUNS)}（含失败/中止/被替代者，各带结构报告与 console 原件）；历史基线只随包运行 SRC 所列单文件审计日志；SG29R 运行全部原件在 SG29R 原包内（上述 SHA 绑定）。
- 未随包：其余 {n_omitted} 个已跟踪日志文件——**精确清单**见 `review/SG30_OMITTED_LOGS.tsv`（与本包成员交集为空，打包器强制集合相等），逐行列出是否以相同字节存在于 SG29R core（SHA256 `95dded8320830359dad0755915f706b260d440f19b2bb4c944f4ab8408e043ca`）或 SG-29 core（SHA256 `85033d1ec3b10a4d7b471e2e703b2e2815c97b0f46c3e59d262b0c55dee5a85b`），不在前包者仅以 D 的 Git 路径定位，不代表原字节已附。
- 另未随包：任务包目录（用户侧文件）、`.lake/`、`release/`（未跟踪）、`scratch/`。
'''
rfails = [m for m in STALE if m in readme]
if rfails: sys.exit(f"SEMANTIC GATE FAIL: stale markers in the assembled README: {rfails}")
out = {f"{ROOT}/{f}": b for f, b in blobs.items()}
out[f"{ROOT}/DELIVERY_README_SG30.md"] = readme.encode()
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
print(f"semantic_gate=PASS sections={len(SECTIONS)} headline={len(HEADLINE)} expected_types={n_expected} c1={c1_commit} self_contained_inputs={n_selfcontained} omitted_rows={n_omitted} omitted_member_intersection=0")
print(f"members={len(names)} listed={len(listed)} delivery={D} docfreeze={N} verified={V} verdict={verdict}")
print(f"core_zip={os.path.abspath(ZIP)}")
print(f"core_sha256={zsha} core_bytes={os.path.getsize(ZIP)}")
print("CORE PACKAGE CHECK: " + ("PASS" if ok else "FAIL"))
sys.exit(0 if ok else 1)
