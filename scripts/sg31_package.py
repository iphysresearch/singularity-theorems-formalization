#!/usr/bin/env python3
"""Build the SG-31 sealed core ZIP (source/log/review archive) from the delivery commit SG31_D.

Usage (repo root, clean worktree, HEAD = delivery commit D):
  python3 -I scripts/sg31_package.py <delivery-commit D> <verified-commit V> <doc-freeze-commit N> <sg31-run-tag> <p07plus-run-tag> <core-zip>
  python3 -I scripts/sg31_package.py --selftest

The SG-31 run (`scripts/sg31_verify.sh`) and the P-07+ run (`scripts/p07plus_verify.sh`) are checked
separately (each: FINAL VERDICT PASS, structure PASS, RUN_INFO head == explicit V, HEAD == V at start and
end, the six audit gate lines, identity PASS, every hashed run input shipped byte-identically), and each
scientific track has its own gated science block (SG31-SCIENCE in notes/SG_31_REVIEW_PACKET.md,
P07PLUS-SCIENCE in notes/P07PLUS_REVIEW_PACKET.md); the README records the two statuses separately.

New file, derived from the frozen scripts/sg30_package.py (which stays unchanged); same design: no scientific
prose of its own (the science part of DELIVERY_README_SG31.md is the block between
`<!-- SG31-SCIENCE:BEGIN -->` and `<!-- SG31-SCIENCE:END -->` of `notes/SG_31_REVIEW_PACKET.md` at D, checked
by a semantic gate), self-containment of every run input, code/scripts of D byte-identical to V, notes/history
of D equal to N, ZIP comment = D, member paths from scripts/sg31_paths.py, omitted-logs table set-equal to the
not-shipped tracked logs, explicit V recorded by the run and HEAD == V at start and end.
Exit status 1 on any failure.
"""
import datetime, hashlib, os, re, subprocess, sys, zipfile, json
sys.dont_write_bytecode = True  # the selftest imports scripts/sg31_paths.py; never leave __pycache__ in scripts/

CONTRACT_SHA = "a8a9fbb0b62a9351e800f77dc179faf3949196242481f3915e5b731614c7895f"  # task SG31_CONTRACT.md
BEGIN, END = "<!-- SG31-SCIENCE:BEGIN -->", "<!-- SG31-SCIENCE:END -->"
SECTIONS = ["### 状态", "### 唯一科学目标", "### 一般结果", "### 控制", "### C1 链", "### 未闭"]
HEADLINE = ["detZeroConjTimelike", "detZeroConjNull", "tangentJacobiNoConj", "genericTidalIff",
            "c2ActualTimelikeFocusing", "c2ActualNullFocusing", "budgetFocusingTimelike",
            "budgetFocusingNull", "surfaceDataFocalNull", "surfaceDataFocalTimelike",
            "c2ActualFocusingConsumer", "completeFocusNoMax", "sg31MainRoot", "ctlPWTimelike30PK",
            "ctlPWNull30PK", "ctlNonGenericK", "ctlRootsOnSpw"]
# ("NullHalf" was an SG-16 naming marker; SG-31 drops it because the P-07+ contract FIXES
#  New = TimelikePlateauAverage ∧ NullHalfLinePlateauAverage, which the P-07+ block must name.)
STALE = ["ANEC", "q₃", "controlQ", "07eee86", "37→42", "AverageIntegral", "plateau3",
         "PlaneWaveIntegral", "d7c2e1c", "47 条期待类型", "q₀", "195ef99",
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
         "SG30 已被外部复核", "SG31 已被外部复核", "不完备已证", "末端共轭已排除",
         "无共轭推出最大", "完整 pregeodesic 已证", "P-07+ 已关闭", "P-07+ CLOSED", "P-07+ = CLOSED",
         "完整 HP 定理已证"]
# SG-31 anchors: each names real content of the round (the consumer's conclusion is stated with
# IsConjugateAlong and SG29Spec.LengthMaxIn on an IsMaximalSpacetimeGeodesic domain; M1/M2 take the
# frozen PlateauAverageNonneg hypothesis; the controls live on Spw; the baseline is SG30_D).
ANCHORS = ["C²", "LorentzSpacetimeC2", "IsConjugateAlong", "IsMaximalSpacetimeGeodesic", "LengthMaxIn",
           "PlateauAverageNonneg", "Spw", "null", "P-03", "P-07+", "OPEN", "SG30_D", CONTRACT_SHA[:16]]
# P-07+ track (independent scientific status, own science block)
P7_CONTRACT_SHA = "4c28edac9c98f80a466e03039c78a01e2b66589558675d2d16422886a7441694"  # notes/P07PLUS_CONTRACT.md
P7_BEGIN, P7_END = "<!-- P07PLUS-SCIENCE:BEGIN -->", "<!-- P07PLUS-SCIENCE:END -->"
P7_SECTIONS = ["### 状态", "### 目标", "### 结果", "### 未闭"]
P7_HEADLINE = ["p07PlusWitnessIncomplete", "p07PlusCandidateElimination"]
P7_STATUS = ["OPEN_WITH_CONTROLS", "WITNESS_CLOSED", "IMPOSSIBILITY_CLOSED"]
P7_ANCHORS = ["H ∧ New ∧ ¬Old", "P07PlusWitness", P7_CONTRACT_SHA[:16]]
P7_NO_WITNESS = "the witness type is closed by no declaration"


def science_block(packet_text, begin=BEGIN, end=END):
    """The text strictly between the two markers (exactly one pair), else None."""
    if packet_text.count(begin) != 1 or packet_text.count(end) != 1:
        return None
    a = packet_text.index(begin) + len(begin)
    b = packet_text.index(end)
    return packet_text[a:b].strip("\n") if b > a else None


def p07_gate(block, audit_log, n_expected):
    """P-07+ science block gate.  The status must be exactly one of the three contract statuses; the
    status OPEN_WITH_CONTROLS additionally requires the P-07+ run audit to certify that the witness type
    is closed by no declaration, and the two closed statuses require a closing theorem in the audit
    (`P07PlusWitness` / its negation), which this tool cannot find unless the run printed it."""
    fails = []
    if block is None:
        return ["P-07+ science block markers missing or not unique"]
    for s in P7_SECTIONS:
        if not re.search("^" + re.escape(s) + r"\b", block, re.M):
            fails.append(f"P-07+ missing section {s}")
    for m in STALE:
        if m in block:
            fails.append(f"P-07+ stale marker {m!r} present")
    for a in P7_ANCHORS:
        if a not in block:
            fails.append(f"P-07+ anchor {a!r} missing")
    printed = {p.rsplit(".", 1)[-1] for p in re.findall(r"^'([^']+)' depends on axioms", audit_log, re.M)}
    for h in P7_HEADLINE:
        if h not in printed:
            fails.append(f"P-07+ headline {h} is not a declaration of the P-07+ run audit")
        if not re.search(r"`(?:[\w.]*\.)?" + re.escape(h) + r"`", block):
            fails.append(f"P-07+ headline {h} not named in the science block")
    if f"{n_expected} 条" not in block:
        fails.append(f"P-07+ expected-type count {n_expected} not stated")
    status = re.search(r"^### 状态\n+(.+)$", block, re.M)
    got = [s for s in P7_STATUS if status and s in status.group(1)]
    if len(got) != 1:
        fails.append(f"P-07+ status line must name exactly one of {P7_STATUS}, got {got}")
    elif got[0] == "OPEN_WITH_CONTROLS":
        if not any(l.startswith("SG-REG-INPUT PASS") and P7_NO_WITNESS in l for l in audit_log.splitlines()):
            fails.append("P-07+ OPEN_WITH_CONTROLS but the run audit does not certify the witness type unclosed")
    else:
        fails.append(f"P-07+ status {got[0]} claimed but no closing theorem is checked by this tool")
    return fails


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
        "### 唯一科学目标", "", "C² LorentzSpacetimeC2：IsMaximalSpacetimeGeodesic 上 IsConjugateAlong，LengthMaxIn，PlateauAverageNonneg，null，Spw，基线 SG30_D；合同 SHA "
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
        ("headline not named", good_block.replace("`sg31MainRoot`", "sg31 main root"), False),
        ("missing anchor Spw", good_block.replace("Spw", "S"), False),
        ("missing anchor SG30_D", good_block.replace("SG30_D", "SG30"), False),
        ("P-07+ not open", good_block.replace("P-07+ OPEN", "P-07+ CLOSED"), False),
        ("no status claim", good_block.replace("合同口径内完成", "状态未写"), False),
        ("current round named SG31", good_block + "\nSG31 与 SG-31 均为本轮名称", True),
    ]
    for name, blk, want in sem_cases:
        got = not semantic_gate(blk, fake_audit, 5, "abc1234")
        ok_ = got == want
        bad += 0 if ok_ else 1
        print(f"semantic gate: {name:24s} expected_pass={want!s:5s} got_pass={got!s:5s} {'OK' if ok_ else 'FAILED'}")
    # P-07+ gate controls
    p7_audit = "".join(f"'SingularityLab.X.{h}' depends on axioms: [propext]\n" for h in P7_HEADLINE)
    p7_audit_ok = p7_audit + "SG-REG-INPUT PASS: 2 general P-07+ targets …; " + P7_NO_WITNESS + " (status OPEN_WITH_CONTROLS)\n"
    p7_good = "\n".join([
        "### 状态", "", "P-07+ = OPEN_WITH_CONTROLS（synthetic）。", "",
        "### 目标", "", "同一实际时空上 `H ∧ New ∧ ¬Old`；合同 SHA " + P7_CONTRACT_SHA[:16] + "。", "",
        "### 结果", "", "`p07PlusWitnessIncomplete`、`p07PlusCandidateElimination`；11 条。", "",
        "### 未闭", "", "`P07PlusWitness` 未闭合。"])
    p7_cases = [
        ("well-formed block", p7_good, p7_audit_ok, True),
        ("missing markers", None, p7_audit_ok, False),
        ("audit lacks no-witness certificate", p7_good, p7_audit, False),
        ("witness claimed closed", p7_good.replace("P-07+ = OPEN_WITH_CONTROLS", "P-07+ = WITNESS_CLOSED"), p7_audit_ok, False),
        ("two statuses", p7_good.replace("（synthetic）", " / IMPOSSIBILITY_CLOSED"), p7_audit_ok, False),
        ("over-claim closed", p7_good + "\nP-07+ 已关闭", p7_audit_ok, False),
        ("headline not named", p7_good.replace("`p07PlusCandidateElimination`", "elimination"), p7_audit_ok, False),
        ("headline not in audit", p7_good, p7_audit_ok.replace("p07PlusWitnessIncomplete", "other"), False),
        ("wrong expected count", p7_good.replace("11 条", "10 条"), p7_audit_ok, False),
        ("missing section", p7_good.replace("### 目标", "### Goal"), p7_audit_ok, False),
        ("missing anchor", p7_good.replace("H ∧ New ∧ ¬Old", "H ∧ New"), p7_audit_ok, False),
    ]
    for name, blk, aud, want in p7_cases:
        got = not p07_gate(blk, aud, 11)
        ok_ = got == want
        bad += 0 if ok_ else 1
        print(f"P-07+ gate: {name:34s} expected_pass={want!s:5s} got_pass={got!s:5s} {'OK' if ok_ else 'FAILED'}")
    # path predicate controls (single source of truth shared with the omitted-logs tool)
    import importlib.util as _ilu0
    _s0 = _ilu0.spec_from_file_location("sg31_paths", os.path.join(os.path.dirname(os.path.abspath(__file__)), "sg31_paths.py"))
    _p0 = _ilu0.module_from_spec(_s0); _s0.loader.exec_module(_p0)
    _pre = _p0.shipped_prefixes(["sg31_run2", "p07plus_run1"], {"sg31_run1", "sg31_run1.integrity.json", "sg31_run2",
                                 "p07plus_run1", "p07plus_run1.console.log", "sg30_run1", "sg29r_run1"})
    for name, path, want in [("failed sg31 run shipped", "logs/sg31_run1/EXIT_CODES.txt", True),
                             ("its structure report shipped", "logs/sg31_run1.integrity.json", True),
                             ("p07plus run shipped", "logs/p07plus_run1/audit.log", True),
                             ("p07plus console shipped", "logs/p07plus_run1.console.log", True),
                             ("sg29r identity input shipped", "logs/sg29r_run1/audit.log", True),
                             ("other sg30 run file not shipped", "logs/sg30_run1/identity.log", False)]:
        got = _p0.is_member(path, _pre)
        bad += 0 if got == want else 1
        print(f"paths: {name:34s} expected={want!s:5s} got={got!s:5s} {'OK' if got == want else 'FAILED'}")
    print("PACKAGER SELFTEST: " + ("PASS" if bad == 0 and gate else "FAIL"))
    sys.exit(0 if bad == 0 and gate else 1)

D, V, N, TAG, P7TAG, ZIP = sys.argv[1:7]
if not re.fullmatch(r"sg31_run\d+", TAG) or not re.fullmatch(r"p07plus_run\d+", P7TAG):
    sys.exit("usage: <D> <V> <N> <sg31_runN> <p07plus_runN> <core-zip>")
ROOT = "SingularityLab_SG31"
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
verdicts = {}
for _t in (TAG, P7TAG):
    _v = final_verdict(git("show", f"{D}:logs/{_t}/FINAL_VERDICT.txt"))
    if _v != "FINAL VERDICT: PASS (steps + structure)":
        sys.exit(f"run {_t} does not carry FINAL VERDICT: PASS (steps + structure), got {_v!r}")
    if json.loads(git("show", f"{D}:logs/{_t}.integrity.json"))["verdict"] != "PASS":
        sys.exit(f"structural report of {_t} is not PASS")
    verdicts[_t] = _v
verdict = verdicts[TAG]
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
    'scripts/sg31_verify.sh', 'scripts/p07plus_verify.sh', 'scripts/sg08r_harness.sh', 'scripts/sg08r_integrity.py',
    'scripts/sg08r_lock_controls.sh', 'scripts/sg31_identity.py', 'scripts/sg31_review_diffs.sh',
    'scripts/sg31_package.py', 'scripts/sg31_outer.py', 'scripts/gen_types_appendix_sg31.py',
    'scripts/sg31_autosave.py', 'scripts/sg31_run_logged.sh', 'scripts/sg31_omitted_logs.py',
    'scripts/sg31_guard.py', 'scripts/sg31_paths.py', 'scripts/sg02_closure.py',
    'scripts/lean_source_scan.py', 'scripts/sg31_gen_audit.py', 'scripts/p07plus_gen_audit.py',
    'audit/SG31Audit.lean', 'audit/SG31Expected.lean', 'audit/SG3107Audit.lean',
    'audit/P07PlusExpected.lean', 'audit/SG30Audit.lean', 'audit/SG30Expected.lean',
    'audit/SG28ImportControl.lean', 'audit/SG28ImportNegative.lean',
    'SingularityLab/Geometry/SG31Spec.lean', 'SingularityLab/Geometry/SG31CtlSpec.lean',
    'SingularityLab/Geometry/SG31Generic.lean', 'SingularityLab/Geometry/SG31Conj.lean',
    'SingularityLab/Geometry/SG31Focus.lean', 'SingularityLab/Geometry/SG31Budget.lean',
    'SingularityLab/Geometry/SG31Consumer.lean',
    'SingularityLab/Geometry/SG31Main.lean', 'SingularityLab/Geometry/SG31Ctl.lean',
    'SingularityLab/Geometry/P07PlusSpec.lean', 'SingularityLab/Geometry/P07PlusMain.lean',
    'notes/SG_HANDOFF.md', 'notes/SG_PROGRESS.md', 'notes/CROSS_PROJECT_LOG.md', 'notes/SG31_DIGEST.md',
    'notes/SG31_C1.md', 'notes/SG31_TODO.md', 'notes/SG31_AUTOSAVE.md', 'notes/GAP_LEDGER.md',
    'notes/CONCEPT_INDEX.csv', 'notes/SG_31_REVIEW_PACKET.md', 'notes/SG_31_TYPES.md',
    'notes/SG31_PREP_REVIEW.md', 'notes/P07PLUS_REVIEW_PACKET.md', 'notes/P07PLUS_TYPES.md',
    'notes/P07PLUS_C1.md', 'notes/P07PLUS_DIGEST.md', 'notes/P07PLUS_TODO.md',
    'notes/SG31_CONTRACT.md', 'notes/P07PLUS_CONTRACT.md', 'notes/SG29_ERRATA.md',
    'logs/sg30_run1/audit.log', 'logs/sg29r_run1/audit.log', 'logs/sg29_run3/audit.log',
    f'logs/{TAG}.console.log', f'logs/{P7TAG}.console.log',
    f'logs/{TAG}/FINAL_VERDICT.txt', f'logs/{P7TAG}/FINAL_VERDICT.txt',
]
import importlib.util as _ilu
sys.dont_write_bytecode = True
_sp = _ilu.spec_from_file_location("sg31_paths", os.path.join(os.path.dirname(os.path.abspath(__file__)), "sg31_paths.py"))
_paths = _ilu.module_from_spec(_sp); _sp.loader.exec_module(_paths)
_logs = git("ls-tree", "--name-only", f"{D}:logs").splitlines()
PATHS = _paths.shipped_prefixes([TAG, P7TAG], set(_logs))
SG31_RUNS = sorted(n for n in _logs if re.fullmatch(r'sg31_run\d+', n))
P7_RUNS = sorted(n for n in _logs if re.fullmatch(r'p07plus_run\d+', n))
PATHS = list(dict.fromkeys(PATHS))
files = [f for f in git("ls-tree", "-r", "--name-only", D, "--", *PATHS).splitlines() if f]
# exact omitted-logs table: every tracked logs/ file of D that is not a member, and nothing else
_tracked_logs = [f for f in git("ls-tree", "-r", "--name-only", D, "--", "logs").splitlines() if f]
_not_shipped = {f for f in _tracked_logs if not _paths.is_member(f, PATHS)}
_tsv = git("show", f"{D}:review/SG31_OMITTED_LOGS.tsv")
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
_omit_hdr = next((l for l in _tsv.splitlines() if l.startswith("# previous cores checked")), "# previous cores checked: (none)")


def _line(text, prefix):
    hits = [l.strip() for l in text.splitlines() if l.strip().startswith(prefix)]
    if not hits: sys.exit(f"missing line {prefix!r} in the run logs")
    return hits[-1]


def check_run(tag, script, audit_file):
    """Every per-run invariant; returns the facts the README quotes (read from the logs, not preset)."""
    pre = blobs[f"logs/{tag}/sources_pre.sha256"].decode().splitlines()
    miss = []
    for l in pre:
        h, p = l.split("  ", 1)
        if p not in blobs or hashlib.sha256(blobs[p]).hexdigest() != h:
            miss.append(p)
    if miss:
        sys.exit(f"SELF-CONTAINMENT FAIL ({tag}): run inputs not shipped byte-identically: " + ", ".join(miss))
    info = blobs[f"logs/{tag}/RUN_INFO.txt"].decode()
    inv = next((l.split(":", 1)[1].split() for l in info.splitlines() if l.startswith("invocation:")), [])
    if inv[:2] != [script, tag]:
        sys.exit(f"run {tag} was not started by {script} (RUN_INFO invocation {inv})")
    head = next(l.split("=", 1)[1] for l in info.splitlines() if l.startswith("git_head="))
    if head != V: sys.exit(f"run {tag} head {head} is not the verified commit {V}")
    rv = next((l.split("=", 1)[1] for l in info.splitlines() if l.startswith("verified_commit_V=")), None)
    if rv != V: sys.exit(f"run {tag} was not started with the explicit V {V} (RUN_INFO verified_commit_V={rv})")
    if f"head_frozen HEAD == V at start and end ({V})" not in blobs[f"logs/{tag}/ANNOTATIONS.txt"].decode():
        sys.exit(f"run {tag} annotations do not record HEAD == V at start and end")
    man = blobs[f"logs/{tag}/STEP_MANIFEST.tsv"].decode()
    if not re.search(r"^\d+\taudit\t[^\t]*" + re.escape(audit_file) + r"\b", man, re.M):
        sys.exit(f"run {tag}: the audit step did not elaborate {audit_file}")
    audit = blobs[f"logs/{tag}/audit.log"].decode()
    ident = blobs[f"logs/{tag}/identity.log"].decode()
    integ = json.loads(blobs[f"logs/{tag}.integrity.json"].decode())
    for g in ("SG-ELISIONS", "SG-AUDIT PASS:", "SG-DEP PASS:", "SG-DEP-PRIVATE PASS:", "SG-REG-INPUT PASS:",
              "SG-AUDIT-LOCAL PASS"):
        _line(audit, g)
    r = {"pre": len(pre), "head": head, "v": rv, "audit": audit, "integ": integ,
         "audit_pass": _line(audit, "SG-AUDIT PASS:").split("; every axiom")[0],
         "dep_pass_head": _line(audit, "SG-DEP PASS:").split(";")[0],
         "reg_pass_head": _line(audit, "SG-REG-INPUT PASS:").split(":")[1].split(" over")[0].strip(),
         "id_nonroot": _line(ident, "## non-root modules byte identical"),
         "id_counts": _line(ident, "## public constants by module ownership").split(": ", 1)[1],
         "id_changed": _line(ident, "## common constants with changed printed type"),
         "id_absent": _line(ident, "## constants of the SG-30 audit absent from the SG-31 audit"),
         "id_verdict": _line(ident, "IDENTITY VERDICT:").split(": ", 1)[1]}
    if r["id_verdict"] != "PASS": sys.exit(f"run {tag} identity verdict is not PASS")
    return r


R31 = check_run(TAG, "scripts/sg31_verify.sh", "audit/SG31Audit.lean")
R7 = check_run(P7TAG, "scripts/p07plus_verify.sh", "audit/SG3107Audit.lean")
n_selfcontained = R31["pre"]; run_head = R31["head"]; run_v = R31["v"]
_audit = R31["audit"]; _integ = R31["integ"]
audit_pass = R31["audit_pass"]; dep_pass_head = R31["dep_pass_head"]; reg_pass_head = R31["reg_pass_head"]
id_nonroot, id_counts, id_changed, id_absent, id_verdict = (R31[k] for k in (
    "id_nonroot", "id_counts", "id_changed", "id_absent", "id_verdict"))
n_elab = _integ.get("elaboration_rows"); n_cmd = _integ.get("command_rows"); n_closure = _integ.get("closure_modules")
struct_verdict = _integ.get("verdict")
n_expected = len(re.findall(r"^(?:noncomputable )?example", blobs["audit/SG31Expected.lean"].decode(), re.M))
c1_commit = git("log", "--diff-filter=A", "--format=%h", D, "--",
                "SingularityLab/Geometry/SG31Spec.lean").split()[-1]
block = science_block(blobs["notes/SG_31_REVIEW_PACKET.md"].decode())
fails = semantic_gate(block, _audit, n_expected, c1_commit)
if fails:
    sys.exit("SEMANTIC GATE FAIL (SG31 science block of notes/SG_31_REVIEW_PACKET.md):\n  " + "\n  ".join(fails))
n7_expected = len(re.findall(r"^(?:noncomputable )?example", blobs["audit/P07PlusExpected.lean"].decode(), re.M))
p7_block = science_block(blobs["notes/P07PLUS_REVIEW_PACKET.md"].decode(), P7_BEGIN, P7_END)
p7_fails = p07_gate(p7_block, R7["audit"], n7_expected)
if p7_fails:
    sys.exit("SEMANTIC GATE FAIL (P07PLUS science block of notes/P07PLUS_REVIEW_PACKET.md):\n  " + "\n  ".join(p7_fails))
p7_status = next(s for s in P7_STATUS if s in re.search(r"^### 状态\n+(.+)$", p7_block, re.M).group(1))
now = datetime.datetime.now().astimezone()
tstamp = now.isoformat(timespec='seconds')
ndate = now.date().isoformat()
notes_n = sum(1 for f in files if f.startswith('notes/'))
hist_n = sum(1 for f in files if f.startswith('history/'))
readme = f'''# SingularityLab SG-31 封存 core

- 打包时间：{tstamp}（实际日期 {ndate}）。
- 来源：本地 Git 仓库 `/home/disk/lean-work/Prove2Me-SingularityLab`，分支 `singularity-lab`（无 remote；未 push、未上传、未建 Proposal、未 Submit/Confirm）。
- **验证源码点 V（SG31 与 P-07+ 共享）**：`{V}`。SG-31 有效运行 `logs/{TAG}/`（`RUN_INFO.txt` 记 `git_head={run_head}`、`verified_commit_V={run_v}`；运行注记记录开始与结束 HEAD == V；`FINAL_VERDICT.txt` = `{verdict}`）；P-07+ 有效运行 `logs/{P7TAG}/`（同一 V，`RUN_INFO.txt` 记 `git_head={R7["head"]}`；`FINAL_VERDICT.txt` = `{verdicts[P7TAG]}`）。两条轨道的科学状态分别记录（见下两节）。
- **文档冻结点 SG31_N**：`{N}`；**交付 head SG31_D**：`{D}`（ZIP 注释亦为此 hash；review-only）。D 与 V 的代码/脚本/配置/审计/CLAUDE 路径逐字相同，D 与 N 的 notes/history 逐字相同（打包器强制检查）。
- 基线：已正式封存的 SG30 交付 SG30_D `823bebe6ab01a71b72e49889bcdc3bab8de516b2`（SG30 原包 `/home/disk/lean-work/SingularityLab_SG30_review.zip`，71073148 B，SHA256 `263266364645d266e2c884f81e5faf3ba2e7405b5c849848afb17cf6a2e4c409`；本包不嵌套该包）；前置基线 SG29R R_D `e7ab0d97db2dfe7639d52b3aaf61cfacb7641272`（原包 66582795 B，SHA256 `1ab261d4be42b2fa752e16ad2c42ec0f7b2d80c2f743c4efb91b76eecd639636`），同样独立保存；身份比较用 `logs/sg30_run1/audit.log` 与 `logs/sg29r_run1/audit.log`，均随包（单文件）。
- **自包含**：两次有效运行 `sources_pre.sha256` 所列全部输入（SG-31 {n_selfcontained} 个、P-07+ {R7["pre"]} 个）均以相同字节随包（打包器逐项哈希强制）。
- 本 README 与 `SHA256SUMS` 为打包时生成，不在仓库提交中；包内其余 {len(files)} 个文件逐字取自 D 的 Git blob；**notes/ 全部 {notes_n} 个文件与 history/ 全部 {hist_n} 个文件**均随包。
- **唯一有效清单**：包根 `SHA256SUMS`。
- 本 README 不复述打包后才产生的哈希。
- 审阅状态：提交方自审，待外部复核（未经独立内核复验或隔离重建；增量构建，未清缓存）。
- 本节以下"科学内容"逐字取自 D 中 `notes/SG_31_REVIEW_PACKET.md` 的 SG31-SCIENCE 块与 `notes/P07PLUS_REVIEW_PACKET.md` 的 P07PLUS-SCIENCE 块，分别通过打包器语义闸（SG31：{len(SECTIONS)} 个必需小节、{len(HEADLINE)} 个头条定理名均为本次运行审计中的真实声明、期待目标 {n_expected} 条 = `audit/SG31Expected.lean`、C1 提交 `{c1_commit}`、合同 SHA256 `{CONTRACT_SHA}`、P-03/P-07+ OPEN、无陈旧标记；P-07+：{len(P7_SECTIONS)} 个必需小节、{len(P7_HEADLINE)} 个头条为 P-07+ 运行审计中的真实声明、期待目标 {n7_expected} 条 = `audit/P07PlusExpected.lean`、合同 SHA256 `{P7_CONTRACT_SHA}`、状态恰为三者之一且 `{p7_status}` 由运行审计的 witness 未闭合证书支持）。语义闸不代替人工逐段对照。

## 运行实测计数（打包器从运行日志读取，不是预设）

### SG-31（`{TAG}`）

- `{audit_pass}`
- `{dep_pass_head}`
- 正则性输入审计：{reg_pass_head}
- 身份（运行内 `logs/{TAG}/identity.log`）：`{id_nonroot}`；`{id_counts}`；`{id_changed}`；`{id_absent}`；`IDENTITY VERDICT` = `{id_verdict}`。
- 结构检查：{n_elab} 条唯一 elaboration、{n_cmd} 条命令行、{n_closure} 个闭包模块；结构结论 `{struct_verdict}`。

### P-07+（`{P7TAG}`）

- `{R7["audit_pass"]}`
- `{R7["dep_pass_head"]}`
- 拼接/前提输入审计：{R7["reg_pass_head"]}
- 身份（运行内 `logs/{P7TAG}/identity.log`）：`{R7["id_nonroot"]}`；`IDENTITY VERDICT` = `{R7["id_verdict"]}`。
- 结构检查：{R7["integ"].get("elaboration_rows")} 条唯一 elaboration、{R7["integ"].get("command_rows")} 条命令行；结构结论 `{R7["integ"].get("verdict")}`。

## 科学内容（SG31-SCIENCE 块原文）

{block}

## 科学内容（P07PLUS-SCIENCE 块原文；独立状态 `{p7_status}`）

{p7_block}

## 建议阅读顺序

1. `notes/SG_31_REVIEW_PACKET.md`、`notes/P07PLUS_REVIEW_PACKET.md`、`notes/SG31_DIGEST.md`、`notes/SG31_C1.md`、`notes/P07PLUS_C1.md`、`SingularityLab/Geometry/SG31Spec.lean` 与 `P07PlusSpec.lean`（C1 原件；`SG31CtlSpec.lean` 为已披露的 C1 后控制文件）、一般模块 `SG31Generic`/`SG31Conj`/`SG31Focus`/`SG31Budget`/`SG31Consumer`/`SG31Main`、控制模块 `SG31Ctl`、P-07+ 模块 `P07PlusMain`。
2. `logs/{TAG}/`、`logs/{P7TAG}/` 与各自 `.integrity.json`；D 中全部 SG-31 运行 {', '.join(SG31_RUNS)} 与 P-07+ 运行 {', '.join(P7_RUNS)}；`logs/sg31_dev/`（本轮开发包装日志、guard 记录与自动保存回读文本）。
3. `review/SG31_*`（SG30_D→V 源码补丁、SG30_D→N 文档补丁、两套 BASE tar 与重放检查、锁控、Mathlib 只读核查、打包器自检、git log、未随包日志精确清单）。
4. `notes/SG_31_TYPES.md`、`notes/P07PLUS_TYPES.md`、`notes/GAP_LEDGER.md`、`notes/CONCEPT_INDEX.csv`、`notes/SG_HANDOFF.md`、`notes/SG_PROGRESS.md`、`notes/CROSS_PROJECT_LOG.md`、`notes/SG31_AUTOSAVE.md`。

## 复现

在锁定工具链与已构建缓存下，于仓库根执行 `scripts/sg31_verify.sh <新 run 标签> <V>` 与 `scripts/p07plus_verify.sh <新 run 标签> <V>`（V 须为显式 40 位提交且等于 HEAD；两次运行串行，项目锁互斥）；
`bash scripts/sg31_review_diffs.sh <V> <N> <D>`；`bash scripts/sg08r_lock_controls.sh <输出文件>`；
`python3 -I scripts/sg31_package.py <D> <V> <N> <SG31 标签> <P-07+ 标签> <core zip>`，随后 `python3 -I scripts/sg31_outer.py <core zip> <V> <N> <D> <SG31 标签> <P-07+ 标签> <输出目录> <外层 zip>`。

## 随包 / 未随包

- 随包运行：D 中全部 SG-31 运行 {', '.join(SG31_RUNS)} 与全部 P-07+ 运行 {', '.join(P7_RUNS)}（含失败/中止/被替代者，各带结构报告与 console 原件）；历史基线只随包运行 SRC 所列单文件审计日志；SG30 运行全部原件在 SG30 原包内（上述 SHA 绑定）。
- 未随包：其余 {n_omitted} 个已跟踪日志文件——**精确清单**见 `review/SG31_OMITTED_LOGS.tsv`（与本包成员交集为空，打包器强制集合相等），逐行列出是否以相同字节存在于前序 core（表头原文：`{_omit_hdr}`），不在前包者仅以 D 的 Git 路径定位，不代表原字节已附。
- 另未随包：任务包目录（用户侧文件）、`.lake/`、`release/`（未跟踪）、`scratch/`。
'''
rfails = [m for m in STALE if m in readme]
if rfails: sys.exit(f"SEMANTIC GATE FAIL: stale markers in the assembled README: {rfails}")
out = {f"{ROOT}/{f}": b for f, b in blobs.items()}
out[f"{ROOT}/DELIVERY_README_SG31.md"] = readme.encode()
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
print(f"p07plus_gate=PASS status={p7_status} headline={len(P7_HEADLINE)} expected_types={n7_expected} run={P7TAG} verdict={verdicts[P7TAG]} self_contained_inputs={R7['pre']}")
print(f"members={len(names)} listed={len(listed)} delivery={D} docfreeze={N} verified={V} verdict={verdict}")
print(f"core_zip={os.path.abspath(ZIP)}")
print(f"core_sha256={zsha} core_bytes={os.path.getsize(ZIP)}")
print("CORE PACKAGE CHECK: " + ("PASS" if ok else "FAIL"))
sys.exit(0 if ok else 1)
