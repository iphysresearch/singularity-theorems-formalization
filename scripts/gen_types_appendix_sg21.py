#!/usr/bin/env python3
"""Generate the SG-21 type appendix from an audit log of audit/SG21Audit.lean (new file, derived from
the frozen gen_types_appendix_sg20.py; module list and the section-3 heading are rewritten for the
SG-21 content, so no SG-20 scientific wording is carried over).

Usage:
  python3 -I scripts/gen_types_appendix_sg21.py <audit.log> > notes/SG_21_TYPES.md

Sections: (1) every public constant of the modules added in SG-21 with the type as printed by
`#sg_audit`, its axioms and its elision class; (2) the whole-library list of public constants whose
default print contains `⋯`, with the deep full print where the default print truncates; (3) the raw
tail of the audit log (dependency check, axiom prints, deep `#print` of the SG-21 definitions and C1
targets, `pp.all` of the headline types).
Exit status 1 if the audit log lacks its PASS lines or a listed module has no entry.
"""
import re, sys
path = sys.argv[1]
log = open(path, encoding="utf-8").read()
ent = re.compile(r'^\[(SingularityLab[^\]]*)\] (\w+) (\S+) :\n(.*?)\n  elisions: (.*?)\n  axioms: (.*?)\n(?=\[|SG-)', re.S | re.M)
deep = re.compile(r'^\[deep\] (\S+) :\n(.*?)\n(?=\[|SG-)', re.S | re.M)
entries = ent.findall(log)
deeps = dict(deep.findall(log))
SG11_NEW = ["SingularityLab.Analysis." + m for m in ["C1FlowGronwall", "C1FlowLocal", "C1FlowVar",
    "C1Flow"]] + ["SingularityLab.Geometry." + m for m in ["C2FlowDefs", "C2TwoChartFlowDefs", "SG21Spec",
    "C2PhaseFlow", "C2PhaseSpacetime", "C2PhaseVariation", "C2JacobiRealize", "C2PhaseMain",
    "C2TwoChartFlowCtl", "C2TwoChartFlowPos", "C2TwoChartFlowVel", "C2TwoChartFlowNeg"]]
SG11_CHANGED = []  # SG-21: no pre-existing module changes (byte identical)
MODS = SG11_NEW + SG11_CHANGED
lines = []
P = lines.append
summ = [l for l in log.splitlines() if l.startswith("SG-")]
P(f"# SG-21 完整类型附录（自动生成自 `{path}`）\n")
P("审计结论行：\n")
for l in summ:
    P(f"- `{l}`")
P("")
P("省略号分类规则（由 `#sg_audit` 逐常量计算）：默认打印含 `⋯` 时，以 `pp.deepTerms true`、大 `pp.maxSteps` 重印；"
  "重印与默认打印不同即判定默认打印有**深层项（命题/数据）截断**，并在下文第 2 节给出深层完整打印；"
  "深层打印中剩余的 `⋯` 为**证明参数**（`pp.proofs`）；再加 `pp.proofs true` 的第三次打印必须不含 `⋯`（`fullPrint=0`），否则审计失败。\n")
missing = []
P(f"## 1. SG-21 新增 {len(SG11_NEW)} 个模块与有代码改动的 {len(SG11_CHANGED)} 个既有模块的全部公开声明\n")
for mod in MODS:
    group = [e for e in entries if e[0] == mod]
    if not group:
        missing.append(mod); continue
    P(f"### 模块 `{mod}`（{len(group)} 项）\n")
    for _, kind, name, ty, el, ax in group:
        ax1 = " ".join(ax.split())
        P(f"#### `{name}`\n\n{kind}；公理 {ax1}；省略 `{el}`\n\n```lean\n{ty}\n```\n")
        if name in deeps:
            P(f"深层完整打印（`pp.deepTerms true`）：\n\n```lean\n{deeps[name]}\n```\n")
el_all = [e for e in entries if e[4] != "none"]
P(f"## 2. 全库默认打印中的 `⋯` 逐项分类（{len(el_all)} 个公开常量）\n")
P("| 模块 | 常量 | 分类 |\n|---|---|---|")
for mod, kind, name, ty, el, ax in el_all:
    P(f"| `{mod}` | `{name}` | `{el}` |")
P("")
P(f"### 默认打印有深层截断的 {len(deeps)} 个常量的深层完整打印\n")
for name, ty in deeps.items():
    P(f"#### `{name}`\n\n```lean\n{ty}\n```\n")
a = log.find("[dep-mod] ")
b = log.find("SG-AUDIT-LOCAL")
tail = log[a:b] if a >= 0 and b > a else ""
n_el = tail.count("⋯")
n_ax = len(re.findall(r"^'SingularityLab\.[^']*' depends on axioms", tail, re.M))
n_ap = sum(1 for l in open('audit/SG21Audit.lean', encoding='utf-8')
           if l.startswith('-- no #print axioms request'))
P(f"## 3. 审计日志尾段原文（`[dep-mod]`/`[dep-reuse]`/`SG-DEP`/`SG-DEP-PRIVATE`/`SG-REG-INPUT`；SG-21 名称不含撇号的全部 {n_ax} 个声明的 `#print axioms`（名称含撇号的 {n_ap} 个声明不发请求，其公理见各自 `#sg_audit` 条目）；SG-21 输入定义（`phaseDom`、`IsC1PhaseFlow`、`initDeriv`、`varPos`、`varVel`、`phaseCurve`、`phaseRead`、`varField` 与两图控制族/初值 `famT`/`famN`/`zT`/`zN`/`zV`/`Bint`/`famL`）与 11 个 C1 目标 Prop 的完整 `#print`；"
  "一般 C¹ 流分析层、实际 C² 相流与 DG、图层第一变分与 Jacobi、X 值相族与输出图相读数、实际变分 = Jacobi、任意 Jacobi 场局部实现、两图位置/速度变化控制与两条负控制的 `pp.all` 类型）\n")
P(f"该段共 {n_el} 处 `⋯`（若非 0，均出现在结构体打印器输出中，为证明参数；SG-04 附录已给出相应构造子的 `pp.all`+`pp.proofs` 完整类型）。\n")
P("```text\n" + tail.rstrip() + "\n```\n")
ok = all(any(l.startswith(k) for l in summ) for k in ("SG-AUDIT PASS", "SG-AUDIT-LOCAL PASS", "SG-DEP PASS", "SG-DEP-PRIVATE PASS"))
if missing:
    P(f"缺少条目的模块：{missing}")
sys.stdout.write("\n".join(lines) + "\n")
sys.exit(0 if ok and not missing else 1)
