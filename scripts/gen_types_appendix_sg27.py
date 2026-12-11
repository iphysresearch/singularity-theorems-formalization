#!/usr/bin/env python3
"""Generate the SG-27 type appendix from an audit log of audit/SG27Audit.lean (new file, derived from
the frozen gen_types_appendix_sg26.py; module list and the section-3 heading are rewritten for the
actual SG-27 constructions and targets, so no SG-26/SG-25 input names are carried over).

Usage:
  python3 -I scripts/gen_types_appendix_sg27.py <audit.log> > notes/SG_27_TYPES.md

Sections: (1) every public constant of the modules added in SG-27 with the type as printed by
`#sg_audit`, its axioms and its elision class; (2) the whole-library list of public constants whose
default print contains `⋯`, with the deep full print where the default print truncates; (3) the raw
tail of the audit log (dependency check, axiom prints, deep `#print` of the SG-27 definitions and C1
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
SG11_NEW = ["SingularityLab.Geometry." + m for m in ["C2CausalDefs", "SG27Spec", "SG27CtlSpec",
    "C2CausalCone", "C2CausalRadial", "C2CausalPiece", "C2CausalPW", "C2CausalMain",
    "C2CausalCtlHalf", "C2CausalCtlTwo"]]
SG11_CHANGED = []  # SG-27: no pre-existing module changes (byte identical)
MODS = SG11_NEW + SG11_CHANGED
lines = []
P = lines.append
summ = [l for l in log.splitlines() if l.startswith("SG-")]
P(f"# SG-27 完整类型附录（自动生成自 `{path}`）\n")
P("审计结论行：\n")
for l in summ:
    P(f"- `{l}`")
P("")
P("省略号分类规则（由 `#sg_audit` 逐常量计算）：默认打印含 `⋯` 时，以 `pp.deepTerms true`、大 `pp.maxSteps` 重印；"
  "重印与默认打印不同即判定默认打印有**深层项（命题/数据）截断**，并在下文第 2 节给出深层完整打印；"
  "深层打印中剩余的 `⋯` 为**证明参数**（`pp.proofs`）；再加 `pp.proofs true` 的第三次打印必须不含 `⋯`（`fullPrint=0`），否则审计失败。\n")
missing = []
P(f"## 1. SG-27 新增 {len(SG11_NEW)} 个模块与有代码改动的 {len(SG11_CHANGED)} 个既有模块的全部公开声明\n")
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
n_ap = sum(1 for l in open('audit/SG27Audit.lean', encoding='utf-8')
           if l.startswith('-- no #print axioms request'))
P(f"## 3. 审计日志尾段原文（`[dep-mod]`/`[dep-reuse]`/`SG-DEP`/`SG-DEP-PRIVATE`/`SG-REG-INPUT`；SG-27 名称不含撇号的全部 {n_ax} 个声明的 `#print axioms`（名称含撇号的 {n_ap} 个声明不发请求，其公理见各自 `#sg_audit` 条目）；SG-27 输入构造（`PWC2`、`chartBallSet`、`logVec`、`coneT`/`coneC0`/`coneC`、`IsFutureCausalC1On`、`TLPiece`/`CCPiece`、`IsPWFutureTimelikeC2`/`IsPWFutureCausalC2`、`logQ`/`logRho`/`logRel0`/`logRelT`、`radialC`、`ChronIn`/`CausIn`，核心构造 `chartSpeedC2`）与 C1 目标/性质块/控制输入（`sigH0`/`sigH1`/`cornerH`、`qTH`/`qNH`/`qSH`/`qPH`/`qBH`、`sigT0`/`sigT1`/`cornerT`）的深层 `#print`；"
  "局部因果比较主根与同一数据构造、单片闭锥传播（类时片、短段类时扰动、紧集 Lipschitz 常数、因果片）、Q′/径向速度块、有限分片固有时与比较、R/U 径向块、关键锥代数、平直半空间与严格 C² 双图控制及关键控制引理的 `pp.all` 类型）\n")
P(f"该段共 {n_el} 处 `⋯`（若非 0，均出现在结构体打印器输出中，为证明参数；SG-04 附录已给出相应构造子的 `pp.all`+`pp.proofs` 完整类型）。\n")
P("```text\n" + tail.rstrip() + "\n```\n")
ok = all(any(l.startswith(k) for l in summ) for k in ("SG-AUDIT PASS", "SG-AUDIT-LOCAL PASS", "SG-DEP PASS", "SG-DEP-PRIVATE PASS"))
if missing:
    P(f"缺少条目的模块：{missing}")
sys.stdout.write("\n".join(lines) + "\n")
sys.exit(0 if ok and not missing else 1)
