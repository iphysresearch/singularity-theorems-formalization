#!/usr/bin/env python3
"""Generate the SG-30 type appendix from an audit log of audit/SG30Audit.lean (new file, derived from
the frozen gen_types_appendix_sg29r.py, which stays unchanged; section 1 lists the nine modules added in
SG-30 only).

Usage:
  python3 -I scripts/gen_types_appendix_sg30.py <audit.log> > <out.md>

Sections: (1) every public constant of the modules added in SG-29R with the type as printed by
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
SG11_NEW = ["SingularityLab.Geometry." + m for m in ["SG30Spec", "SG30CtlSpec", "SG30PW", "SG30Scale",
    "SG30Roots", "SG30Main", "SG30CtlPW", "SG30CtlSH", "SG30CtlTwo"]]
SG29_REUSED = ["SingularityLab.Geometry." + m for m in ["SG29Spec", "SG29CtlSpec", "SG29P0Spec",
    "SG29Reparam", "SG29Surgery", "SG29Proportional", "SG29Rigidity", "SG29MainRoot", "SG29P0",
    "SG29CtlTL", "SG29CtlNull", "SG29CtlSurgery", "SG29CtlNonlin", "SG29CtlTwo"]]
SG11_CHANGED = []  # SG-30: no pre-existing module changes (byte identical)
MODS = SG11_NEW + SG11_CHANGED
lines = []
P = lines.append
summ = [l for l in log.splitlines() if l.startswith("SG-")]
P(f"# SG-30 完整类型附录（自动生成自 `{path}`）\n")
P("审计结论行：\n")
for l in summ:
    P(f"- `{l}`")
P("")
P("省略号分类规则（由 `#sg_audit` 逐常量计算）：默认打印含 `⋯` 时，以 `pp.deepTerms true`、大 `pp.maxSteps` 重印；"
  "重印与默认打印不同即判定默认打印有**深层项（命题/数据）截断**，并在下文第 2 节给出深层完整打印；"
  "深层打印中剩余的 `⋯` 为**证明参数**（`pp.proofs`）；再加 `pp.proofs true` 的第三次打印必须不含 `⋯`（`fullPrint=0`），否则审计失败。\n")
missing = []
P(f"## 1. SG-30 新增 {len(SG11_NEW)} 个模块与有代码改动的 {len(SG11_CHANGED)} 个既有模块的全部公开声明\n")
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
n_ap = sum(1 for l in open('audit/SG30Audit.lean', encoding='utf-8')
           if l.startswith('-- no #print axioms request'))
P(f"## 3. 审计日志尾段原文（`[dep-mod]`/`[dep-reuse]`/`SG-DEP`/`SG-DEP-PRIVATE`/`SG-REG-INPUT`；SG-30 名称不含撇号的全部 {n_ax} 个声明的 `#print axioms`（名称含撇号的 {n_ap} 个声明不发请求，其公理见各自 `#sg_audit` 条目）；SG-30 的纯构造与透明具名块（`pw3`、`PW3Props`、`FamilyStayIn`、`ConjugateScaleProps`、三个建设/排除根、`SpliceNoInteriorConjugate`、`MainRoot30` 与七个控制目标；下列沿用文字中的 SG-29 名称为历史模板：`LengthMaxIn`、`threeSplice`、`CornerSurgeryProps`、`MaxForcesProportionalProps`、`geodesicShift`、`geodesicTheta`、`GeodesicSpliceRigidityProps`、`MainRoot`，控制输入 `tlA`/`tlB`/`tlChain`/`nlA`/`nlB`/`nlChain`/`nlParam`/`npt`/`tcA`/`tcB`/`tcChain` 与五个控制目标、P0 两条）的深层 `#print`；"
  "§4 角点手术、§5 正比例、§6 仿射拼接刚性、重参工具，以及 §7.1/§7.2/§7.3 控制与关键控制引理的 `pp.all` 类型）\n")
P(f"该段共 {n_el} 处 `⋯`（若非 0，均出现在结构体打印器输出中，为证明参数；SG-04 附录已给出相应构造子的 `pp.all`+`pp.proofs` 完整类型）。\n")
P("```text\n" + tail.rstrip() + "\n```\n")
ok = all(any(l.startswith(k) for l in summ) for k in ("SG-AUDIT PASS", "SG-AUDIT-LOCAL PASS", "SG-DEP PASS", "SG-DEP-PRIVATE PASS"))
if missing:
    P(f"缺少条目的模块：{missing}")
sys.stdout.write("\n".join(lines) + "\n")
sys.exit(0 if ok and not missing else 1)
