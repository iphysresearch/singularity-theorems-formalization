#!/usr/bin/env python3
"""Generate the SG-19 type appendix from an audit log of audit/SG19Audit.lean (copy of the frozen
gen_types_appendix_sg18.py; module list and the section-3 heading are rewritten for the SG-19
content, so no SG-18 scientific wording is carried over).

Usage:
  python3 -I scripts/gen_types_appendix_sg19.py <audit.log> > notes/SG_19_TYPES.md
(the generator writes to stdout; the redirection is what creates the appendix file)
Sections: (1) every public constant of the modules added or changed in SG-19 with the type as printed by
Lean (default options), the elision classification computed by `#sg_audit`, and the axiom
closure; (2) the classification of every `⋯` of the default print in the whole library, with the
deep print of each constant whose default print had a deep-term truncation; (3) the verbatim
tail of the audit log (dependency check, axiom prints, deep `#print` of the SG-19 definitions and C1 targets,
`pp.all` roots and unfolded definitions).
Exit status 1 if the audit log lacks its PASS lines or a listed module has no entry.
"""
import re, sys
path = sys.argv[1]
log = open(path, encoding="utf-8").read()
ent = re.compile(r'^\[(SingularityLab[^\]]*)\] (\w+) (\S+) :\n(.*?)\n  elisions: (.*?)\n  axioms: (.*?)\n(?=\[|SG-)', re.S | re.M)
deep = re.compile(r'^\[deep\] (\S+) :\n(.*?)\n(?=\[|SG-)', re.S | re.M)
entries = ent.findall(log)
deeps = dict(deep.findall(log))
SG11_NEW = ["SingularityLab.Geometry.C2SpacetimeDefs", "SingularityLab.Geometry.C2SpacetimeBridgeDefs",
            "SingularityLab.Geometry.C2TwoChartDefs", "SingularityLab.Geometry.SG19Spec",
            "SingularityLab.Geometry.SG18ControlCompletion", "SingularityLab.Geometry.C2Spacetime",
            "SingularityLab.Geometry.C2SpacetimeBridge", "SingularityLab.Geometry.C2TwoChart"]
SG11_CHANGED = []  # SG-19: no pre-existing module changes (byte identical)
MODS = SG11_NEW + SG11_CHANGED
lines = []
P = lines.append
summ = [l for l in log.splitlines() if l.startswith("SG-")]
P(f"# SG-19 完整类型附录（自动生成自 `{path}`）\n")
P("审计结论行：\n")
for l in summ:
    P(f"- `{l}`")
P("")
P("省略号分类规则（由 `#sg_audit` 逐常量计算）：默认打印含 `⋯` 时，以 `pp.deepTerms true`、大 `pp.maxSteps` 重印；"
  "重印与默认打印不同即判定默认打印有**深层项（命题/数据）截断**，并在下文第 2 节给出深层完整打印；"
  "深层打印中剩余的 `⋯` 为**证明参数**（`pp.proofs`）；再加 `pp.proofs true` 的第三次打印必须不含 `⋯`（`fullPrint=0`），否则审计失败。\n")
missing = []
P(f"## 1. SG-19 新增 {len(SG11_NEW)} 个模块与有代码改动的 {len(SG11_CHANGED)} 个既有模块的全部公开声明\n")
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
P(f"## 3. 审计日志尾段原文（`[dep-mod]`/`[dep-reuse]`/`SG-DEP`/`SG-DEP-PRIVATE`/`SG-REG-INPUT`；SG-19 全部 {n_ax} 个声明的 `#print axioms`；SG-19 输入定义（`LorentzSpacetimeC2`、`transitionChart`、`IsSpacetimeGeodesic`、`met`、`gA`、`IsMaximalSpacetimeGeodesic`、旧层降阶 `LorentzSpacetime.toC2`）与 16 个 C1 目标 Prop 的完整 `#print`；"
  "一般跨图测地线（germ、overlap 四律、chart 独立、速度/范数、局部存在、共同区间唯一、最大延拓）、旧 smooth 单向桥、SG-18 两条补证与两图控制/边界负控制的 `pp.all` 类型）\n")
P(f"该段共 {n_el} 处 `⋯`（若非 0，均出现在结构体打印器输出中，为证明参数；SG-04 附录已给出相应构造子的 `pp.all`+`pp.proofs` 完整类型）。\n")
P("```text\n" + tail.rstrip() + "\n```\n")
ok = all(any(l.startswith(k) for l in summ) for k in ("SG-AUDIT PASS", "SG-AUDIT-LOCAL PASS", "SG-DEP PASS", "SG-DEP-PRIVATE PASS"))
if missing:
    P(f"缺少条目的模块：{missing}")
sys.stdout.write("\n".join(lines) + "\n")
sys.exit(0 if ok and not missing else 1)
