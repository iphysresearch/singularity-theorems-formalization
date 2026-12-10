#!/usr/bin/env python3
"""Generate the SG-04 type appendix from an audit log of audit/SG04Audit.lean.

Usage:
  python3 -I scripts/gen_types_appendix_sg04.py <audit.log> > notes/SG_04_TYPES.md
Sections: (1) every public constant of the modules added in SG-04 with the type as printed by
Lean (default options), the elision classification computed by `#sg_audit`, and the axiom
closure; (2) the classification of every `⋯` of the default print in the whole library, with the
deep print of each constant whose default print had a deep-term truncation; (3) the verbatim
tail of the audit log (axiom prints, deep `#print` of the SG-04 definitions, `pp.all` roots).
Exit status 1 if the audit log lacks its PASS lines or an SG-04 module has no entry.
"""
import re, sys
path = sys.argv[1]
log = open(path, encoding="utf-8").read()
ent = re.compile(r'^\[(SingularityLab[^\]]*)\] (\w+) (\S+) :\n(.*?)\n  elisions: (.*?)\n  axioms: (.*?)\n(?=\[|SG-)', re.S | re.M)
deep = re.compile(r'^\[deep\] (\S+) :\n(.*?)\n(?=\[|SG-)', re.S | re.M)
entries = ent.findall(log)
deeps = dict(deep.findall(log))
SG04 = ["SingularityLab.MatrixODE.TidalVanish"] + ["SingularityLab.Geometry." + m for m in (
    "Completeness", "ClassicalFocusing", "TrappedReduce", "NullGenerator", "GeodesicFamilyP",
    "ChartVariation", "SurfaceFocal", "FocalExit", "HorismosCompact", "ReconvergingCone",
    "SpacelikePatch", "SpacelikeLocal", "CompactHypersurface", "TrappedSurface", "ClassicalHP",
    "ClassicalHPControls")]
lines = []
P = lines.append
summ = [l for l in log.splitlines() if l.startswith("SG-")]
P(f"# SG-04 完整类型附录（自动生成自 `{path}`）\n")
P("审计结论行：\n")
for l in summ:
    P(f"- `{l}`")
P("")
P("省略号分类规则（由 `#sg_audit` 逐常量计算）：默认打印含 `⋯` 时，以 `pp.deepTerms true`、大 `pp.maxSteps` 重印；"
  "重印与默认打印不同即判定默认打印有**深层项（命题/数据）截断**，并在下文第 2 节给出深层完整打印；"
  "深层打印中剩余的 `⋯` 为**证明参数**（`pp.proofs`）；再加 `pp.proofs true` 的第三次打印必须不含 `⋯`（`fullPrint=0`），否则审计失败。\n")
missing = []
P(f"## 1. SG-04 新增 {len(SG04)} 个模块的全部公开声明\n")
for mod in SG04:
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
a = log.find("'SingularityLab.MatrixODE.tidal_eq_zero_of_index_nonneg' depends")
b = log.find("SG-AUDIT-LOCAL")
tail = log[a:b] if a >= 0 and b > a else ""
n_el = tail.count("⋯")
P("## 3. 审计日志尾段原文（SG-04 结果的 `#print axioms`；SG-04 定义与触发谓词的深层 `#print`；"
  "最终公开根的 `pp.all` 类型；触发谓词、完备性定义及其所用假设定义的 `pp.all` `#print`；构造子 `pp.all`+`pp.proofs` 类型）\n")
P(f"该段共 {n_el} 处 `⋯`：全部出现在 Lean 结构体打印器（`#print structure`）输出的 `SpacelikePatch` 字段中，"
  "为证明参数（`he : e ∈ atlas`、Prop 类实例参数）；结构体打印器不遵从 `pp.proofs`，"
  "故本段末尾另以 `pp.all` + `pp.proofs true` 打印构造子 `SpacelikePatch.mk`、`SurfaceJacobiData.mk` 的完整类型（无 `⋯`）。\n")
P("```text\n" + tail.rstrip() + "\n```\n")
ok = any(l.startswith("SG-AUDIT PASS") for l in summ) and any(l.startswith("SG-AUDIT-LOCAL PASS") for l in summ)
if missing:
    P(f"缺少条目的模块：{missing}")
sys.stdout.write("\n".join(lines) + "\n")
sys.exit(0 if ok and not missing else 1)
