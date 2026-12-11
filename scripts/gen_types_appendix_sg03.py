#!/usr/bin/env python3
"""Generate the SG-03 type appendix from an audit log of audit/SG03Audit.lean.

Usage:
  python3 -I scripts/gen_types_appendix_sg03.py <audit.log> > notes/SG_03_TYPES.md
Lists every public constant of the modules added in SG-03 (checkpoints 03A–03D), with
the complete type and axiom closure as printed by Lean in `#sg_audit`.
"""
import re, sys
log = open(sys.argv[1], encoding="utf-8").read()
pat = re.compile(r'\[(SingularityLab[^\]]*)\] (\w+) (SingularityLab\.\S+) :\n(.*?)\n  axioms: (.*?)\n(?=\[SingularityLab|SG-AUDIT)', re.S)
entries = pat.findall(log)
CLOSEOUT = ["SingularityLab.Geometry." + m for m in (
    "CausalCurve", "ChartCausal", "CausalBridge", "LocalNormal", "LocalCausal", "LocalCausalChart",
    "CausalSets", "GeodesicCausal", "StrongCausal", "MaxGeodesic", "ChronStrong", "GeodesicInext", "CausalRay",
    "QuasiLimit", "CauchyHorizon", "FutureTrappedCurve", "CausalLine", "HawkingPenrose")]
sel = [e for e in entries if e[0] in CLOSEOUT]
present = sorted({e[0] for e in sel})
print(f"# SG-03 完整类型附录（自动生成自 `{sys.argv[1]}`）\n")
print(f"SG-03 新增 {len(CLOSEOUT)} 个模块（出现 {len(present)} 个）中共 {len(sel)} 个公开声明；类型为 Lean 实际打印。\n")
missing = [m for m in CLOSEOUT if m not in present]
print(f"未出现的模块：{missing if missing else '无'}。\n")
for mod in CLOSEOUT:
    group = [e for e in sel if e[0] == mod]
    if not group:
        continue
    print(f"## 模块 `{mod}`（{len(group)} 项）\n")
    for _, kind, name, ty, ax in group:
        print(f"#### `{name}`\n\n{kind}；公理 {ax.strip()}\n\n```lean\n{ty}\n```\n")
MODIFIED = ["SingularityLab.Geometry." + m for m in ("NonMaximal", "ConjugateNonMax", "NullNonMax")]
add = [e for e in entries if e[0] in MODIFIED and "_c1" in e[2]]
print(f"## SG-02 模块中 SG-03 新增的 C¹ 加强版声明（{len(add)} 项；原定理陈述不变）\n")
for _, kind, name, ty, ax in add:
    print(f"#### `{name}`\n\n{kind}；公理 {ax.strip()}\n\n```lean\n{ty}\n```\n")
summary = re.search(r'SG-AUDIT (PASS|FAIL)[^\n]*', log)
print(f"审计结论行：`{summary.group(0) if summary else 'MISSING'}`")
