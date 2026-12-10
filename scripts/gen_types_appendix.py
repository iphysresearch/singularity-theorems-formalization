#!/usr/bin/env python3
"""Generate the full-type appendix of the SG-01 review packet from an audit log.

Usage: python3 -I scripts/gen_types_appendix.py logs/<run>/audit.log > notes/SG_01_TYPES.md
Every public SingularityLab.* constant printed by `#sg_audit` is emitted (kind, module,
full pretty-printed type, axiom closure), in audit order.
"""
import re, sys
log = open(sys.argv[1], encoding="utf-8").read()
pat = re.compile(r'\[(SingularityLab[^\]]*)\] (\w+) (SingularityLab\.\S+) :\n(.*?)\n  axioms: (.*?)\n', re.S)
entries = pat.findall(log)
print(f"# SG-01 完整类型附录（自动生成自 `{sys.argv[1]}`）\n")
print(f"共 {len(entries)} 个公开声明；类型为 Lean 实际打印，不是手抄。\n")
for mod, kind, name, ty, ax in entries:
    print(f"#### `{name}`\n\n{kind}；模块 `{mod}`；公理 {ax.strip()}\n\n```lean\n{ty}\n```\n")
summary = re.search(r'SG-AUDIT (PASS|FAIL)[^\n]*', log)
print(f"审计结论行：`{summary.group(0) if summary else 'MISSING'}`")
