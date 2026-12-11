#!/usr/bin/env python3
"""Import closure of the SingularityLab root module (project modules only), from source imports.

Usage: python3 -I scripts/sg02_closure.py [root-file]   (prints one module per line, topological order)
"""
import os, re, sys
root = sys.argv[1] if len(sys.argv) > 1 else "SingularityLab.lean"
base = os.path.dirname(os.path.abspath(root))
def path(mod): return os.path.join(base, *mod.split(".")) + ".lean"
def imports(p):
    return [m for m in re.findall(r'^import\s+(\S+)', open(p, encoding="utf-8").read(), re.M)
            if m.startswith("SingularityLab")]
order, seen = [], set()
def visit(mod, p):
    if mod in seen: return
    seen.add(mod)
    for m in imports(p): visit(m, path(m))
    order.append(mod)
visit("SingularityLab", root)
for m in order: print(m)
