#!/usr/bin/env python3
"""Generate SG-02 type appendices from an audit log of audit/SG02Audit.lean.

Usage:
  python3 -I scripts/gen_types_appendix_sg02.py <audit.log> all      > notes/SG_02_TYPES.md
  python3 -I scripts/gen_types_appendix_sg02.py <audit.log> selected > notes/SG_02_SELECTED_TYPES.md
`all`: every public constant of the SG-02 modules (SG-01 frozen modules are listed in SG_01_TYPES.md).
`selected`: the declarations whose complete types the SG-02 task asks to print (interval endpoints,
maximality, null quotient, focal boundary conditions), in the order given below.
"""
import re, sys
log = open(sys.argv[1], encoding="utf-8").read()
mode = sys.argv[2]
pat = re.compile(r'\[(SingularityLab[^\]]*)\] (\w+) (SingularityLab\.\S+) :\n(.*?)\n  axioms: (.*?)\n(?=\[SingularityLab|SG-AUDIT)', re.S)
entries = pat.findall(log)
FROZEN = ("SingularityLab.Scalar.BudgetFocusing", "SingularityLab.Scalar.ClassicalLimit",
          "SingularityLab.Scalar.Example", "SingularityLab.Scalar.ThetaBridge",
          "SingularityLab.Env.AutoImplicitOff")
SELECTED = [
 # interval endpoints / local budget
 "SingularityLab.Scalar.budget_no_positive", "SingularityLab.Scalar.budget_focusing_local",
 "SingularityLab.MatrixODE.matrix_budget_focusing",
 "SingularityLab.Geometry.LorentzMetric.focusing_timelike", "SingularityLab.Geometry.LorentzMetric.focusing_null",
 "SingularityLab.Geometry.LorentzMetric.conjugate_of_budget", "SingularityLab.Geometry.LorentzMetric.conjugate_of_budget_null",
 "SingularityLab.Geometry.LorentzMetric.focal_of_budget", "SingularityLab.Geometry.LorentzMetric.focal_of_index_neg",
 "SingularityLab.Geometry.LorentzMetric.IsConjugate", "SingularityLab.Geometry.LorentzMetric.IsFocal",
 "SingularityLab.MatrixODE.index_nonneg_point_source", "SingularityLab.Geometry.LorentzMetric.conjugate_of_index_neg",
 # maximality
 "SingularityLab.Geometry.LorentzMetric.IsMaximalGeodesic", "SingularityLab.Geometry.LorentzMetric.exists_maximal_geodesic",
 "SingularityLab.Geometry.LorentzMetric.IsGeodesic.eqOn", "SingularityLab.Geometry.Minkowski.maximal_timeline",
 # null quotient
 "SingularityLab.Geometry.IsLorentzian.nonneg_of_perp_null", "SingularityLab.Geometry.IsLorentzian.eq_smul_of_perp_null",
 "SingularityLab.Geometry.IsLorentzian.pos_of_perp_null_not_mem", "SingularityLab.Geometry.IsLorentzian.screen_form_well_defined",
 "SingularityLab.Geometry.LorentzMetric.riem_null_well_defined", "SingularityLab.Geometry.LorentzMetric.tidal_trace_null",
 "SingularityLab.Geometry.LorentzMetric.frameChange_null", "SingularityLab.Geometry.LorentzMetric.degenerate_null",
 "SingularityLab.Geometry.LorentzMetric.conjugate_of_det_zero_null",
 "SingularityLab.Geometry.LorentzMetric.indexIntegrandGeom_quotient", "SingularityLab.Geometry.LorentzMetric.indexGeom_quotient",
 "SingularityLab.Geometry.LorentzMetric.conjugate_of_index_neg_null_quot",
 # focal boundary conditions
 "SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.weingarten_secondFF",
 "SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.normal_variation_data",
 "SingularityLab.Geometry.LorentzMetric.wronskian_focal", "SingularityLab.Geometry.LorentzMetric.theta_focal",
 "SingularityLab.Geometry.LorentzMetric.focal_of_det_zero",
 "SingularityLab.Geometry.LorentzMetric.wronskian_point_source", "SingularityLab.Geometry.LorentzMetric.conjugate_of_det_zero",
]
if mode == "all":
    sel = [e for e in entries if e[0] not in FROZEN]
    print(f"# SG-02 完整类型附录（自动生成自 `{sys.argv[1]}`）\n")
    print(f"SG-02 新增模块中共 {len(sel)} 个公开声明（SG-01 冻结模块见 `SG_01_TYPES.md`）；类型为 Lean 实际打印。\n")
else:
    byname = {e[2]: e for e in entries}
    sel = [byname[n] for n in SELECTED if n in byname]
    missing = [n for n in SELECTED if n not in byname]
    print(f"# SG-02 指定声明完整类型（区间端点、最大性、类光商、焦点边界；自动生成自 `{sys.argv[1]}`）\n")
    print(f"共 {len(sel)} 项；缺失 {missing if missing else '无'}。\n")
for mod, kind, name, ty, ax in sel:
    print(f"#### `{name}`\n\n{kind}；模块 `{mod}`；公理 {ax.strip()}\n\n```lean\n{ty}\n```\n")
summary = re.search(r'SG-AUDIT (PASS|FAIL)[^\n]*', log)
print(f"审计结论行：`{summary.group(0) if summary else 'MISSING'}`")
