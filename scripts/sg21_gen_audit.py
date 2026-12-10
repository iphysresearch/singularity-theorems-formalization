"""SG-21: assemble audit/SG21Audit.lean (new file scripts/sg21_gen_audit.py, derived from the SG-20
generator; the frozen SG-20 generator stays unchanged).  Helpers (`open Lean Elab Command Meta` .. end of
`sgDepsPrefix`) are copied verbatim from audit/SG16Audit.lean (unchanged since SG-15, also used by
SG-17/18/19/20); the `#print axioms` list covers every declaration of the sixteen SG-21 modules whose name
has no apostrophe, read from the sources.
usage: python3 -I scripts/sg21_gen_audit.py > audit/SG21Audit.lean"""
import re, sys
ROOT = "."
a16 = open(f"{ROOT}/audit/SG16Audit.lean", encoding="utf-8").read().split("\n")
start = a16.index("open Lean Elab Command Meta")
end = next(i for i, l in enumerate(a16) if l.startswith("open SingularityLab.Geometry in"))
helpers = "\n".join(a16[start:end]).rstrip() + "\n"
ANA_M = ["Analysis/C1FlowGronwall", "Analysis/C1FlowLocal", "Analysis/C1FlowVar", "Analysis/C1Flow"]
DEFS_M = ["Geometry/C2FlowDefs"]
CORE_M = ["Geometry/" + m for m in ["C2PhaseFlow", "C2PhaseSpacetime", "C2PhaseVariation",
          "C2JacobiRealize", "C2PhaseMain"]]
CTL_M = ["Geometry/" + m for m in ["C2TwoChartFlowDefs", "C2TwoChartFlowCtl", "C2TwoChartFlowPos",
         "C2TwoChartFlowVel", "C2TwoChartFlowNeg"]]
SPEC_M = ["Geometry/SG21Spec"]
MODS = ANA_M + DEFS_M + CORE_M + CTL_M + SPEC_M
names = []; byMod = {}; kind = {}
for m in MODS:
    stack = []; byMod[m] = []
    for line in open(f"{ROOT}/SingularityLab/{m}.lean", encoding="utf-8"):
        mm = re.match(r"^namespace (\S+)", line)
        if mm: stack.append(mm.group(1)); continue
        mm = re.match(r"^end (\S+)\s*$", line)
        if mm and stack and stack[-1] == mm.group(1): stack.pop(); continue
        mm = re.match(r"^(?:@\[[^\]]*\] )?(?:private )?(?:protected )?(?:noncomputable )?"
                      r"(theorem|def|lemma|abbrev|structure|instance) (\S+)", line)
        if mm and mm.group(2) != ":":
            n = ".".join(stack + [mm.group(2)]); names.append(n); byMod[m].append(n)
            kind[n] = mm.group(1)
assert len(names) == len(set(names)), "duplicate names"
assert all(n.startswith("SingularityLab.") for n in names)
G = "SingularityLab.Geometry."
AN = "SingularityLab.Analysis."
ST = G + "LorentzSpacetimeC2."
C = G + "LorentzMetricC2."
TC = G + "TwoChart."
SP = G + "SG21Spec."
LS = G + "LorentzSpacetime."
def grp(ms): return [n for m in ms for n in byMod[m]]
anaNames = grp(ANA_M); defNames = grp(DEFS_M); coreGeo = grp(CORE_M); ctlNames = grp(CTL_M)
specNames = grp(SPEC_M)
coreNames = anaNames + defNames + coreGeo
assert sorted(coreNames + ctlNames + specNames) == sorted(names)
coreDefs = [C + "phaseDom", C + "IsC1PhaseFlow"] + [G + n for n in ["initDeriv", "varPos", "varVel",
    "phaseCurve", "phaseRead", "varField"]]
for d in coreDefs: assert d in defNames, d
ctlDefs = [TC + n for n in ["famT", "famN", "zT", "zN", "zV", "Bint", "famL"]]
for d in ctlDefs: assert d in ctlNames, d
specs = [SP + n for n in ["SprayDerivative", "LocalPhaseFlow", "ChartVariation", "PhaseChart",
    "VariationJacobi", "JacobiRealization", "ControlPosition", "ControlCorrection", "ControlVelocity",
    "NegativeSpray", "NegativeLinear"]]
assert sorted(specs) == sorted(specNames), sorted(specNames)
coreHead = [G + n for n in ["spray_derivative", "local_phase_flow", "chart_variation",
    "phase_chart", "variation_jacobi", "jacobi_realization"]]
coreKey = [C + "exists_localPhaseFlow", ST + "jacobiRealization"]
coreMore = [AN + "exists_c1_flow", AN + "exists_localFlowData", AN + "LocalFlowData.hasFDerivAt_data",
    AN + "LocalFlowData.deriv_estimate", AN + "LocalFlowData.contDiffOn_flow",
    AN + "LocalFlowData.hasFDerivAt_joint", AN + "LocalFlowData.continuousOn_Y",
    AN + "LocalFlowData.eqOn_of_solution", C + "sprayDeriv", C + "variation_of_flow",
    C + "jacobi_algebra", ST + "variationJacobi_of_flow", ST + "phaseRead_contDiffAt",
    ST + "vel_phaseCurve_init", ST + "isJacobiAlong_congr_curve"]
for h in coreHead + coreKey + coreMore: assert h in coreNames, h
ctlHead = [TC + n for n in ["control_position", "control_correction", "control_velocity",
    "negative_spray", "negative_linear"]]
headline = coreHead + coreKey + coreMore + ctlHead + [TC + n for n in ["bField_isJacobi",
    "physLine_isSpacetimeGeodesic", "flow_line_eMinus", "flow_translation", "famL_not_geodesic",
    "residual", "spray_time", "vel_H_symm"]]
for h in headline: assert h in names, h
assert len(headline) == len(set(headline))
prodThms = [n for n in names if kind[n] in ("theorem", "lemma")]
# metric-independent frozen tools the core may reuse (contract §2: list them)
reuse = [G + n for n in ["transition", "transition_contDiffOn", "transition_contDiffAt",
    "transition_isInvertible", "transition_apply", "transition_apply_chart",
    "mem_transition_source", "transition_comp_eventuallyEq", "trD", "trD_comp", "trD_self",
    "trD_inv", "trD_injective", "rep", "pref", "rep_pref", "pref_rep", "rep_chartAt", "rep_add",
    "rep_smul", "rep_eventuallyEq", "differentiableAt_rep", "differentiableAt_fderiv_transition",
    "continuousAt_rep", "vel", "CurveDiffAt", "eventually_mem_source", "chart_curve_eventuallyEq",
    "hasDerivAt_chart", "differentiableAt_chart", "curveDiffAt_of_chart", "deriv_chart",
    "vel_congr", "rep_congr", "subset_of_open_closed", "isPreconnected_inter_real", "glue_exists",
    "linear_eventuallyEq", "dual_linearIndependent", "dualBasis", "dualBasis_apply", "dual_repr",
    "dual_expand", "dual_trace"]]

def L(xs): return "[" + ",\n    ".join("``" + x for x in xs) + "]"
def LN(xs): return "[" + ",\n    ".join("`" + x for x in xs) + "]"
modsL = ",\n    ".join("`SingularityLab." + m.replace("/", ".") for m in MODS)
P = "SingularityLab.Geometry."
anaAllowed = ["SingularityLab.Analysis." + m for m in ["LinearODE", "C1FlowGronwall", "C1FlowLocal",
    "C1FlowVar", "C1Flow"]]
coreAllowed = [P + m for m in ["Lorentz", "LeviCivita", "C2Defs", "C2Metric", "C2Curvature",
    "C2Geodesic", "C2ChartDefs", "C2Chart", "C2SpacetimeDefs", "C2Spacetime", "C2AlongDefs",
    "C2AlongLocal", "LorentzFrameAlg", "C2Along", "C2AlongFrame", "C2AlongMain", "C2FlowDefs",
    "C2PhaseFlow", "C2PhaseSpacetime", "C2PhaseVariation", "C2JacobiRealize", "C2PhaseMain"]] + \
    anaAllowed + ["SingularityLab.MatrixODE.Calculus", "SingularityLab.MatrixODE.Riccati"]
reuseMods = [P + m for m in ["Spacetime", "Along", "AlongODE", "Frame"]]
ctlExtra = [P + m for m in ["C2TwoChartDefs", "C2TwoChart", "C2ExampleDefs", "C2Example",
    "C2TwoChartFieldDefs", "C2TwoChartPhys", "C2TwoChartPara", "C2TwoChartCov", "C2TwoChartNull",
    "C2TwoChartPair", "C2TwoChartTFrame", "C2TwoChartNFrame", "C2TwoChartJField",
    "C2TwoChartJacobi", "C2TwoChartMatrix", "C2TwoChartControl"]] + \
    ["SingularityLab." + m.replace("/", ".") for m in CTL_M]
ctlBanned = [P + m for m in ["ChartChange", "GeodesicFlow", "GeodesicFamily", "GeodesicFamilyP",
    "ExpMap", "Jacobi", "AlongFrame", "C2SpacetimeBridgeDefs", "C2SpacetimeBridge", "C2ChartBridge",
    "C2AlongBridge", "HawkingPenrose", "ClassicalHP"]] + ["SingularityLab.Analysis.FlowSmooth",
    "SingularityLab.Analysis.Nemytskii", "SingularityLab.Analysis.ParamIntegral"]
pos = [(G + "local_phase_flow", C + "exists_localPhaseFlow"),
       (C + "exists_localPhaseFlow", AN + "exists_c1_flow"),
       (C + "exists_localPhaseFlow", C + "contDiffOn_geodesicField"),
       (AN + "exists_c1_flow", AN + "LocalFlowData.hasFDerivAt_data"),
       (AN + "exists_c1_flow", AN + "LocalFlowData.contDiffOn_flow"),
       (AN + "exists_c1_flow", AN + "LocalFlowData.eqOn_of_solution"),
       (AN + "LocalFlowData.hasFDerivAt_data", AN + "LocalFlowData.deriv_estimate"),
       (AN + "LocalFlowData.deriv_estimate", AN + "norm_le_sym"),
       (AN + "LocalFlowData.Y_estimate", AN + "norm_le_sym"),
       (AN + "exists_localFlowData", AN + "exists_linearODE_Icc"),
       (AN + "exists_localFlowData", AN + "exists_local_setup"),
       (AN + "exists_local_setup", AN + "exists_flow_mem_closedBall"),
       (G + "chart_variation", C + "variation_of_flow"),
       (C + "variation_of_flow", C + "isJacobiField_of_sys"),
       (C + "variation_of_flow", C + "jacobi_algebra"),
       (C + "variation_of_flow", C + "sprayDeriv"),
       (G + "variation_jacobi", ST + "variationJacobi_of_flow"),
       (ST + "variationJacobi_of_flow", ST + "isJacobiAlong_iff_chart"),
       (ST + "variationJacobi_of_flow", ST + "rep_covDA"),
       (G + "phase_chart", ST + "phaseRead_contDiffAt"),
       (G + "jacobi_realization", ST + "jacobiRealization"),
       (ST + "jacobiRealization", ST + "IsSpacetimeGeodesic.eqOn"),
       (ST + "jacobiRealization", ST + "IsJacobiAlong.eqOn₂"),
       (ST + "jacobiRealization", ST + "variationJacobi_of_flow"),
       (TC + "control_position", C + "exists_localPhaseFlow"),
       (TC + "control_position", TC + "tJ_isJacobi"),
       (TC + "control_correction", ST + "rep_covDA"),
       (TC + "control_velocity", ST + "variationJacobi_of_flow"),
       (TC + "control_velocity", ST + "IsJacobiAlong.eqOn₂"),
       (TC + "control_velocity", TC + "bField_isJacobi"),
       (TC + "negative_spray", C + "contDiffAt_geodesicField"),
       (TC + "negative_linear", ST + "IsSpacetimeGeodesic.chart_Ioo"),
       (C + "sprayDeriv", C + "differentiableAt_Γ")]
for a, b in pos: assert a in names, a

posL = ",\n    ".join("(``" + a + ", ``" + b + ")" for a, b in pos)

dep = f'''open SingularityLab.Geometry in
elab "#sg21_dep_check" : command => do
  let env ← getEnv
  let mods : List Name := [{modsL}]
  let mut counts : List (Name × Nat) := []
  for m in mods do
    if !env.header.moduleNames.contains m then
      throwError m!"SG-DEP FAIL: target module {{m}} is not in the import closure"
    let i := (env.header.moduleNames.findIdx? (· == m)).getD 0
    let n := env.header.moduleData[i]!.constNames.size
    if n == 0 then throwError m!"SG-DEP FAIL: target module {{m}} declares nothing"
    counts := counts ++ [(m, n)]
  let modOf : Name → Option Name := fun n =>
    (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  -- (1a) the analysis layer (C1Flow*) reaches no geometry at all: project dependencies only
  -- inside the continuous-coefficient linear ODE and its own four modules
  let anaAllowedMods : List Name := {LN(anaAllowed)}
  let anaAll : List Name := {L(anaNames)}
  for r in anaAll do
    let (ds, _, _) := sgDepsMod env r
    for n in ds.toList do
      if sgProjConst env n then
        match modOf n with
        | some m =>
          unless anaAllowedMods.contains m do
            throwError m!"SG-DEP FAIL: analysis constant {{r}} reaches {{n}} from {{m}}"
        | none => throwError m!"SG-DEP FAIL: analysis constant {{r}} reaches audit-local {{n}}"
  -- (1b) the geometric core may reach only: the pointwise Lorentz algebra / Koszul helpers, the
  -- SG-17 `C²` layer, the SG-18 covariance layer, the SG-19 space-time core, the SG-20 core, the
  -- SG-21 input definitions and core, the analysis layer, the matrix-ODE vocabulary, and -- from the
  -- frozen smooth modules `Spacetime`/`Along`/`AlongODE`/`Frame` -- ONLY the listed
  -- metric-independent tools (never the smooth flow, Nemytskii, old smooth/C³ Jacobi variations)
  let coreAllowedMods : List Name := {LN(coreAllowed)}
  let reuseMods : List Name := {LN(reuseMods)}
  let reuse : List Name := {L(reuse)}
  let coreAll : List Name := {L(coreNames)}
  let ctlAll : List Name := {L(ctlNames)}
  let specAll : List Name := {L(specNames)}
  let mut reusedCore : NameSet := {{}}
  let mut frozenCore : NameSet := {{}}
  for r in coreAll do
    let (ds, _, _) := sgDepsMod env r
    for bad in [``LorentzMetric, ``LorentzSpacetime] do
      if ds.contains bad then
        throwError m!"SG-DEP FAIL: core constant {{r}} reaches the smooth object {{bad}}"
    for n in ds.toList do
      if sgProjConst env n then
        match modOf n with
        | some m =>
          if reuseMods.contains m then
            unless reuse.any (·.isPrefixOf n) do
              throwError m!"SG-DEP FAIL: core constant {{r}} reaches non-reuse frozen {{n}} from {{m}}"
            reusedCore := reusedCore.insert n
          else
            unless coreAllowedMods.contains m do
              throwError m!"SG-DEP FAIL: core constant {{r}} reaches {{n}} from {{m}}"
            if m == `{P}Lorentz || m == `{P}LeviCivita then frozenCore := frozenCore.insert n
        | none => throwError m!"SG-DEP FAIL: core constant {{r}} reaches audit-local {{n}}"
  -- (2) controls: core + SG-17/18/19/20 layers + their targets (StrictC2, TwoChart, SG-20 two-chart
  -- control modules) + reuse list; never the smooth space-time, chart-change, old smooth/C³
  -- Jacobi/AlongFrame, smooth flow/Nemytskii/exp, HP or bridge
  let ctlBannedMods : List Name := {LN(ctlBanned)}
  let ctlExtraMods : List Name := {LN(ctlExtra)}
  for r in ctlAll do
    let (ds, _, _) := sgDepsMod env r
    if ds.contains ``LorentzSpacetime || ds.contains ``LorentzMetric then
      throwError m!"SG-DEP FAIL: control constant {{r}} reaches the smooth layer"
    for n in ds.toList do
      if sgProjConst env n then
        match modOf n with
        | some m =>
          if ctlBannedMods.contains m then
            throwError m!"SG-DEP FAIL: control constant {{r}} reaches {{n}} from {{m}}"
          if reuseMods.contains m then
            unless reuse.any (·.isPrefixOf n) do
              throwError m!"SG-DEP FAIL: control constant {{r}} reaches non-reuse frozen {{n}} from {{m}}"
          let ok := coreAllowedMods.contains m || reuseMods.contains m || ctlExtraMods.contains m
          unless ok do throwError m!"SG-DEP FAIL: control constant {{r}} reaches {{n}} from {{m}}"
        | none => throwError m!"SG-DEP FAIL: control constant {{r}} reaches audit-local {{n}}"
  -- (3) no SG-21 production theorem is stored in an input definition or in a C1 target
  let prodThms : List Name := {L(prodThms)}
  for r in {L(coreDefs + ctlDefs)} ++ specAll do
    let (ds, _, _) := sgDepsMod env r
    let hits := prodThms.filter fun n => ds.contains n
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: definition/target {{r}} reaches the production theorem {{hits}}"
  -- (4) structure inputs unchanged: exactly the seven geometric fields of LorentzSpacetimeC2
  let fs := getStructureFields env ``LorentzSpacetimeC2
  unless fs == #[`metric, `domain, `compat, `timeField, `timeField_timelike, `timeField_cont,
      `timeField_compat] do
    throwError m!"SG-DEP FAIL: LorentzSpacetimeC2 fields {{fs}}"
  -- (5) positive controls: the general theorems really call the C¹ flow / Grönwall / first
  -- variation layers and the SG-19/SG-20 uniqueness and chart dictionary; the controls call the
  -- general SG-21 theorems
  let pos : List (Name × Name) := [{posL}]
  for (r, f) in pos do
    let (ds, _, _) := sgDepsMod env r
    unless ds.contains f do
      throwError m!"SG-DEP FAIL: {{r}} does not call the general theorem {{f}}"
  for (m, n) in counts do
    logInfo m!"[dep-mod] {{m}} declares {{n}} constants"
  logInfo m!"[dep-reuse] frozen metric-independent tools reached by the core: {{reusedCore.toList}}"
  logInfo m!"[dep-frozen] Lorentz/LeviCivita constants reached by the core: {{frozenCore.toList}}"
  logInfo m!"[dep-fields] LorentzSpacetimeC2 fields {{fs}}"
  let rW := ``SingularityLab.Scalar.Example.hasDerivAt_W
  let (dW, ownW, offW) := sgDepsMod env rW
  let (_, ownP) := sgDepsPrefix env rW
  let priv := dW.toList.filter fun n => isPrivateName n && sgProjConst env n
  unless offW > 0 && !priv.isEmpty && ownW > ownP do
    throwError m!"SG-DEP FAIL: private-constant control"
  logInfo m!"SG-DEP-PRIVATE PASS: {{rW}}: module traversal {{ownW}} / prefix {{ownP}}"
  logInfo m!"SG-DEP PASS: SG-21 modules {{counts.map (·.2) |>.foldl (·+·) 0}} constants across {{counts.length}} modules; {{anaAll.length}} analysis constants reach no geometry (only LinearODE and the four C1Flow modules); {{coreAll.length}} core constants (analysis + input definitions + geometric core) reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth or C³ Jacobi / exp / control / bridge / HP constant (frozen metric-independent tools reached: {{reusedCore.size}}, all on the reuse list; Lorentz/LeviCivita algebra constants: {{frozenCore.size}}); {{ctlAll.length}} control constants stay inside core + SG-17/18/19/20 layers + their targets + reuse list (no bridge, no old smooth Jacobi/AlongFrame, no smooth flow/Nemytskii/exp/HP); {len(coreDefs) + len(ctlDefs)} input definitions and {{specAll.length}} C1 targets store no SG-21 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; {{pos.length}} positive calls of the general theorems"
'''

reg = f'''open SingularityLab.Geometry in
elab "#sg21_regularity_inputs" : command => do
  let env ← getEnv
  let regFamily : List Name := [``ContDiff, ``ContDiffOn, ``ContDiffAt, ``ContDiffWithinAt,
    ``Differentiable, ``DifferentiableOn, ``DifferentiableAt, ``DifferentiableWithinAt,
    ``HasDerivAt, ``HasFDerivAt, ``HasStrictFDerivAt, ``Continuous, ``ContinuousOn, ``ContinuousAt,
    ``ContinuousWithinAt, ``LipschitzOnWith, ``LipschitzWith, ``AnalyticAt, ``AnalyticOnNhd]
  let bannedBinder : List Name := [``Exists, ``ExistsUnique, ``Set.EqOn, ``Filter.EventuallyEq,
    ``LipschitzOnWith, ``Fact, ``LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic,
    ``LorentzMetricC2.IsC1PhaseFlow, ``initDeriv, ``varPos, ``varVel, ``varField]
  let smoothPre : List Name := [`SingularityLab.Geometry.LorentzMetric,
    `SingularityLab.Geometry.LorentzSpacetime, `SingularityLab.Geometry.Minkowski,
    `SingularityLab.Geometry.StrictC2, `SingularityLab.Geometry.TwoChart,
    `SingularityLab.Analysis.FlowSmooth, `SingularityLab.Analysis.Nemytskii,
    `SingularityLab.Geometry.ChartChange, `SingularityLab.Geometry.GeodesicFlow,
    `SingularityLab.Geometry.ExpMap]
  let core : List Name := {L(coreHead + coreKey)}
  let bridge : List Name := []
  let ex : List Name := {L(ctlHead)}
  let mut nBind := 0
  let mut nTest := 0
  let mut nDim := 0
  for r in core do
    let some ci := env.find? r | throwError m!"SG-REG-INPUT FAIL: missing {{r}}"
    let (ls, nb, nt, nd) ← liftTermElabM <| forallTelescope ci.type fun xs body => do
      let mut out : Array String := #[]
      let mut nt := 0
      let mut nd := 0
      unless (← inferType xs[0]!).isSort do
        throwError m!"SG-REG-INPUT FAIL: {{r}} does not quantify over the model space first"
      for x in xs do
        let t ← inferType x
        let cs := t.getUsedConstants
        for c in cs do
          if smoothPre.any (·.isPrefixOf c) then
            throwError m!"SG-REG-INPUT FAIL: {{r}} binder {{x}} mentions {{c}}"
          if bannedBinder.contains c then
            throwError m!"SG-REG-INPUT FAIL: {{r}} binder {{x}} mentions {{c}}"
        let hd := t.getAppFn.constName?.getD .anonymous
        let mut cls := "data"
        if t.isSort then cls := "type"
        else if (← x.fvarId!.getDecl).binderInfo.isInstImplicit then cls := "instance"
        else if hd == ``LorentzSpacetimeC2 then cls := "actual C² space-time input"
        else if hd == ``LorentzMetricC2 then cls := "actual C² chart metric input"
        else if hd == ``LorentzSpacetimeC2.IsSpacetimeGeodesic then
          cls := "given space-time geodesic (data, not existence)"
        else if hd == ``LorentzMetricC2.IsGeodesic then cls := "given chart geodesic (data)"
        else if hd == ``LorentzSpacetimeC2.IsTimelikeFrameAlong ||
            hd == ``LorentzSpacetimeC2.IsNullFrameAlong then
          cls := "given parallel frame predicate (contract §4.4: any frame satisfying it)"
        else if hd == ``LorentzSpacetimeC2.IsParallelAlong || hd == ``LorentzSpacetimeC2.IsJacobiAlong then
          cls := "given field predicate (data)"
        else if hd == ``CurveDiffAt then
          cls := "regularity of a test curve (continuity + order-1 chart derivative)"
          nt := nt + 1
        else if hd == ``AlongDiffAt then
          cls := "fixed-chart order-1 regularity of a test field"
          nt := nt + 1
        else if hd == ``Membership.mem then cls := "membership"
        else if hd == ``Eq then
          if cs.contains ``Module.finrank then
            cls := "dimension equation (contract §4.4, kept explicit)"
            nd := nd + 1
          else cls := "equality of data at one point"
        if regFamily.contains hd then
          throwError m!"SG-REG-INPUT FAIL: {{r}} binder {{x}} is a regularity premise"
        out := out.push s!"  ({{← ppExpr x}} : {{← ppExpr t}})  [{{cls}}]"
      for c in body.getUsedConstants do
        if smoothPre.any (·.isPrefixOf c) then
          throwError m!"SG-REG-INPUT FAIL: {{r}} conclusion mentions {{c}}"
      return (out, xs.size, nt, nd)
    nBind := nBind + nb
    nTest := nTest + nt
    nDim := nDim + nd
    logInfo m!"[reg-input] core {{r}}\\n{{"\\n".intercalate ls.toList}}"
  for r in bridge do
    let some ci := env.find? r | throwError m!"SG-REG-INPUT FAIL: missing {{r}}"
    unless ci.type.getUsedConstants.contains ``LorentzSpacetime do
      throwError m!"SG-REG-INPUT FAIL: bridge {{r}} does not take a smooth LorentzSpacetime"
  for r in ex do
    let some ci := env.find? r | throwError m!"SG-REG-INPUT FAIL: missing {{r}}"
    logInfo m!"[reg-input] control {{r}} :\\n  {{← liftTermElabM <| ppExpr ci.type}}"
  logInfo m!"SG-REG-INPUT PASS: {{core.length}} core theorems over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 (or C² chart metric) with {{nBind}} binders: no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, the control, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / varPos / varVel / varField premise, an existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise on a constructed object; {{nTest}} CurveDiffAt/AlongDiffAt binders; {{nDim}} explicit dimension equations; no bridge theorem"
'''

HEADER_TEXT = 'import SingularityLab\n\n/-!\n# SG-21 audit (whole library: SG-01 … SG-21 modules)\n\n1. `#sg_audit` — whole-library constant enumeration, axiom closures, elision classification;\n   fails on any axiom outside `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.\n   (Helpers copied verbatim from `audit/SG16Audit.lean`.)\n2. `#sg21_dep_check` — dependency layering for the sixteen SG-21 modules:\n   * the **analysis layer** (`C1FlowGronwall`, `C1FlowLocal`, `C1FlowVar`, `C1Flow`) reaches no\n     geometry (only the continuous-coefficient linear ODE and itself);\n   * the **core** (analysis + `C2FlowDefs` + `C2PhaseFlow`, `C2PhaseSpacetime`, `C2PhaseVariation`,\n     `C2JacobiRealize`, `C2PhaseMain`) reaches neither the smooth `LorentzMetric` nor the smooth\n     `LorentzSpacetime`; its project dependencies lie in the Lorentz/Koszul algebra, the SG-17 `C²`\n     layer, the SG-18 covariance layer, the SG-19 space-time core, the SG-20 core, the SG-21 inputs,\n     core and analysis layer, the matrix-ODE vocabulary, plus — from the frozen `Spacetime`/`Along`/\n     `AlongODE`/`Frame` modules — only the listed metric-independent tools (never `FlowSmooth`,\n     `Nemytskii`, `GeodesicFlow`, the old smooth or `C³` Jacobi variation, `ExpMap`);\n   * the **controls** (`C2TwoChartFlow*`) never reach the smooth layer, chart-change, the old smooth\n     Jacobi/AlongFrame, smooth flow/Nemytskii/exp, HP or any bridge module;\n   * no SG-21 production theorem is stored in an input definition or in a C1 target Prop;\n   * `LorentzSpacetimeC2` keeps exactly the seven SG-19 fields;\n   * positive controls: the general theorems call the C¹ flow, Grönwall first-variation, SG-20\n     Jacobi system / chart dictionary and the SG-19/SG-20 uniqueness theorems; the controls call the\n     general SG-21 theorems.\n3. `#sg21_regularity_inputs` — premise input audit of the general headline theorems (no\n   `IsC1PhaseFlow`/`initDeriv`/variation premise, no regularity premise on a constructed object).\n4. `#print axioms` of every SG-21 declaration whose name has no apostrophe (the frozen structure\n   checker cannot parse apostrophe names; such names, if any, are listed in comments and keep their\n   per-constant `#sg_audit` axiom entry), `#print` of the input definitions and C1 targets,\n   `pp.all` of the headline types.  The expected targets were fixed at C1 = ad7a91d\n   (`SG21Spec.lean`, before any main proof) and are closed by `audit/SG21Expected.lean`.\n5. `#sg_audit_local`.\n-/\n\n\n'
header = HEADER_TEXT
out = [header, helpers, "", dep, "", reg, "#sg_audit", "", "#sg21_dep_check", "",
       "#sg21_regularity_inputs", ""]
aposNames = [n for n in names if "'" in n]
out += [f"#print axioms {n}" for n in names if "'" not in n]
out += [""] + [f"-- no #print axioms request (apostrophe name; axioms in its #sg_audit entry): {n}" for n in aposNames]
out += [""] + [f"#print {d}" for d in coreDefs + ctlDefs + specs]
out += ["", "open SingularityLab.Geometry", ""]
for h in headline:
    out += ["set_option pp.all true in", f"#check @{h}"]
out += ["", "#sg_audit_local", ""]
print(len(names), len(prodThms), len(aposNames), file=sys.stderr)
sys.stdout.write("\n".join(out))
