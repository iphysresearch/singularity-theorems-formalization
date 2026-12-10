"""SG-22: assemble audit/SG22Audit.lean (new file scripts/sg22_gen_audit.py, derived from the SG-21
generator; the frozen SG-21 generator stays unchanged).  Helpers (`open Lean Elab Command Meta` .. end of
`sgDepsPrefix`) are copied verbatim from audit/SG16Audit.lean (unchanged since SG-15, also used by
SG-17 … SG-21); the `#print axioms` list covers every declaration of the eight SG-22 modules whose name
has no apostrophe, read from the sources.
usage: python3 -I scripts/sg22_gen_audit.py > audit/SG22Audit.lean"""
import re, sys
ROOT = "."
a16 = open(f"{ROOT}/audit/SG16Audit.lean", encoding="utf-8").read().split("\n")
start = a16.index("open Lean Elab Command Meta")
end = next(i for i, l in enumerate(a16) if l.startswith("open SingularityLab.Geometry in"))
helpers = "\n".join(a16[start:end]).rstrip() + "\n"
ANA_M = []
DEFS_M = []
CORE_M = ["Geometry/" + m for m in ["C2CompactBase", "C2CompactProp", "C2CompactFamily",
          "C2CompactJacobi"]]
CTL_M = ["Geometry/" + m for m in ["C2HalfDefs", "C2CompactCtl", "C2HalfNeg"]]
C1_M = ["Geometry/C2HalfDefs", "Geometry/SG22Spec"]
SPEC_M = ["Geometry/SG22Spec"]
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
HS = G + "HalfSpace."
SP = G + "SG22Spec."
def grp(ms): return [n for m in ms for n in byMod[m]]
anaNames = grp(ANA_M); defNames = grp(DEFS_M); coreGeo = grp(CORE_M); ctlNames = grp(CTL_M)
specNames = grp(SPEC_M)
coreNames = anaNames + defNames + coreGeo
assert sorted(coreNames + ctlNames + specNames) == sorted(names)
coreDefs = [ST + n for n in ["maxGeo", "maxDom", "famC", "domC", "LocRep"]]
for d in coreDefs: assert d in coreGeo, d
ctlDefs = [HS + n for n in ["U", "HX", "coord", "mk", "chart", "flat", "SH", "gammaH"]]
for d in ctlDefs: assert d in ctlNames, d
specs = [SP + n for n in ["z0", "jacPath", "FamilyProps", "VariationProps", "RealizationProps",
    "EndpointProps", "CompactSegment", "ControlCompactT", "ControlCompactN",
    "NegativeChartBoundary", "NegativeHalfspace"]]
assert sorted(specs) == sorted(specNames), sorted(specNames)
coreHead = [ST + "compact_segment"]
coreKey = [ST + "exists_compact"]
coreMore = [ST + n for n in ["locRep_along", "LocRep.extend", "LocRep.outFlow", "LocRep.variation",
    "variationProps_of", "realizationProps_of", "endpointProps_of", "maxGeo_ext",
    "IsSpacetimeGeodesic.piecewise_union", "rep_of_flow", "locRep_base", "LocRep.read",
    "LocRep.continuousAt", "phaseRead_transition", "vel_eq_trD_deriv", "famC_spec"]] + \
    [C + "IsC1PhaseFlow.shift", C + "IsGeodesic.hasDerivAt_phase"]
for h in coreHead + coreKey + coreMore: assert h in coreNames, h
ctlHead = [TC + n for n in ["control_compactT", "control_compactN", "negative_chartBoundary"]] + \
    [HS + "negative_halfspace"]
headline = coreHead + coreKey + coreMore + ctlHead + [TC + n for n in ["family_ident",
    "read_deriv", "eqOn_of_phaseRead", "fderiv_endPhase", "Bint_neg_two", "z0_gamma", "z0_gammaN"]] + \
    [HS + n for n in ["chart_of_geodesic", "flat_Γ", "gammaH_isSpacetimeGeodesic"]]
for h in headline: assert h in names, h
assert len(headline) == len(set(headline))
c1Names = grp(C1_M)
prodThms = [n for n in names if kind[n] in ("theorem", "lemma") and n not in c1Names]
# metric-independent frozen tools the core may reuse (contract §2: list them; same list as SG-21)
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
    "C2PhaseFlow", "C2PhaseSpacetime", "C2PhaseVariation", "C2JacobiRealize", "C2PhaseMain",
    "SG22Spec", "C2CompactBase", "C2CompactProp", "C2CompactFamily", "C2CompactJacobi"]] + \
    anaAllowed + ["SingularityLab.MatrixODE.Calculus", "SingularityLab.MatrixODE.Riccati"]
reuseMods = [P + m for m in ["Spacetime", "Along", "AlongODE", "Frame"]]
ctlExtra = [P + m for m in ["C2TwoChartDefs", "C2TwoChart", "C2ExampleDefs", "C2Example",
    "C2TwoChartFieldDefs", "C2TwoChartPhys", "C2TwoChartPara", "C2TwoChartCov", "C2TwoChartNull",
    "C2TwoChartPair", "C2TwoChartTFrame", "C2TwoChartNFrame", "C2TwoChartJField",
    "C2TwoChartJacobi", "C2TwoChartMatrix", "C2TwoChartControl", "C2TwoChartFlowDefs",
    "C2TwoChartFlowCtl", "C2TwoChartFlowPos", "C2TwoChartFlowVel", "C2TwoChartFlowNeg",
    "Minkowski"]] + \
    ["SingularityLab." + m.replace("/", ".") for m in CTL_M]
ctlBanned = [P + m for m in ["ChartChange", "GeodesicFlow", "GeodesicFamily", "GeodesicFamilyP",
    "ExpMap", "Jacobi", "AlongFrame", "C2SpacetimeBridgeDefs", "C2SpacetimeBridge", "C2ChartBridge",
    "C2AlongBridge", "HawkingPenrose", "ClassicalHP"]] + ["SingularityLab.Analysis.FlowSmooth",
    "SingularityLab.Analysis.Nemytskii", "SingularityLab.Analysis.ParamIntegral"]
pos = [(ST + "compact_segment", ST + "exists_compact"),
       (ST + "compact_segment", ST + "variationProps_of"),
       (ST + "compact_segment", ST + "realizationProps_of"),
       (ST + "compact_segment", ST + "endpointProps_of"),
       (ST + "exists_compact", ST + "locRep_along"),
       (ST + "exists_compact", ST + "locRep_base"),
       (ST + "exists_compact", ST + "LocRep.outFlow"),
       (ST + "exists_compact", "generalized_tube_lemma"),
       (ST + "locRep_along", ST + "LocRep.extend"),
       (ST + "locRep_along", G + "subset_of_open_closed"),
       (ST + "locRep_along", ST + "IsSpacetimeGeodesic.eqOn"),
       (ST + "locRep_along", C + "exists_localPhaseFlow"),
       (ST + "LocRep.extend", C + "IsC1PhaseFlow.shift"),
       (ST + "rep_of_flow", ST + "maxGeo_ext"),
       (ST + "maxGeo_ext", ST + "exists_maximal_spacetimeGeodesic"),
       (ST + "maxGeo_ext", ST + "IsSpacetimeGeodesic.eqOn"),
       (ST + "LocRep.outFlow", C + "exists_localPhaseFlow"),
       (ST + "LocRep.read", ST + "phaseRead_contDiffAt"),
       (ST + "LocRep.variation", ST + "variationJacobi_of_flow"),
       (ST + "LocRep.variation", ST + "LocRep.outFlow"),
       (ST + "realizationProps_of", ST + "IsJacobiAlong.eqOn₂"),
       (ST + "endpointProps_of", ST + "IsJacobiAlong.eqOn₂"),
       (ST + "endpointProps_of", ST + "exists_jacobiAlong"),
       (TC + "control_compactT", ST + "compact_segment"),
       (TC + "control_compactT", TC + "control_position"),
       (TC + "control_compactT", TC + "bField_isJacobi"),
       (TC + "control_compactT", ST + "IsJacobiAlong.eqOn₂"),
       (TC + "control_compactN", ST + "compact_segment"),
       (TC + "negative_chartBoundary", TC + "control_chartBoundary"),
       (TC + "negative_chartBoundary", ST + "compact_segment"),
       (HS + "negative_halfspace", ST + "compact_segment"),
       (HS + "chart_of_geodesic", ST + "IsSpacetimeGeodesic.chart"),
       (HS + "chart_of_geodesic", "IsOpen.is_const_of_deriv_eq_zero")]
for a, b in pos: assert a in names, a

posL = ",\n    ".join("(``" + a + ", ``" + b + ")" for a, b in pos)

dep = f'''open SingularityLab.Geometry in
elab "#sg22_dep_check" : command => do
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
  -- SG-21 input definitions/core/analysis layer, the SG-22 C1 property blocks (SG22Spec) and core,
  -- the matrix-ODE vocabulary, and -- from the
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
  -- (2) controls: core + SG-17 … SG-21 layers + their targets (StrictC2, TwoChart, SG-20/21 two-chart
  -- control modules, the frozen pointwise Minkowski form, the SG-22 half-space input) + reuse list; never the smooth space-time, chart-change, old smooth/C³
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
  -- (3) no SG-22 post-C1 production theorem is stored in an input construction, an internal core
  -- construction or a C1 target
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
  -- (5) positive controls: the compact-segment theorem really calls the propagation (connectedness,
  -- variable-anchor shift, SG-19 maximality/uniqueness), the tube lemma, the SG-21 local flow and
  -- variation theorems and the SG-20 uniqueness; the controls call the general SG-22 theorem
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
  logInfo m!"SG-DEP PASS: SG-22 modules {{counts.map (·.2) |>.foldl (·+·) 0}} constants across {{counts.length}} modules; {{coreAll.length}} core constants reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth or C³ Jacobi / exp / control / bridge / HP constant (frozen metric-independent tools reached: {{reusedCore.size}}, all on the reuse list; Lorentz/LeviCivita algebra constants: {{frozenCore.size}}); {{ctlAll.length}} control constants stay inside core + SG-17 … SG-21 layers + their targets + Minkowski pointwise form + reuse list (no bridge, no old smooth Jacobi/AlongFrame, no smooth flow/Nemytskii/exp/HP); {len(coreDefs) + len(ctlDefs)} constructions and {{specAll.length}} C1 targets/blocks store no SG-22 post-C1 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; {{pos.length}} positive calls"
'''

reg = f'''open SingularityLab.Geometry in
elab "#sg22_regularity_inputs" : command => do
  let env ← getEnv
  let regFamily : List Name := [``ContDiff, ``ContDiffOn, ``ContDiffAt, ``ContDiffWithinAt,
    ``Differentiable, ``DifferentiableOn, ``DifferentiableAt, ``DifferentiableWithinAt,
    ``HasDerivAt, ``HasFDerivAt, ``HasStrictFDerivAt, ``Continuous, ``ContinuousOn, ``ContinuousAt,
    ``ContinuousWithinAt, ``LipschitzOnWith, ``LipschitzWith, ``AnalyticAt, ``AnalyticOnNhd]
  let bannedBinder : List Name := [``Exists, ``ExistsUnique, ``Set.EqOn, ``Filter.EventuallyEq,
    ``LipschitzOnWith, ``Fact, ``LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic,
    ``LorentzMetricC2.IsC1PhaseFlow, ``initDeriv, ``varPos, ``varVel, ``varField,
    ``SG22Spec.FamilyProps, ``SG22Spec.VariationProps, ``SG22Spec.RealizationProps,
    ``SG22Spec.EndpointProps, ``LorentzSpacetimeC2.LocRep, ``LorentzSpacetimeC2.famC]
  let smoothPre : List Name := [`SingularityLab.Geometry.LorentzMetric,
    `SingularityLab.Geometry.LorentzSpacetime, `SingularityLab.Geometry.Minkowski,
    `SingularityLab.Geometry.StrictC2, `SingularityLab.Geometry.TwoChart,
    `SingularityLab.Analysis.FlowSmooth, `SingularityLab.Analysis.Nemytskii,
    `SingularityLab.Geometry.ChartChange, `SingularityLab.Geometry.GeodesicFlow,
    `SingularityLab.Geometry.ExpMap, `SingularityLab.Geometry.HalfSpace]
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
  logInfo m!"SG-REG-INPUT PASS: {{core.length}} core theorems over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with {{nBind}} binders: no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22 property-block / LocRep / famC premise, an existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise on a constructed object; {{nTest}} CurveDiffAt/AlongDiffAt binders; {{nDim}} explicit dimension equations; no bridge theorem"
'''

HEADER_TEXT = 'import SingularityLab\n\n/-!\n# SG-22 audit (whole library: SG-01 … SG-22 modules)\n\n1. `#sg_audit` — whole-library constant enumeration, axiom closures, elision classification;\n   fails on any axiom outside `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.\n   (Helpers copied verbatim from `audit/SG16Audit.lean`.)\n2. `#sg22_dep_check` — dependency layering for the eight SG-22 modules:\n   * the **core** (`C2CompactBase`, `C2CompactProp`, `C2CompactFamily`, `C2CompactJacobi`) reaches\n     neither the smooth `LorentzMetric` nor the smooth `LorentzSpacetime`; its project dependencies lie\n     in the Lorentz/Koszul algebra, the SG-17 … SG-21 `C²` layers (incl. the SG-21 analysis layer), the\n     SG-22 C1 property blocks (`SG22Spec`, states the results), the matrix-ODE vocabulary, plus — from\n     the frozen `Spacetime`/`Along`/`AlongODE`/`Frame` modules — only the listed metric-independent tools;\n   * the **controls** (`C2HalfDefs`, `C2CompactCtl`, `C2HalfNeg`) never reach the smooth layer,\n     chart-change, the old smooth Jacobi/AlongFrame, smooth flow/Nemytskii/exp, HP or any bridge;\n   * no SG-22 post-C1 production theorem is stored in an input construction, an internal core\n     construction (`maxGeo`, `maxDom`, `famC`, `domC`, `LocRep`) or a C1 target/property block;\n   * `LorentzSpacetimeC2` keeps exactly the seven SG-19 fields;\n   * positive controls: the compact-segment theorem calls the connectedness propagation, the\n     variable-anchor flow shift, SG-19 maximality/uniqueness, the tube lemma, the SG-21 local flow /\n     variation theorems and SG-20 `eqOn₂`; the controls call `compact_segment`.\n3. `#sg22_regularity_inputs` — premise input audit of `compact_segment`, `exists_compact`.\n4. `#print axioms` of every SG-22 declaration whose name has no apostrophe, `#print` of the\n   constructions and C1 targets, `pp.all` of the headline types.  The expected targets were fixed at\n   C1 = d1e2f43 (`SG22Spec.lean`, before any main proof) and are closed by `audit/SG22Expected.lean`.\n5. `#sg_audit_local`.\n-/\n\n\n'
header = HEADER_TEXT
out = [header, helpers, "", dep, "", reg, "#sg_audit", "", "#sg22_dep_check", "",
       "#sg22_regularity_inputs", ""]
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
