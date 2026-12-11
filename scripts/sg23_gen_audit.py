"""SG-23: assemble audit/SG23Audit.lean (new file scripts/sg23_gen_audit.py, derived from the SG-22
generator; the frozen SG-22 generator stays unchanged).  Helpers (`open Lean Elab Command Meta` .. end of
`sgDepsPrefix`) are copied verbatim from audit/SG16Audit.lean (unchanged since SG-15, also used by
SG-17 … SG-22); the `#print axioms` list covers every declaration of the twelve SG-23 modules whose name
has no apostrophe, read from the sources.
usage: python3 -I scripts/sg23_gen_audit.py > audit/SG23Audit.lean"""
import re, sys
ROOT = "."
a16 = open(f"{ROOT}/audit/SG16Audit.lean", encoding="utf-8").read().split("\n")
start = a16.index("open Lean Elab Command Meta")
end = next(i for i, l in enumerate(a16) if l.startswith("open SingularityLab.Geometry in"))
helpers = "\n".join(a16[start:end]).rstrip() + "\n"
ANA_M = ["Analysis/ParamIntegralS"]
DEFS_M = ["Geometry/C2RadialDefs"]
CORE_M = ["Geometry/" + m for m in ["C2RadialBase", "C2RadialFamily", "C2RadialJacobi",
          "C2RadialEnergy", "C2RadialTime"]]
CTL_M = ["Geometry/" + m for m in ["C2RadialCtlHalf", "C2RadialCtlPW", "C2RadialCtlTwo"]]
PW_M = ["Geometry/C2RadialCtlPW"]
C1_M = ["Geometry/C2RadialDefs", "Geometry/SG23Spec", "Geometry/SG23CtlSpec"]
SPEC_M = ["Geometry/SG23Spec", "Geometry/SG23CtlSpec"]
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
PWn = G + "PlaneWave."
SP = G + "SG23Spec."
def grp(ms): return [n for m in ms for n in byMod[m]]
anaNames = grp(ANA_M); defNames = grp(DEFS_M); coreGeo = grp(CORE_M); ctlNames = grp(CTL_M)
specNames = grp(SPEC_M); pwNames = grp(PW_M)
coreNames = anaNames + defNames + coreGeo
assert sorted(coreNames + ctlNames + specNames) == sorted(names)
coreDefs = [G + "C1Along", G + "radialZeta"] + [ST + n for n in ["radialVar", "radialDom",
    "radialCurve", "radialSlice", "radialU", "radialW", "radialP", "energyDensity", "indexDensity",
    "indexForm", "curveEnergyC2", "properTimeC2", "timeVecC2", "IsFutureVecC2",
    "IsFutureTimelikeC1On", "RadialBox"]]
for d in coreDefs: assert d in coreNames, d
ctlDefs = [HS + "lineH", TC + "qTC"]
for d in ctlDefs: assert d in ctlNames, d
specs = [SP + n for n in ["RadialFamilyProps", "RadialJacobiProps", "gPU", "gSecond", "EnergyProps",
    "ProperTimeProps", "RadialSecondVariation", "TimelikeSecondVariation", "vTC", "vSharp",
    "driftFam", "ControlTwoChart", "ControlTwoChartSharp", "NegativeEndpointDrift", "Spw", "vPW",
    "ControlPlaneWave", "vH", "NegativeTangential"]]
assert sorted(specs) == sorted(specNames), sorted(specNames)
coreHead = [G + "radialSecondVariation", G + "timelikeSecondVariation"]
coreKey = [ST + n for n in ["radial_uniform", "energyProps", "properTimeProps"]]
coreMore = [ST + n for n in ["famC_radialZeta", "contDiffAt_radialZeta", "radial_local",
    "radialVar_of_zero", "radialFamilyProps", "radial_variation_at", "radialP_zero",
    "radial_readings_continuousAt", "radialJacobiProps", "energy_hasDerivAt", "continuousAt_gA_box",
    "energy_zero", "integral_gPU_zero", "isFutureVecC2_iff_chart", "gPU_zero_eq_zero",
    "future_tube"]] + [G + "cone_same_C2", AN + "hasDerivAt_integral_of_sDeriv"]
for h in coreHead + coreKey + coreMore: assert h in coreNames, h
ctlHead = [G + n for n in ["control_twoChart", "control_twoChartSharp", "control_planeWave",
    "negative_endpointDrift", "negative_tangential"]]
headline = coreHead + coreKey + coreMore + ctlHead + [TC + n for n in ["indexDensity_fe1",
    "integral_qTC", "covDA_fe1", "riemA_fe1"]] + [PWn + n for n in ["covDA_vPW", "riemA_pw",
    "gamT_geo_pw"]] + [HS + n for n in ["radialVar_H", "properTime_slice_H"]]
for h in headline: assert h in names, h
assert len(headline) == len(set(headline))
c1Names = grp(C1_M)
prodThms = [n for n in names if kind[n] in ("theorem", "lemma") and n not in c1Names]
# metric-independent frozen tools the core may reuse (contract §2: list them; SG-22 list plus the
# frozen strict second-derivative test of Analysis.ParamIntegral)
reuse = [G + n for n in ["transition", "transition_contDiffOn", "transition_contDiffAt",
    "transition_isInvertible", "transition_apply", "transition_apply_chart",
    "mem_transition_source", "transition_comp_eventuallyEq", "trD", "trD_comp", "trD_self",
    "trD_inv", "trD_injective", "rep", "pref", "rep_pref", "pref_rep", "rep_chartAt", "rep_add",
    "rep_smul", "rep_eventuallyEq", "differentiableAt_rep", "differentiableAt_fderiv_transition",
    "continuousAt_rep", "vel", "CurveDiffAt", "eventually_mem_source", "chart_curve_eventuallyEq",
    "hasDerivAt_chart", "differentiableAt_chart", "curveDiffAt_of_chart", "deriv_chart",
    "vel_congr", "rep_congr", "subset_of_open_closed", "isPreconnected_inter_real", "glue_exists",
    "linear_eventuallyEq", "dual_linearIndependent", "dualBasis", "dualBasis_apply", "dual_repr",
    "dual_expand", "dual_trace"]] + [AN + "lt_of_deriv2_pos"]

def L(xs): return "[" + ",\n    ".join("``" + x for x in xs) + "]"
def LN(xs): return "[" + ",\n    ".join("`" + x for x in xs) + "]"
modsL = ",\n    ".join("`SingularityLab." + m.replace("/", ".") for m in MODS)
P = "SingularityLab.Geometry."
anaAllowed = ["SingularityLab.Analysis.ParamIntegralS"]
coreAllowed = [P + m for m in ["Lorentz", "LeviCivita", "C2Defs", "C2Metric", "C2Curvature",
    "C2Geodesic", "C2ChartDefs", "C2Chart", "C2SpacetimeDefs", "C2Spacetime", "C2AlongDefs",
    "C2AlongLocal", "LorentzFrameAlg", "C2Along", "C2AlongFrame", "C2AlongMain", "C2FlowDefs",
    "C2PhaseFlow", "C2PhaseSpacetime", "C2PhaseVariation", "C2JacobiRealize", "C2PhaseMain",
    "SG22Spec", "C2CompactBase", "C2CompactProp", "C2CompactFamily", "C2CompactJacobi",
    "C2RadialDefs", "SG23Spec", "C2RadialBase", "C2RadialFamily", "C2RadialJacobi",
    "C2RadialEnergy", "C2RadialTime"]] + \
    ["SingularityLab.Analysis." + m for m in ["LinearODE", "C1FlowGronwall", "C1FlowLocal",
    "C1FlowVar", "C1Flow", "ParamIntegralS"]] + \
    ["SingularityLab.MatrixODE.Calculus", "SingularityLab.MatrixODE.Riccati"]
reuseMods = [P + m for m in ["Spacetime", "Along", "AlongODE", "Frame"]] + \
    ["SingularityLab.Analysis.ParamIntegral"]
ctlExtra = [P + m for m in ["C2TwoChartDefs", "C2TwoChart", "C2ExampleDefs", "C2Example",
    "C2TwoChartFieldDefs", "C2TwoChartPhys", "C2TwoChartPara", "C2TwoChartCov", "C2TwoChartNull",
    "C2TwoChartPair", "C2TwoChartTFrame", "C2TwoChartNFrame", "C2TwoChartJField",
    "C2TwoChartJacobi", "C2TwoChartMatrix", "C2TwoChartControl", "C2TwoChartFlowDefs",
    "C2TwoChartFlowCtl", "C2TwoChartFlowPos", "C2TwoChartFlowVel", "C2TwoChartFlowNeg",
    "Minkowski", "C2HalfDefs", "C2HalfNeg", "C2CompactCtl", "SG23CtlSpec"]] + \
    ["SingularityLab." + m.replace("/", ".") for m in CTL_M]
# banned for every control (incl. the plane wave): old smooth second/length variation, non-maximality,
# conjugate/focal, old Jacobi/AlongFrame, smooth flow/Nemytskii/exp, HP
ctlBanned = [P + m for m in ["SecondVariation", "LengthVariation", "NonMaximal", "Conjugate",
    "ConjugateNonMax", "ConjugateNull", "NullNonMax", "Focal", "IndexForm",
    "GeodesicFlow", "GeodesicFamily", "GeodesicFamilyP", "ExpMap", "Jacobi", "AlongFrame",
    "HawkingPenrose", "ClassicalHP"]] + ["SingularityLab.Analysis.FlowSmooth",
    "SingularityLab.Analysis.Nemytskii"]
# banned for the non-plane-wave controls only (the plane-wave control uses the one-way bridge and
# the frozen smooth space-time structure, whose chart compatibility is stated with ChartChange.pullForm)
ctlBannedNonPW = [P + m for m in ["ChartChange", "C2SpacetimeBridgeDefs", "C2SpacetimeBridge", "C2ChartBridge",
    "C2AlongBridge", "C2Bridge"]]
pos = [(G + "radialSecondVariation", ST + "radial_uniform"),
       (G + "radialSecondVariation", ST + "radialFamilyProps"),
       (G + "radialSecondVariation", ST + "radialJacobiProps"),
       (G + "radialSecondVariation", ST + "energyProps"),
       (G + "radialSecondVariation", ST + "radialVar_of_zero"),
       (ST + "energyProps", AN + "hasDerivAt_integral_of_sDeriv"),
       (ST + "energyProps", ST + "energy_hasDerivAt"),
       (ST + "energyProps", ST + "integral_gPU_zero"),
       (ST + "energy_hasDerivAt", ST + "hasDerivAt_gA"),
       (ST + "energy_hasDerivAt", ST + "radial_variation_at"),
       (ST + "radial_variation_at", ST + "LocRep.variation"),
       (ST + "radial_variation_at", ST + "famC_radialZeta"),
       (ST + "radial_uniform", "generalized_tube_lemma"),
       (ST + "radial_uniform", ST + "radial_local"),
       (ST + "radial_local", ST + "locRep_base"),
       (ST + "radialP_zero", C + "Γ_symm"),
       (ST + "energy_zero", C + "riem_pair"),
       (ST + "radialVar_of_zero", ST + "maxGeo_spec"),
       (G + "timelikeSecondVariation", ST + "properTimeProps"),
       (G + "timelikeSecondVariation", AN + "lt_of_deriv2_pos"),
       (ST + "properTimeProps", ST + "future_tube"),
       (ST + "properTimeProps", ST + "gPU_zero_eq_zero"),
       (ST + "properTimeProps", AN + "hasDerivAt_integral_of_sDeriv"),
       (ST + "future_tube", ST + "isFutureVecC2_iff_chart"),
       (ST + "future_tube", "generalized_tube_lemma"),
       (ST + "isFutureVecC2_iff_chart", G + "cone_same_C2"),
       (ST + "isFutureVecC2_iff_chart", ST + "timeField_compat"),
       (G + "control_planeWave", G + "timelikeSecondVariation"),
       (G + "control_twoChart", G + "timelikeSecondVariation"),
       (G + "control_twoChart", TC + "integral_qTC"),
       (G + "control_twoChartSharp", G + "radialSecondVariation"),
       (G + "control_twoChartSharp", "not_differentiableAt_abs_zero"),
       (G + "negative_tangential", HS + "radialVar_H"),
       (HS + "radialVar_H", ST + "maxGeo_spec"),
       (G + "negative_endpointDrift", TC + "famT_isGeodesic"),
       (PWn + "riemA_pw", PWn + "riem_eq"),
       (PWn + "covDA_vPW", PWn + "Γ_axis")]
for a, b in pos: assert a in names, a

posL = ",\n    ".join("(``" + a + ", ``" + b + ")" for a, b in pos)

dep = f'''open SingularityLab.Geometry in
elab "#sg23_dep_check" : command => do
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
  -- the SG-23 C1 file (SG23Spec, C2RadialDefs), core and s-only integral tool, the matrix-ODE
  -- vocabulary, and -- from the frozen modules `Spacetime`/`Along`/`AlongODE`/`Frame`/`ParamIntegral` -- ONLY the listed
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
  -- (2) controls: never the old smooth SecondVariation/LengthVariation/NonMaximal/Conjugate/IndexForm,
  -- old Jacobi/AlongFrame, smooth flow/Nemytskii/exp or HP; except the plane-wave control (one-way
  -- smooth→C² bridge over the frozen smooth plane wave permitted), they stay inside core + SG-17 …
  -- SG-22 layers + their targets (StrictC2, TwoChart, two-chart control modules, the frozen pointwise
  -- Minkowski form, the SG-22 half-space input) + reuse list, with no bridge and no ChartChange
  let ctlBannedMods : List Name := {LN(ctlBanned)}
  let ctlBannedNonPWMods : List Name := {LN(ctlBannedNonPW)}
  let pwAll : List Name := {L(pwNames)}
  let ctlExtraMods : List Name := {LN(ctlExtra)}
  for r in ctlAll do
    let (ds, _, _) := sgDepsMod env r
    let isPW := pwAll.contains r
    if !isPW && (ds.contains ``LorentzSpacetime || ds.contains ``LorentzMetric) then
      throwError m!"SG-DEP FAIL: control constant {{r}} reaches the smooth layer"
    for n in ds.toList do
      if sgProjConst env n then
        match modOf n with
        | some m =>
          if ctlBannedMods.contains m || (!isPW && ctlBannedNonPWMods.contains m) then
            throwError m!"SG-DEP FAIL: control constant {{r}} reaches {{n}} from {{m}}"
          if reuseMods.contains m && !isPW then
            unless reuse.any (·.isPrefixOf n) do
              throwError m!"SG-DEP FAIL: control constant {{r}} reaches non-reuse frozen {{n}} from {{m}}"
          let ok := isPW || coreAllowedMods.contains m || reuseMods.contains m || ctlExtraMods.contains m
          unless ok do throwError m!"SG-DEP FAIL: control constant {{r}} reaches {{n}} from {{m}}"
        | none => throwError m!"SG-DEP FAIL: control constant {{r}} reaches audit-local {{n}}"
  -- (3) no SG-23 post-C1 production theorem is stored in an input construction, an internal core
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
  -- (5) positive controls: the general SG-23 roots really call the tube lemma, SG-22 LocRep.variation,
  -- the actual metric compatibility, Γ symmetry, curvature pair symmetry, the s-only integral tool,
  -- the chart dictionary and lt_of_deriv2_pos; the controls call the general SG-23 roots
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
  logInfo m!"SG-DEP PASS: SG-23 modules {{counts.map (·.2) |>.foldl (·+·) 0}} constants across {{counts.length}} modules; {{coreAll.length}} core constants reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth second/length variation / non-maximality / conjugate / exp / control / bridge / HP constant (frozen metric-independent tools reached: {{reusedCore.size}}, all on the reuse list; Lorentz/LeviCivita algebra constants: {{frozenCore.size}}); {{ctlAll.length}} control constants never reach the old smooth SecondVariation / LengthVariation / NonMaximal / Conjugate / IndexForm / Jacobi / AlongFrame / flow / exp / HP modules, and outside the plane-wave control ({{pwAll.length}} constants, one-way smooth→C² bridge permitted) stay inside core + SG-17 … SG-22 layers + their targets + Minkowski pointwise form + reuse list with no bridge; {len(coreDefs) + len(ctlDefs)} constructions and {{specAll.length}} C1 targets/blocks/inputs store no SG-23 post-C1 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; {{pos.length}} positive calls"
'''

reg = f'''open SingularityLab.Geometry in
elab "#sg23_regularity_inputs" : command => do
  let env ← getEnv
  let regFamily : List Name := [``ContDiff, ``ContDiffOn, ``ContDiffAt, ``ContDiffWithinAt,
    ``Differentiable, ``DifferentiableOn, ``DifferentiableAt, ``DifferentiableWithinAt,
    ``HasDerivAt, ``HasFDerivAt, ``HasStrictFDerivAt, ``Continuous, ``ContinuousOn, ``ContinuousAt,
    ``ContinuousWithinAt, ``LipschitzOnWith, ``LipschitzWith, ``AnalyticAt, ``AnalyticOnNhd]
  let bannedBinder : List Name := [``Exists, ``ExistsUnique, ``Set.EqOn, ``Filter.EventuallyEq,
    ``LipschitzOnWith, ``Fact, ``LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic,
    ``LorentzMetricC2.IsC1PhaseFlow, ``initDeriv, ``varPos, ``varVel, ``varField,
    ``SG23Spec.RadialFamilyProps, ``SG23Spec.RadialJacobiProps, ``SG23Spec.EnergyProps,
    ``SG23Spec.ProperTimeProps, ``SG22Spec.FamilyProps, ``LorentzSpacetimeC2.LocRep,
    ``LorentzSpacetimeC2.famC, ``LorentzSpacetimeC2.radialVar, ``LorentzSpacetimeC2.radialDom,
    ``LorentzSpacetimeC2.energyDensity, ``LorentzSpacetimeC2.properTimeC2,
    ``LorentzSpacetimeC2.indexForm, ``LorentzSpacetimeC2.IsJacobiAlong]
  let smoothPre : List Name := [`SingularityLab.Geometry.LorentzMetric,
    `SingularityLab.Geometry.LorentzSpacetime, `SingularityLab.Geometry.Minkowski,
    `SingularityLab.Geometry.StrictC2, `SingularityLab.Geometry.TwoChart,
    `SingularityLab.Analysis.FlowSmooth, `SingularityLab.Analysis.Nemytskii,
    `SingularityLab.Geometry.ChartChange, `SingularityLab.Geometry.GeodesicFlow,
    `SingularityLab.Geometry.ExpMap, `SingularityLab.Geometry.HalfSpace,
    `SingularityLab.Geometry.PlaneWave]
  -- the two general C1 targets (their values, i.e. the actual hypotheses) and the core theorems
  -- closing them (whose types must be exactly these targets)
  let targets : List (Name × Name) := [(``SG23Spec.RadialSecondVariation, ``radialSecondVariation),
    (``SG23Spec.TimelikeSecondVariation, ``timelikeSecondVariation)]
  let ex : List Name := {L(ctlHead)}
  let mut nBind := 0
  let mut nC1 := 0
  for (tgt, thm) in targets do
    let some ci := env.find? tgt | throwError m!"SG-REG-INPUT FAIL: missing {{tgt}}"
    let some v := ci.value? | throwError m!"SG-REG-INPUT FAIL: {{tgt}} is not a definition"
    let some ct := env.find? thm | throwError m!"SG-REG-INPUT FAIL: missing {{thm}}"
    let okT ← liftTermElabM <| forallTelescope ct.type fun _ b => pure (b.getAppFn.constName? == some tgt)
    unless okT do
      throwError m!"SG-REG-INPUT FAIL: {{thm}} does not have the C1 target type {{tgt}}"
    let (ls, nb, nc) ← liftTermElabM <| lambdaTelescope v fun ps pbody => do
      unless ps.size > 0 && (← inferType ps[0]!).isSort do
        throwError m!"SG-REG-INPUT FAIL: {{tgt}} does not quantify over the model space first"
      forallTelescope pbody fun xs body => do
        let mut out : Array String := #[]
        let mut nc := 0
        for x in xs do
          let t ← inferType x
          let cs := t.getUsedConstants
          for c in cs do
            if smoothPre.any (·.isPrefixOf c) then
              throwError m!"SG-REG-INPUT FAIL: {{tgt}} binder {{x}} mentions {{c}}"
            if bannedBinder.contains c then
              throwError m!"SG-REG-INPUT FAIL: {{tgt}} binder {{x}} mentions {{c}}"
          let hd := t.getAppFn.constName?.getD .anonymous
          let mut cls := "data"
          if t.isSort then cls := "type"
          else if hd == ``LorentzSpacetimeC2 then cls := "actual C² space-time input"
          else if hd == ``LorentzSpacetimeC2.IsSpacetimeGeodesic then
            cls := "given space-time geodesic (data, not existence)"
          else if hd == ``C1Along then
            cls := "C1Along: fixed preferred-chart representative C¹ (the only field regularity)"
            nc := nc + 1
          else if hd == ``LorentzSpacetimeC2.IsFutureVecC2 then cls := "future direction of γ' (data)"
          else if hd == ``Membership.mem then cls := "membership"
          else if hd == ``LT.lt then cls := "order of the endpoints"
          else if hd == ``HasSubset.Subset then cls := "segment inside the parameter set"
          else if hd == ``Eq then cls := "equality of data (unit speed / zero endpoints / orthogonality)"
          if regFamily.contains hd then
            throwError m!"SG-REG-INPUT FAIL: {{tgt}} binder {{x}} is a regularity premise"
          out := out.push s!"  ({{← ppExpr x}} : {{← ppExpr t}})  [{{cls}}]"
        for c in body.getUsedConstants do
          if smoothPre.any (·.isPrefixOf c) then
            throwError m!"SG-REG-INPUT FAIL: {{tgt}} conclusion mentions {{c}}"
        return (out, xs.size, nc)
    nBind := nBind + nb
    nC1 := nC1 + nc
    logInfo m!"[reg-input] target {{tgt}} (closed by {{thm}})\\n{{"\\n".intercalate ls.toList}}"
  -- the only field regularity, C1Along, is order 1 in a fixed chart (printed for the record)
  let some c1 := env.find? ``C1Along | throwError "SG-REG-INPUT FAIL: missing C1Along"
  logInfo m!"[reg-input] C1Along := {{← liftTermElabM <| ppExpr c1.value!}}"
  for r in ex do
    let some ci := env.find? r | throwError m!"SG-REG-INPUT FAIL: missing {{r}}"
    logInfo m!"[reg-input] control {{r}} :\\n  {{← liftTermElabM <| ppExpr ci.type}}"
  logInfo m!"SG-REG-INPUT PASS: {{targets.length}} general SG-23 targets over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with {{nBind}} hypothesis binders (closed by theorems of exactly these types): no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, PlaneWave, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22 or SG-23 property-block / LocRep / famC / radial-family / Jacobi / energy / proper-time premise, an existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise; the only field regularity is {{nC1}} C1Along binders"
'''

HEADER_TEXT = 'import SingularityLab\n\n/-!\n# SG-23 audit (whole library: SG-01 … SG-23 modules)\n\n1. `#sg_audit` — whole-library constant enumeration, axiom closures, elision classification;\n   fails on any axiom outside `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.\n   (Helpers copied verbatim from `audit/SG16Audit.lean`.)\n2. `#sg23_dep_check` — dependency layering for the twelve SG-23 modules:\n   * the **core** (`C2RadialDefs`, `C2RadialBase`, `C2RadialFamily`, `C2RadialJacobi`, `C2RadialEnergy`,\n     `C2RadialTime`, the new analysis tool `ParamIntegralS`) reaches neither the smooth `LorentzMetric`\n     nor the smooth `LorentzSpacetime`; its project dependencies lie in the Lorentz/Koszul algebra, the\n     SG-17 … SG-22 `C²` layers, the C1 file `SG23Spec`, the matrix-ODE vocabulary, plus — from the\n     frozen `Spacetime`/`Along`/`AlongODE`/`Frame`/`ParamIntegral` modules — only the listed\n     metric-independent tools (the old smooth second/length variation, non-maximality, conjugate and\n     index-form modules are never reached);\n   * the **controls** (`C2RadialCtlHalf`, `C2RadialCtlPW`, `C2RadialCtlTwo`) never reach the old smooth\n     SecondVariation/LengthVariation/NonMaximal/Conjugate/IndexForm/Jacobi/AlongFrame/flow/exp/HP\n     modules; only the plane-wave control uses the one-way smooth→`C²` bridge;\n   * no SG-23 post-C1 production theorem is stored in an input construction, an internal\n     construction or a C1 target/property block;\n   * `LorentzSpacetimeC2` keeps exactly the seven SG-19 fields;\n   * positive controls: the general roots call the tube lemma, SG-22 `LocRep.variation`, the actual\n     metric compatibility `hasDerivAt_gA`, `Γ_symm`, `riem_pair`, the new `s`-only integral tool, the\n     chart dictionary and `lt_of_deriv2_pos`; the controls call the general SG-23 roots.\n3. `#sg23_regularity_inputs` — premise input audit of the two general C1 targets.\n4. `#print axioms` of every SG-23 declaration whose name has no apostrophe, `#print` of the\n   constructions and C1 targets, `pp.all` of the headline types.  The expected targets were fixed at\n   C1 = bc5d02c (`SG23Spec.lean`, `SG23CtlSpec.lean`, `C2RadialDefs.lean`, before any main proof) and\n   are closed by `audit/SG23Expected.lean`.\n5. `#sg_audit_local`.\n-/\n\n\n'
header = HEADER_TEXT
out = [header, helpers, "", dep, "", reg, "#sg_audit", "", "#sg23_dep_check", "",
       "#sg23_regularity_inputs", ""]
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
