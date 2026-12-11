"""SG-25: assemble audit/SG25Audit.lean (new file scripts/sg25_gen_audit.py, derived from the SG-24
generator; the frozen SG-24 generator stays unchanged).  Helpers (`open Lean Elab Command Meta` .. end of
`sgDepsPrefix`) are copied verbatim from audit/SG16Audit.lean (unchanged since SG-15, also used by
SG-17 … SG-24); the `#print axioms` list covers every declaration of the eleven SG-25 modules whose name
has no apostrophe, read from the sources.
usage: python3 -I scripts/sg25_gen_audit.py | python3 -I scripts/sg25_guard.py write --audit-data audit/SG25Audit.lean"""
import re, sys
ROOT = "."
a16 = open(f"{ROOT}/audit/SG16Audit.lean", encoding="utf-8").read().split("\n")
start = a16.index("open Lean Elab Command Meta")
end = next(i for i, l in enumerate(a16) if l.startswith("open SingularityLab.Geometry in"))
helpers = "\n".join(a16[start:end]).rstrip() + "\n"
DEFS_M = ["Geometry/C2NullDefs"]
CORE_M = ["Geometry/" + m for m in ["C2NullFamily", "C2NullPeano", "C2NullCorr", "C2NullScreen",
    "C2NullMain"]]
CTL_M = ["Geometry/" + m for m in ["C2NullCtlPW", "C2NullCtlTwo", "C2NullCtlHalf"]]
PW_M = ["Geometry/C2NullCtlPW"]
C1_M = ["Geometry/C2NullDefs", "Geometry/SG25Spec", "Geometry/SG25CtlSpec"]
SPEC_M = ["Geometry/SG25Spec", "Geometry/SG25CtlSpec"]
MODS = DEFS_M + CORE_M + CTL_M + SPEC_M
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
SP = G + "SG25Spec."
def grp(ms): return [n for m in ms for n in byMod[m]]
defNames = grp(DEFS_M); coreGeo = grp(CORE_M); ctlNames = grp(CTL_M)
specNames = grp(SPEC_M); pwNames = grp(PW_M)
coreNames = defNames + coreGeo
assert sorted(coreNames + ctlNames + specNames) == sorted(names)
coreDefs = [G + "auxField", G + "corrField"] + [ST + n for n in ["corrVar", "corrSlice",
    "corrEnergy", "corrDensity", "auxVar", "auxEnergy", "corrSlope", "corrPrim", "corrH0", "corrH1",
    "corrH2", "corrZ0", "corrZ1", "corrZ2"]]
for d in coreDefs: assert d in coreNames, d
assert sorted(coreDefs) == sorted(defNames), sorted(defNames)
ctlDefs = []
specs = [SP + n for n in ["AuxFamilyProps", "AuxEnergyProps", "CorrFamilyProps", "CorrCommonFamily",
    "CorrEnergyUniform", "NullCorrectionProps", "NullCorrectionBridge", "NullCorrectionExists",
    "NullConjugateScreen", "NullBrokenIndex", "NullConnectionProps", "NullConjugateConnection",
    "zPW", "famCorrPW", "famUncPW", "ControlPWNullConjugate", "ControlPWCorrection",
    "NegativeUncorrectedPW", "vTN", "psiTN", "zTN", "qTN", "ControlTwoChartPeano", "gammaF",
    "NegativeFlatNullNoConnection"]]
assert sorted(specs) == sorted(specNames), sorted(specNames)
coreHead = [ST + n for n in ["nullConjugateConnection", "nullCorrectionBridge",
    "nullCorrectionExists", "nullConjugateScreen", "corrCommonFamily", "corrEnergyUniform"]] + \
    [G + "nullBrokenIndex"]
coreKey = [ST + n for n in ["aux_uniform", "aux_read", "aux_readings", "aux_continuousAt",
    "auxFamilyProps", "auxEnergyProps", "corrFamilyProps", "piece_timelike", "tangent_jacobi",
    "indexDensity_continuousAt", "corrPrim_hasDerivAt", "gA_covDA_corrField"]] + \
    [G + "taylor2_bound_uIcc"]
coreMore = [ST + n for n in ["continuousAt_gA_family", "continuousAt_rep_riem_family",
    "radialZeta_auxField", "c1Along_auxField", "contDiffAt_auxZeta", "indexDensity_continuousOn",
    "corrPrim_contDiffAt", "integral_c_sub", "c1Along_corrField", "gA_covDA_vel_of_orth",
    "gA_vel_parallel_eq"]] + [G + n for n in ["abs_le_of_mem_uIcc_zero",
    "uIcc_subset_of_preconnected"]]
for h in coreHead + coreKey + coreMore: assert h in coreNames, h
ctlHead = [G + n for n in ["controlPWNullConjugate", "controlPWCorrection", "negativeUncorrectedPW",
    "controlTwoChartPeano", "negativeFlatNullNoConnection"]]
headline = coreHead + coreKey + coreMore + ctlHead + [PWn + n for n in ["gamN_geo_pw", "covDA_gamN",
    "riemA_gamN", "jPW_jacobi_N", "pw_conjN", "indexDensity_vPW_N", "line_radial", "corrVar_PW",
    "corrEnergy_PW", "energy_unc", "future_famCorrPW"]] + [TC + n for n in ["indexDensity_fe1_N",
    "gA_covDA_zTN_vel", "corrDensity_TN", "not_contDiffAt_two_zTN"]] + [G + n for n in
    ["flat_jacobi_zero_gen", "ell_deriv_pos", "ell_incr"]]
for h in headline: assert h in names, h
assert len(headline) == len(set(headline))
c1Names = grp(C1_M)
prodThms = [n for n in names if kind[n] in ("theorem", "lemma") and n not in c1Names]
# metric-independent frozen tools the core may reuse (contract §2: the SG-23/SG-24 list, unchanged)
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
coreAllowed = [P + m for m in ["Lorentz", "LeviCivita", "C2Defs", "C2Metric", "C2Curvature",
    "C2Geodesic", "C2ChartDefs", "C2Chart", "C2SpacetimeDefs", "C2Spacetime", "C2AlongDefs",
    "C2AlongLocal", "LorentzFrameAlg", "C2Along", "C2AlongFrame", "C2AlongMain", "C2FlowDefs",
    "C2PhaseFlow", "C2PhaseSpacetime", "C2PhaseVariation", "C2JacobiRealize", "C2PhaseMain",
    "SG22Spec", "C2CompactBase", "C2CompactProp", "C2CompactFamily", "C2CompactJacobi",
    "C2RadialDefs", "SG23Spec", "C2RadialBase", "C2RadialFamily", "C2RadialJacobi",
    "C2RadialEnergy", "C2RadialTime", "C2ConjDefs", "SG24Spec", "C2ConjAlong", "C2ConjIndex",
    "C2ConjFree", "C2ConjMain", "C2NullDefs", "SG25Spec", "C2NullFamily", "C2NullPeano",
    "C2NullCorr", "C2NullScreen", "C2NullMain"]] + \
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
    "Minkowski", "C2HalfDefs", "C2HalfNeg", "C2CompactCtl", "SG23CtlSpec", "C2RadialCtlHalf",
    "C2RadialCtlTwo", "SG24CtlSpec", "C2ConjCtlHalf", "SG25CtlSpec"]] + \
    ["SingularityLab." + m.replace("/", ".") for m in CTL_M]
# banned for every control: old smooth second/length variation, non-maximality, conjugate/focal,
# old Jacobi/AlongFrame, smooth flow/Nemytskii/exp, HP
ctlBanned = [P + m for m in ["SecondVariation", "LengthVariation", "NonMaximal", "Conjugate",
    "ConjugateNonMax", "ConjugateNull", "NullNonMax", "Focal", "IndexForm",
    "GeodesicFlow", "GeodesicFamily", "GeodesicFamilyP", "ExpMap", "Jacobi", "AlongFrame",
    "HawkingPenrose", "ClassicalHP"]] + ["SingularityLab.Analysis.FlowSmooth",
    "SingularityLab.Analysis.Nemytskii"]
# banned for the non-plane-wave controls only (the plane-wave controls use the one-way bridge and
# the frozen smooth space-time structure, whose chart compatibility is stated with ChartChange.pullForm)
ctlBannedNonPW = [P + m for m in ["ChartChange", "C2SpacetimeBridgeDefs", "C2SpacetimeBridge", "C2ChartBridge",
    "C2AlongBridge", "C2Bridge"]]
pos = [(ST + "nullConjugateConnection", ST + "nullCorrectionBridge"),
       (ST + "nullConjugateConnection", G + "nullBrokenIndex"),
       (ST + "nullConjugateConnection", ST + "nullConjugateScreen"),
       (ST + "nullConjugateConnection", ST + "exists_parallelAlong"),
       (ST + "nullConjugateConnection", ST + "gA_vel_parallel_eq"),
       (G + "nullBrokenIndex", ST + "nullConjugateScreen"),
       (G + "nullBrokenIndex", ST + "indexDensity_add_smul"),
       (G + "nullBrokenIndex", ST + "hasDerivAt_gA_covDA_jacobi"),
       (ST + "nullConjugateScreen", ST + "tangent_jacobi"),
       (ST + "nullConjugateScreen", ST + "IsJacobiAlong.eqOn₂"),
       (ST + "nullConjugateScreen", ST + "IsParallelAlong.eqOn"),
       (ST + "nullConjugateScreen", ST + "conjugate_orthogonal"),
       (ST + "nullConjugateScreen", G + "IsLorentzian.pos_of_perp_null_not_mem"),
       (ST + "nullCorrectionBridge", ST + "piece_timelike"),
       (ST + "nullCorrectionBridge", ST + "corrPrim_hasDerivAt"),
       (ST + "nullCorrectionBridge", ST + "integral_c_sub"),
       (ST + "nullCorrectionBridge", ST + "gA_covDA_corrField"),
       (ST + "nullCorrectionBridge", ST + "radialVar_of_zero"),
       (ST + "nullCorrectionExists", ST + "nullCorrectionBridge"),
       (ST + "nullCorrectionExists", ST + "exists_parallelAlong"),
       (ST + "piece_timelike", ST + "corrEnergyUniform"),
       (ST + "piece_timelike", ST + "corrCommonFamily"),
       (ST + "piece_timelike", ST + "isFutureVecC2_iff_chart"),
       (ST + "corrEnergyUniform", ST + "aux_uniform"),
       (ST + "corrEnergyUniform", ST + "auxEnergyProps"),
       (ST + "corrEnergyUniform", G + "taylor2_bound_uIcc"),
       (ST + "corrCommonFamily", ST + "aux_uniform"),
       (ST + "corrCommonFamily", ST + "auxFamilyProps"),
       (ST + "corrCommonFamily", ST + "auxEnergyProps"),
       (ST + "corrCommonFamily", ST + "corrFamilyProps"),
       (ST + "aux_uniform", ST + "locRep_base"),
       (ST + "aux_read", ST + "LocRep.read"),
       (ST + "aux_continuousAt", ST + "LocRep.continuousAt"),
       (ST + "aux_readings", ST + "radial_variation_at"),
       (ST + "auxEnergyProps", ST + "energy_hasDerivAt"),
       (ST + "auxEnergyProps", ST + "energy_zero"),
       (ST + "indexDensity_continuousAt", ST + "auxEnergyProps"),
       (G + "controlPWNullConjugate", ST + "nullConjugateConnection"),
       (G + "controlPWNullConjugate", PWn + "pw_conjN"),
       (PWn + "pw_conjN", PWn + "jPW_jacobi_N"),
       (PWn + "riemA_gamN", PWn + "riem_eq"),
       (PWn + "covDA_gamN", PWn + "Γ_axis"),
       (G + "controlPWCorrection", ST + "nullCorrectionBridge"),
       (G + "controlPWCorrection", PWn + "corrVar_PW"),
       (PWn + "line_radial", ST + "maxGeo_spec"),
       (PWn + "line_radial", PWn + "isGeodesic_transverseLine"),
       (G + "negativeUncorrectedPW", PWn + "energy_unc"),
       (G + "negativeUncorrectedPW", PWn + "radialVar_unc"),
       (G + "controlTwoChartPeano", ST + "corrCommonFamily"),
       (G + "controlTwoChartPeano", ST + "corrEnergyUniform"),
       (G + "controlTwoChartPeano", TC + "not_contDiffAt_two_zTN"),
       (G + "controlTwoChartPeano", TC + "corrDensity_TN"),
       (G + "negativeFlatNullNoConnection", G + "flat_jacobi_zero_gen"),
       (G + "negativeFlatNullNoConnection", G + "ell_incr")]
for a, b in pos: assert a in names, a

posL = ",\n    ".join("(``" + a + ", ``" + b + ")" for a, b in pos)

dep = f'''open SingularityLab.Geometry in
elab "#sg25_dep_check" : command => do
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
  -- (1) the general SG-25 core may reach only: the pointwise Lorentz algebra / Koszul helpers, the
  -- SG-17 `C²` layer, the SG-18 covariance layer, the SG-19 space-time core, the SG-20 core, the
  -- SG-21 input definitions/core/analysis layer, the SG-22 C1 property blocks and core, the SG-23 C1
  -- file, core and s-only integral tool, the SG-24 C1 file and general `C²` core, the SG-25 C1 file
  -- (SG25Spec, C2NullDefs) and core, the matrix-ODE vocabulary, and -- from the frozen modules
  -- `Spacetime`/`Along`/`AlongODE`/`Frame`/
  -- `ParamIntegral` -- ONLY the listed metric-independent tools (never the smooth LorentzMetric /
  -- LorentzSpacetime, smooth conjugacy/non-maximality/variation, flow, Nemytskii or exp layers)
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
  -- (2) controls: never the old smooth SecondVariation/LengthVariation/NonMaximal/Conjugate/
  -- ConjugateNull/NullNonMax/IndexForm, old Jacobi/AlongFrame, smooth flow/Nemytskii/exp or HP;
  -- except the plane-wave controls (one-way smooth→C² bridge over the frozen smooth plane wave
  -- permitted), they stay inside core + SG-17 … SG-24 layers + their targets (StrictC2, TwoChart,
  -- two-chart control modules, the frozen pointwise Minkowski form, the SG-22 half-space input, the
  -- SG-23/SG-24 controls) + reuse list, with no bridge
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
  -- (3) no SG-25 post-C1 production theorem is stored in an input construction, an internal core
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
  -- (5) positive controls: the general SG-25 main root really calls the correction bridge, the null
  -- broken index, the null screen and the actual parallel transport; the screen calls the tangential
  -- Jacobi field, double-initial-value uniqueness and the null Lorentz positivity; the bridge calls
  -- the piece tube (uniform estimate, common family, time-field chart dictionary), the C¹ primitives
  -- and the telescoping; the uniform estimate calls the aux box, the actual r-derivatives (SG-23 per
  -- u) and the scalar Taylor bound; the aux family calls the SG-22 LocRep tools; the controls call the
  -- general roots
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
  logInfo m!"SG-DEP PASS: SG-25 modules {{counts.map (·.2) |>.foldl (·+·) 0}} constants across {{counts.length}} modules; {{coreAll.length}} core constants reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth second/length variation / non-maximality / conjugate / null non-maximality / exp / control / bridge / HP constant (frozen metric-independent tools reached: {{reusedCore.size}}, all on the reuse list; Lorentz/LeviCivita algebra constants: {{frozenCore.size}}); {{ctlAll.length}} control constants never reach the old smooth SecondVariation / LengthVariation / NonMaximal / Conjugate / ConjugateNull / NullNonMax / IndexForm / Jacobi / AlongFrame / flow / exp / HP modules, and outside the plane-wave controls ({{pwAll.length}} constants, one-way smooth→C² bridge permitted) stay inside core + SG-17 … SG-24 layers + their targets + Minkowski pointwise form + reuse list with no bridge; {len(coreDefs) + len(ctlDefs)} constructions and {{specAll.length}} C1 targets/blocks/inputs store no SG-25 post-C1 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; {{pos.length}} positive calls"
'''

reg = f'''open SingularityLab.Geometry in
elab "#sg25_regularity_inputs" : command => do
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
    ``LorentzSpacetimeC2.indexBilin, ``SG24Spec.ProperTimeFreeProps,
    ``SG24Spec.SpliceProps, ``SG24Spec.PiecewiseLongerProps, ``conjEps, ``conjCorrector,
    ``conjBump, ``SG25Spec.AuxFamilyProps, ``SG25Spec.AuxEnergyProps, ``SG25Spec.CorrFamilyProps,
    ``SG25Spec.NullCorrectionProps, ``SG25Spec.NullConnectionProps, ``auxField, ``corrField,
    ``LorentzSpacetimeC2.corrVar, ``LorentzSpacetimeC2.corrSlice, ``LorentzSpacetimeC2.corrEnergy,
    ``LorentzSpacetimeC2.corrDensity, ``LorentzSpacetimeC2.auxVar, ``LorentzSpacetimeC2.auxEnergy,
    ``LorentzSpacetimeC2.corrSlope, ``LorentzSpacetimeC2.corrPrim, ``LorentzSpacetimeC2.corrH0,
    ``LorentzSpacetimeC2.corrH1, ``LorentzSpacetimeC2.corrH2, ``LorentzSpacetimeC2.corrZ0,
    ``LorentzSpacetimeC2.corrZ1, ``LorentzSpacetimeC2.corrZ2]
  let smoothPre : List Name := [`SingularityLab.Geometry.LorentzMetric,
    `SingularityLab.Geometry.LorentzSpacetime, `SingularityLab.Geometry.Minkowski,
    `SingularityLab.Geometry.StrictC2, `SingularityLab.Geometry.TwoChart,
    `SingularityLab.Analysis.FlowSmooth, `SingularityLab.Analysis.Nemytskii,
    `SingularityLab.Geometry.ChartChange, `SingularityLab.Geometry.GeodesicFlow,
    `SingularityLab.Geometry.ExpMap, `SingularityLab.Geometry.HalfSpace,
    `SingularityLab.Geometry.PlaneWave]
  -- the seven general C1 targets (their values, i.e. the actual hypotheses) and the core theorems
  -- closing them (whose types must be exactly these targets).  `indexForm` (the actual integral of
  -- the actual index density) is allowed in a binder: the negative total broken index is the
  -- stated input of the §4 bridge / existence root (contract §4), not a regularity premise
  let targets : List (Name × Name) := [
    (``SG25Spec.NullConjugateConnection, ``LorentzSpacetimeC2.nullConjugateConnection),
    (``SG25Spec.NullCorrectionBridge, ``LorentzSpacetimeC2.nullCorrectionBridge),
    (``SG25Spec.NullCorrectionExists, ``LorentzSpacetimeC2.nullCorrectionExists),
    (``SG25Spec.NullConjugateScreen, ``LorentzSpacetimeC2.nullConjugateScreen),
    (``SG25Spec.NullBrokenIndex, ``nullBrokenIndex),
    (``SG25Spec.CorrCommonFamily, ``LorentzSpacetimeC2.corrCommonFamily),
    (``SG25Spec.CorrEnergyUniform, ``LorentzSpacetimeC2.corrEnergyUniform)]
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
          else if hd == ``LorentzSpacetimeC2.IsConjugateAlong then
            cls := "C² point-point conjugacy (pure geometric input definition)"
          else if hd == ``LorentzSpacetimeC2.IsJacobiAlong then
            cls := "actual C² Jacobi field (conjugate witness data)"
          else if hd == ``LorentzSpacetimeC2.IsParallelAlong then
            cls := "actual parallel field (construction data)"
          else if hd == ``Ne then cls := "nontriviality D_tJ(t₀) ≠ 0 / non-zero velocity"
          else if hd == ``LE.le then cls := "order of the parameters (degenerate first piece allowed)"
          else if hd == ``Membership.mem then cls := "membership"
          else if hd == ``LT.lt then cls := "order of the endpoints / negative actual total index (§4 input)"
          else if hd == ``HasSubset.Subset then cls := "segment inside the parameter set"
          else if hd == ``Eq then cls := "equality of data (null velocity / zero values / junction match / P(t₁) = −D_tJ(t₁))"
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
  logInfo m!"SG-REG-INPUT PASS: {{targets.length}} general SG-25 targets over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with {{nBind}} hypothesis binders (closed by theorems of exactly these types): no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, PlaneWave, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22, SG-23, SG-24 or SG-25 property-block / LocRep / famC / radial-family / energy / proper-time / bilinear-index / corrector / corrected-family / correction-construction premise, an existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise; the only field regularity is {{nC1}} C1Along binders; the conjugacy input is the pure C² predicate or the actual Jacobi witness; the only index binder is the negative actual total broken index of the §4 bridge/existence root"
'''

HEADER_TEXT = 'import SingularityLab\n\n/-!\n# SG-25 audit (whole library: SG-01 … SG-25 modules)\n\n1. `#sg_audit` — whole-library constant enumeration, axiom closures, elision classification;\n   fails on any axiom outside `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.\n   (Helpers copied verbatim from `audit/SG16Audit.lean`.)\n2. `#sg25_dep_check` — dependency layering for the eleven SG-25 modules:\n   * the **core** (`C2NullDefs`, `C2NullFamily`, `C2NullPeano`, `C2NullCorr`, `C2NullScreen`,\n     `C2NullMain`) reaches neither the smooth `LorentzMetric` nor the smooth `LorentzSpacetime`; its\n     project dependencies lie in the Lorentz/Koszul algebra, the SG-17 … SG-24 `C²` layers, the C1\n     files `SG23Spec`/`SG24Spec`/`SG25Spec`, the matrix-ODE vocabulary, plus — from the frozen\n     `Spacetime`/`Along`/`AlongODE`/`Frame`/`ParamIntegral` modules — only the listed\n     metric-independent tools (the old smooth second/length variation, non-maximality, conjugate,\n     null non-maximality and index-form modules are never reached);\n   * the **controls** (`C2NullCtlPW`, `C2NullCtlTwo`, `C2NullCtlHalf`) never reach the old smooth\n     SecondVariation/LengthVariation/NonMaximal/Conjugate/ConjugateNull/NullNonMax/IndexForm/Jacobi/\n     AlongFrame/flow/exp/HP modules; only the plane-wave controls use the one-way smooth→`C²` bridge;\n   * no SG-25 post-C1 production theorem is stored in an input construction or a C1\n     target/property block;\n   * `LorentzSpacetimeC2` keeps exactly the seven SG-19 fields;\n   * positive controls: the main root calls the correction bridge, the null broken index, the null\n     screen and the actual parallel transport; the screen calls the tangential Jacobi field, the\n     double-initial-value uniqueness and the null Lorentz positivity; the bridge calls the piece tube,\n     the C¹ primitives and the telescoping; the uniform estimate calls the aux box, the SG-23 actual\n     r-derivatives and the scalar Taylor bound; the controls call the general roots.\n3. `#sg25_regularity_inputs` — premise input audit of the seven general C1 targets.\n4. `#print axioms` of every SG-25 declaration whose name has no apostrophe, `#print` of the\n   constructions and C1 targets, `pp.all` of the headline types.  The expected targets were fixed at\n   C1 = e526409 (`SG25Spec.lean`, `SG25CtlSpec.lean`, `C2NullDefs.lean`, before any main proof) and\n   are closed by `audit/SG25Expected.lean`.\n5. `#sg_audit_local`.\n-/\n\n\n'
header = HEADER_TEXT
out = [header, helpers, "", dep, "", reg, "#sg_audit", "", "#sg25_dep_check", "",
       "#sg25_regularity_inputs", ""]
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
