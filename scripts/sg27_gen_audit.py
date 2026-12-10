"""SG-27: assemble audit/SG27Audit.lean (new file scripts/sg27_gen_audit.py, derived from the SG-26
generator by scripts/derive history in logs/sg27_dev; the frozen SG-26 generator stays unchanged).
Helpers (`open Lean Elab Command Meta` .. end of `sgDepsPrefix`) are copied verbatim from
audit/SG16Audit.lean (unchanged since SG-15, also used by SG-17 … SG-26); the `#print axioms` list covers
every declaration of the ten SG-27 modules whose name has no apostrophe, read from the sources
(declaration keywords include `inductive`, for the metric-free skeleton `PWC2`).
usage: python3 -I scripts/sg27_gen_audit.py | python3 -I scripts/sg27_guard.py write --audit-data audit/SG27Audit.lean"""
import re, sys
ROOT = "."
a16 = open(f"{ROOT}/audit/SG16Audit.lean", encoding="utf-8").read().split("\n")
start = a16.index("open Lean Elab Command Meta")
end = next(i for i, l in enumerate(a16) if l.startswith("open SingularityLab.Geometry in"))
helpers = "\n".join(a16[start:end]).rstrip() + "\n"
DEFS_M = ["Geometry/C2CausalDefs"]
CORE_M = ["Geometry/" + m for m in ["C2CausalCone", "C2CausalRadial", "C2CausalPiece", "C2CausalPW",
    "C2CausalMain"]]
CTL_M = ["Geometry/" + m for m in ["C2CausalCtlHalf", "C2CausalCtlTwo"]]
PW_M = []
C1_M = ["Geometry/C2CausalDefs", "Geometry/SG27Spec", "Geometry/SG27CtlSpec"]
SPEC_M = ["Geometry/SG27Spec", "Geometry/SG27CtlSpec"]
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
                      r"(theorem|def|lemma|abbrev|structure|instance|inductive) (\S+)", line)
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
SP = G + "SG27Spec."
def grp(ms): return [n for m in ms for n in byMod[m]]
defNames = grp(DEFS_M); coreGeo = grp(CORE_M); ctlNames = grp(CTL_M)
specNames = grp(SPEC_M); pwNames = grp(PW_M)
coreNames = defNames + coreGeo
assert sorted(coreNames + ctlNames + specNames) == sorted(names)
inputDefs = [G + "PWC2", G + "chartBallSet", G + "logVec"] + [ST + n for n in ["coneT", "coneC0",
    "coneC", "IsFutureCausalC1On", "TLPiece", "CCPiece", "IsPWFutureTimelikeC2",
    "IsPWFutureCausalC2", "logQ", "logRho", "logRel0", "logRelT", "radialC", "ChronIn", "CausIn"]]
assert sorted(inputDefs) == sorted(defNames), sorted(defNames)
coreDefs = inputDefs + [ST + "chartSpeedC2"]
for d in coreDefs: assert d in coreNames, d
ctlDefs = []
specs = [SP + n for n in ["LocalCausalDataProps", "RadialVelocityProps", "QDerivProps",
    "SinglePieceCausalProps", "SinglePieceTimelikeProps", "PWProperTimeProps",
    "PWCausalCompareProps", "PWTimelikeCompareProps", "LocalConnectProps", "RadialMaxProps",
    "LocalComparisonAt", "LocalCausalData", "LocalPieceComparison", "PWProperTime",
    "LocalPWComparison", "LocalCausalComparison", "sigH0", "sigH1", "cornerH", "qTH", "qNH", "qSH",
    "qPH", "qBH", "ControlHalfCorner", "ControlHalfBoundary", "sigT0", "sigT1", "cornerT",
    "ControlTwoChartCompare"]]
assert sorted(specs) == sorted(specNames), sorted(specNames)
coreHead = [ST + n for n in ["localCausalComparison", "localCausalData", "localPieceComparison",
    "pwProperTime", "localPWComparison", "localComparisonAt_exists"]]
coreKey = [ST + n for n in ["piece_causal", "piece_timelike_log", "timelike_perturbation",
    "perturb_constants", "eventually_coneT_of_zero", "rho_deriv_nonneg", "log_radial",
    "hasDerivAt_logQ", "hasDerivAt_log", "qDerivProps", "radialVelocityProps", "radial_cone_all",
    "radial_norm", "radial_hasDerivAt", "radial_ne_zero", "pwProperTimeProps", "pw_integrable",
    "pw_properTime_add", "properTime_congr_piece", "pw_compare", "pw_compare_timelike",
    "piece_chart_cone", "piece_chart_coneT", "exists_T0_ball", "exists_inner", "expLogProps_mono",
    "radial_basic", "radial_gA", "radial_properTime", "radial_ccPiece", "radial_tlPiece",
    "radial_zero_log"]] + [G + "SG27Cone." + n for n in ["T_ne_of_causal", "inner_neg_of_timelike",
    "inner_nonpos_of_causal", "parallel_of_inner_zero", "reverse_cs"]]
for h in coreHead + coreKey: assert h in coreNames, h
# every remaining core declaration is a helper (listed in the audit for the record)
coreMore = [n for n in coreNames if n not in coreHead + coreKey + coreDefs]
assert sorted(coreHead + coreKey + coreMore + coreDefs) == sorted(coreNames)
ctlHead = [HS + "controlHalfCorner", HS + "controlHalfBoundary", TC + "controlTwoChartCompare"]
for h in ctlHead: assert h in ctlNames, h
headline = coreHead + coreKey + ctlHead + [ST + "tlPiece_of_chart"] + [HS + n for n in ["log_half",
    "expRead_small", "line_tlPiece", "line_properTime"]] + [TC + n for n in ["rootM", "rootP",
    "cornerT_pieces", "cornerT_in", "cornerT_gA", "cornerT_properTime", "lineT_tlPiece"]]
for h in headline: assert h in names, h
assert len(headline) == len(set(headline))
c1Names = grp(C1_M)
prodThms = [n for n in names if kind[n] in ("theorem", "lemma") and n not in c1Names]
# metric-independent frozen tools the core may reuse (contract §2: the SG-23 … SG-26 list, unchanged)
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
    "C2NullCorr", "C2NullScreen", "C2NullMain", "C2ExpDefs", "SG26Spec", "C2ExpDomain", "C2ExpLog",
    "C2ExpRadial", "C2CausalDefs", "SG27Spec", "C2CausalCone", "C2CausalRadial", "C2CausalPiece",
    "C2CausalPW", "C2CausalMain"]] + \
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
    "C2RadialCtlTwo", "SG24CtlSpec", "C2ConjCtlHalf", "SG25CtlSpec", "SG26CtlSpec",
    "C2ExpCtlHalf", "C2ExpCtlTwo", "SG27CtlSpec"]] + \
    ["SingularityLab." + m.replace("/", ".") for m in CTL_M]
# banned for every control: old smooth second/length variation, non-maximality, conjugate/focal,
# old Jacobi/AlongFrame, smooth flow/Nemytskii/exp, old smooth causal/normal layers, HP
ctlBanned = [P + m for m in ["SecondVariation", "LengthVariation", "NonMaximal", "Conjugate",
    "ConjugateNonMax", "ConjugateNull", "NullNonMax", "Focal", "IndexForm",
    "GeodesicFlow", "GeodesicFamily", "GeodesicFamilyP", "ExpMap", "Jacobi", "AlongFrame",
    "HawkingPenrose", "ClassicalHP", "Causal", "CausalCurve", "LocalNormal", "LocalCausal",
    "LocalCausalChart", "ChartCausal"]] + ["SingularityLab.Analysis.FlowSmooth",
    "SingularityLab.Analysis.Nemytskii"]
# banned for the (all non-plane-wave) controls
ctlBannedNonPW = [P + m for m in ["ChartChange", "C2SpacetimeBridgeDefs", "C2SpacetimeBridge", "C2ChartBridge",
    "C2AlongBridge", "C2Bridge"]]
pos = [(ST + "localCausalComparison", ST + "localComparisonAt_exists"),
       (ST + "localComparisonAt_exists", ST + "uniformLocalExp"),
       (ST + "localComparisonAt_exists", ST + "exists_T0_ball"),
       (ST + "localComparisonAt_exists", ST + "exists_inner"),
       (ST + "localComparisonAt_exists", ST + "pw_compare"),
       (ST + "localComparisonAt_exists", ST + "pw_compare_timelike"),
       (ST + "localComparisonAt_exists", ST + "piece_causal"),
       (ST + "localComparisonAt_exists", ST + "piece_timelike_log"),
       (ST + "localComparisonAt_exists", ST + "radial_ccPiece"),
       (ST + "localComparisonAt_exists", ST + "radial_tlPiece"),
       (ST + "localComparisonAt_exists", ST + "radial_properTime"),
       (ST + "localComparisonAt_exists", ST + "radialVelocityProps"),
       (ST + "localComparisonAt_exists", ST + "qDerivProps"),
       (ST + "piece_causal", ST + "timelike_perturbation"),
       (ST + "piece_causal", ST + "piece_timelike_log"),
       (ST + "piece_causal", ST + "eventually_coneT_of_zero"),
       (ST + "piece_causal", ST + "rho_deriv_nonneg"),
       (ST + "timelike_perturbation", ST + "perturb_constants"),
       (ST + "perturb_constants", "Convex.norm_image_sub_le_of_norm_fderiv_le"),
       (ST + "perturb_constants", "ContDiffOn.continuousOn_fderiv_of_isOpen"),
       (ST + "perturb_constants", "IsCompact.exists_isMaxOn"),
       (ST + "piece_timelike_log", ST + "hasDerivAt_logQ"),
       (ST + "piece_timelike_log", ST + "log_radial"),
       (ST + "log_radial", ST + "radialVelocityProps"),
       (ST + "radialVelocityProps", ST + "radial_cone_all"),
       (ST + "radial_cone_all", ST + "radial_norm"),
       (ST + "radial_cone_all", "intermediate_value_Icc"),
       (ST + "radial_norm", ST + "gauss_of"),
       (ST + "hasDerivAt_logQ", ST + "gauss_of"),
       (ST + "hasDerivAt_logQ", ST + "hasDerivAt_log"),
       (ST + "exists_inner", "IsCompact.eventually_forall_of_forall_eventually"),
       (ST + "pw_compare", ST + "piece_causal"),
       (ST + "pw_compare", ST + "properTime_congr_piece"),
       (ST + "pw_compare", ST + "pw_properTime_add"),
       (ST + "pw_compare", ST + "piece_chart_cone"),
       (ST + "piece_chart_cone", ST + "gA_vel_chart"),
       (ST + "piece_chart_cone", ST + "isFutureVecC2_iff_chart"),
       (ST + "pwProperTimeProps", ST + "pw_integrable"),
       (HS + "controlHalfCorner", ST + "localComparisonAt_exists"),
       (HS + "controlHalfCorner", HS + "controlHalfExp"),
       (HS + "controlHalfCorner", ST + "radial_basic"),
       (HS + "controlHalfBoundary", ST + "localComparisonAt_exists"),
       (HS + "controlHalfBoundary", "UniqueDiffWithinAt.eq_deriv"),
       (TC + "controlTwoChartCompare", ST + "localComparisonAt_exists"),
       (TC + "controlTwoChartCompare", TC + "controlTwoChartExp"),
       (TC + "controlTwoChartCompare", ST + "pw_properTime_add")]
for a, b in pos: assert a in names, a

posL = ",\n    ".join("(``" + a + ", ``" + b + ")" for a, b in pos)

dep = f'''open SingularityLab.Geometry in
elab "#sg27_dep_check" : command => do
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
  -- (1) the general SG-27 core may reach only: the pointwise Lorentz algebra / Koszul helpers, the
  -- SG-17 `C²` layer, the SG-18 covariance layer, the SG-19 space-time core, the SG-20 core, the
  -- SG-21 input definitions/core/analysis layer, the SG-22 C1 property blocks and core, the SG-23 C1
  -- file, core and s-only integral tool, the SG-24 C1 file and general `C²` core, the SG-25 C1 file
  -- and core, the SG-26 C1 file and core, the SG-27 C1 file (SG27Spec, C2CausalDefs) and core, the
  -- matrix-ODE vocabulary, and --
  -- from the frozen modules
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
  -- (3) no SG-27 post-C1 production theorem is stored in an input construction, an internal core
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
  -- (5) positive controls (SG-27): the main root really calls the SG-26 root, the T₀ ball, the inner
  -- radius, the single pieces, the finite piecewise comparison and the radial blocks; the causal
  -- piece calls the timelike perturbation (compact Lipschitz constants via the actual Dg) and the
  -- timelike piece; Q′ calls Gauss; the radial cone calls norm conservation and intermediate
  -- values; the controls call the general data.  (SG-26 wording kept below for the record:) the
  -- SG-26 main root really calls the log, domain, zero-section, radial and
  -- Gauss blocks; the log calls Mathlib's C¹ inverse function theorem (strict-derivative local
  -- homeomorphism, contDiffAt_symm, hasFDerivAt_symm, openness of invertible maps) on the actual
  -- endPair; the tube calls SG-22 locRep_along along the actual constant geodesic and the compact tube
  -- lemma; the zero section calls the actual first variation and the actual linearized spray; the
  -- radial block calls the SG-26 actual affine rescaling and SG-19 maximal uniqueness; Gauss calls the
  -- SG-22 actual variation and the SG-24 actual pairing lemma; the controls call the general roots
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
  logInfo m!"SG-DEP PASS: SG-27 modules {{counts.map (·.2) |>.foldl (·+·) 0}} constants across {{counts.length}} modules; {{coreAll.length}} core constants reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth exp / normal neighbourhood / second/length variation / non-maximality / conjugate / control / bridge / HP constant (frozen metric-independent tools reached: {{reusedCore.size}}, all on the reuse list; Lorentz/LeviCivita algebra constants: {{frozenCore.size}}); {{ctlAll.length}} control constants never reach the old smooth SecondVariation / LengthVariation / NonMaximal / Conjugate / ConjugateNull / NullNonMax / IndexForm / Jacobi / AlongFrame / flow / exp / HP modules, and outside the plane-wave control ({{pwAll.length}} constants, one-way smooth→C² bridge permitted) stay inside core + SG-17 … SG-25 layers + their targets + Minkowski pointwise form + reuse list with no bridge; {len(coreDefs) + len(ctlDefs)} constructions and {{specAll.length}} C1 targets/blocks/inputs store no SG-27 post-C1 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; {{pos.length}} positive calls"
'''

reg = f'''open SingularityLab.Geometry in
elab "#sg27_regularity_inputs" : command => do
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
    ``LorentzSpacetimeC2.corrZ1, ``LorentzSpacetimeC2.corrZ2, ``LorentzSpacetimeC2.expCurve,
    ``LorentzSpacetimeC2.expPoint, ``LorentzSpacetimeC2.expRead, ``LorentzSpacetimeC2.endPair,
    ``SG26Spec.ExpDomainProps, ``SG26Spec.ExpZeroProps, ``SG26Spec.ExpLogProps,
    ``SG26Spec.ExpRadialProps, ``SG26Spec.ExpGaussProps, ``ContinuousLinearEquiv, ``fderiv,
    ``PWC2, ``chartBallSet, ``logVec, ``LorentzSpacetimeC2.coneT, ``LorentzSpacetimeC2.coneC0,
    ``LorentzSpacetimeC2.coneC, ``LorentzSpacetimeC2.IsFutureCausalC1On, ``LorentzSpacetimeC2.TLPiece,
    ``LorentzSpacetimeC2.CCPiece, ``LorentzSpacetimeC2.IsPWFutureTimelikeC2,
    ``LorentzSpacetimeC2.IsPWFutureCausalC2, ``LorentzSpacetimeC2.logQ, ``LorentzSpacetimeC2.logRho,
    ``LorentzSpacetimeC2.logRel0, ``LorentzSpacetimeC2.logRelT, ``LorentzSpacetimeC2.radialC,
    ``LorentzSpacetimeC2.ChronIn, ``LorentzSpacetimeC2.CausIn, ``SG27Spec.LocalComparisonAt,
    ``SG27Spec.LocalCausalDataProps, ``LorentzSpacetimeC2.IsFutureTimelikeC1On]
  let smoothPre : List Name := [`SingularityLab.Geometry.LorentzMetric,
    `SingularityLab.Geometry.LorentzSpacetime, `SingularityLab.Geometry.Minkowski,
    `SingularityLab.Geometry.StrictC2, `SingularityLab.Geometry.TwoChart,
    `SingularityLab.Analysis.FlowSmooth, `SingularityLab.Analysis.Nemytskii,
    `SingularityLab.Geometry.ChartChange, `SingularityLab.Geometry.GeodesicFlow,
    `SingularityLab.Geometry.ExpMap, `SingularityLab.Geometry.HalfSpace,
    `SingularityLab.Geometry.PlaneWave]
  -- the five general SG-27 C1 targets (their values, i.e. the actual hypotheses) and the core theorems
  -- closing them (whose types must be exactly these targets).  No normal-neighbourhood, log,
  -- invertibility, Gauss, cone-propagation, comparison, causal-relation or regularity input may occur
  -- among the binders.
  let targets : List (Name × Name) := [
    (``SG27Spec.LocalCausalComparison, ``LorentzSpacetimeC2.localCausalComparison),
    (``SG27Spec.LocalCausalData, ``LorentzSpacetimeC2.localCausalData),
    (``SG27Spec.LocalPieceComparison, ``LorentzSpacetimeC2.localPieceComparison),
    (``SG27Spec.PWProperTime, ``LorentzSpacetimeC2.pwProperTime),
    (``SG27Spec.LocalPWComparison, ``LorentzSpacetimeC2.localPWComparison)]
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
          else if hd == ``OpenPartialHomeomorph then cls := "an arbitrary chart (data)"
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
  logInfo m!"SG-REG-INPUT PASS: {{targets.length}} general SG-27 targets over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with {{nBind}} hypothesis binders (closed by theorems of exactly these types): no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, PlaneWave, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22 … SG-26 property-block / LocRep / famC / exp construction / log / inverse / equivalence / fderiv / existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise; the binders are only the chart, its atlas membership, the point and its source membership; {{nC1}} C1Along binders"
'''

HEADER_TEXT = 'import SingularityLab\n\n/-!\n# SG-27 audit (whole library: SG-01 … SG-27 modules)\n\n1. `#sg_audit` — whole-library constant enumeration, axiom closures, elision classification;\n   fails on any axiom outside `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.\n   (Helpers copied verbatim from `audit/SG16Audit.lean`.)\n2. `#sg27_dep_check` — dependency layering for the ten SG-27 modules:\n   * the **core** (`C2CausalDefs`, `C2CausalCone`, `C2CausalRadial`, `C2CausalPiece`, `C2CausalPW`,\n     `C2CausalMain`) reaches neither the smooth `LorentzMetric` nor the smooth `LorentzSpacetime`;\n     its project dependencies lie in the Lorentz/Koszul algebra, the SG-17 … SG-26 `C²` layers, the\n     C1 files `SG22Spec` … `SG27Spec`, the matrix-ODE vocabulary, plus — from the frozen\n     `Spacetime`/`Along`/`AlongODE`/`Frame`/`ParamIntegral` modules — only the listed\n     metric-independent tools (the old smooth causal-curve, normal-neighbourhood, local-causal,\n     exponential, variation, non-maximality and conjugate modules are never reached);\n   * the **controls** (`C2CausalCtlHalf`, `C2CausalCtlTwo`) never reach the old smooth\n     variation/non-maximality/conjugate/Jacobi/AlongFrame/flow/exp/causal/normal/HP modules nor any\n     smooth→`C²` bridge;\n   * no SG-27 post-C1 production theorem is stored in an input construction or a C1\n     target/property block;\n   * `LorentzSpacetimeC2` keeps exactly the seven SG-19 fields;\n   * positive controls: the main root calls the SG-26 root, the T₀ ball, the inner radius, the\n     single pieces, the finite piecewise comparison and the radial blocks; the causal piece calls the\n     timelike perturbation (compact Lipschitz constants from the actual `Dg`) and the timelike piece;\n     `Q′` calls Gauss; the radial cone calls norm conservation and intermediate values; the controls\n     call the general data.\n3. `#sg27_regularity_inputs` — premise input audit of the five general C1 targets.\n4. `#print axioms` of every SG-27 declaration whose name has no apostrophe, `#print` of the\n   constructions and C1 targets, `pp.all` of the headline types.  The expected targets were fixed at\n   C1 = c9a174a (`SG27Spec.lean`, `SG27CtlSpec.lean`, `C2CausalDefs.lean`, before any main proof) and\n   are closed by `audit/SG27Expected.lean`.\n5. `#sg_audit_local`.\n-/\n\n\n'
header = HEADER_TEXT
out = [header, helpers, "", dep, "", reg, "#sg_audit", "", "#sg27_dep_check", "",
       "#sg27_regularity_inputs", ""]
aposNames = [n for n in names if "'" in n]
# axiom-free constants: Lean prints "does not depend on any axioms", which the frozen structure checker
# (scripts/sg08r_integrity.py, regex "depends on axioms:") cannot pair with its request (sg27_run1 structure
# FAIL); their empty axiom closure is still checked by #sg_audit.  List from the sg27_run1 audit output.
AXIOM_FREE = [G + "logVec"]
for n in AXIOM_FREE: assert n in names, n
out += [f"#print axioms {n}" for n in names if "'" not in n and n not in AXIOM_FREE]
out += [""] + [f"-- no #print axioms request (apostrophe name; axioms in its #sg_audit entry): {n}" for n in aposNames]
out += [f"-- no #print axioms request (axiom-free; empty closure checked by #sg_audit): {n}" for n in AXIOM_FREE]
out += [""] + [f"#print {d}" for d in coreDefs + ctlDefs + specs]
out += ["", "open SingularityLab.Geometry", ""]
for h in headline:
    out += ["set_option pp.all true in", f"#check @{h}"]
out += ["", "#sg_audit_local", ""]
print(len(names), len(prodThms), len(aposNames), file=sys.stderr)
sys.stdout.write("\n".join(out))
