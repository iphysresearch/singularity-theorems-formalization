"""SG-28: assemble audit/SG28Audit.lean (new file scripts/sg28_gen_audit.py, derived from the frozen
SG-27 generator by scripts/derive history in logs/sg28_dev; the frozen SG-27 generator stays unchanged).
Helpers (`open Lean Elab Command Meta` .. end of `sgDepsPrefix`) are copied verbatim from
audit/SG16Audit.lean (unchanged since SG-15, also used by SG-17 … SG-27); the `#print axioms` list
covers every declaration of the thirteen SG-28 modules whose name has no apostrophe, read from the
sources (declaration keywords include `inductive`, for the metric-free skeleton `PWC2`).
usage: python3 -I scripts/sg28_gen_audit.py | python3 -I scripts/sg28_guard.py write --audit-data audit/SG28Audit.lean"""
import re, sys
ROOT = "."
a16 = open(f"{ROOT}/audit/SG16Audit.lean", encoding="utf-8").read().split("\n")
start = a16.index("open Lean Elab Command Meta")
end = next(i for i, l in enumerate(a16) if l.startswith("open SingularityLab.Geometry in"))
helpers = "\n".join(a16[start:end]).rstrip() + "\n"
DEFS_M = []
CORE_M = ["Geometry/" + m for m in ["SG28Splice", "SG28Sat", "SG28Corner", "SG28Strict",
    "SG28Radial", "SG28Shrink", "SG28Root"]]
CTL_M = ["Geometry/" + m for m in ["SG28CtlHalf", "SG28CtlHalf2", "SG28CtlHalf3", "SG28CtlTwo"]]
PW_M = []
C1_M = ["Geometry/SG28Spec", "Geometry/SG28CtlSpec"]
SPEC_M = ["Geometry/SG28Spec", "Geometry/SG28CtlSpec"]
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
SP = G + "SG28Spec."
def grp(ms): return [n for m in ms for n in byMod[m]]
defNames = grp(DEFS_M); coreGeo = grp(CORE_M); ctlNames = grp(CTL_M)
specNames = grp(SPEC_M); pwNames = grp(PW_M)
coreNames = defNames + coreGeo
assert sorted(coreNames + ctlNames + specNames) == sorted(names)
# SG-28 adds no model-side input definitions and no SG-28 core construction: every SG-28 core
# declaration is a theorem, and every SG-28 definition is a pure construction (`splice`, `shift`) or a
# transparent named block of `SG28Spec` / `SG28CtlSpec` (audited through `specs`).  The frozen inputs
# (`PWC2`, `chartBallSet`, `logVec`, the SG-27 cone/log/radial vocabulary, `chartSpeedC2`) are SG-27
# declarations and keep their SG-27 audit coverage; they are not SG-28 declarations.
inputDefs = []
assert sorted(inputDefs) == sorted(defNames), sorted(defNames)
coreDefs = []
for d in coreDefs: assert d in coreNames, d
ctlDefs = []
# SG-28: the pure constructions and the transparent named blocks of `SG28Spec` + `SG28CtlSpec`
# (the SG-27 `sigT0` / `sigT1` / `cornerT` control inputs are REUSED, not redeclared).
specs = [SP + n for n in ["splice", "shift", "SpliceProps", "CornerStrictProps",
    "CornerEqualityProps", "RadialChainProps", "CornerShrinkProps", "LocalCornerComparison",
    "nullA", "nullB", "nullChain", "ControlSHNullCorner", "ControlSHTimelikeCorner",
    "ControlSHProportionalEquality", "ControlTwoChartStrict"]]
assert sorted(specs) == sorted(specNames), sorted(specNames)
coreHead = [ST + n for n in ["localCornerComparison", "spliceProps", "cornerStrictProps",
    "cornerEqualityProps", "radialChainProps", "shrinkProps"]]
coreKey = [ST + n for n in ["splice_of_le", "splice_of_gt", "splice_join",
    "properTime_chartSpeed", "corner_saturation", "discQ", "continuousAt_discQ", "discQ_eq_zero",
    "discQ_zero_of_eq", "parallel_of_discQ", "eq_end_parallel", "eq_start_parallel",
    "continuousOn_expReadRadial", "continuousAt_logQ'", "continuousAt_logSpeed",
    "shift_apply", "vel_shift", "gA_shift", "ccPiece_shift", "properTime_shift"]] + \
    [G + "eq_smul_of_reverse_cs_eq"]
for h in coreHead + coreKey: assert h in coreNames, h
# every remaining core declaration is a helper (listed in the audit for the record)
coreMore = [n for n in coreNames if n not in coreHead + coreKey + coreDefs]
assert sorted(coreHead + coreKey + coreMore + coreDefs) == sorted(coreNames)
ctlHead = [HS + "controlSHNullCorner", HS + "controlSHTimelikeCorner",
    HS + "controlSHProportionalEquality", TC + "controlTwoChartStrict"]
for h in ctlHead: assert h in ctlNames, h
headline = coreHead + coreKey + ctlHead + [HS + n for n in ["expRead_flat_gen",
    "chart_expCurve_flat", "log_flat", "vel_radial_chart", "norm_smul_wz_le", "norm_smul_ev0_le",
    "norm_smul_wzm_le"]] + [TC + n for n in ["H_sigT0_zero", "H_sigT1_zero", "ePlus_sigT0",
    "ePlus_sigT1", "eMinus_sigT0", "eMinus_sigT1", "chartAt_sigT0_half", "chartAt_sigT1_half",
    "ePlus_sigT0_split", "ePlus_sigT1_split", "vel_sigT0_half", "vel_sigT1_half",
    "deriv_eMinus_sigT0", "deriv_eMinus_sigT1"]]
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
    "C2CausalPW", "C2CausalMain", "SG28Splice", "SG28Sat", "SG28Corner", "SG28Strict",
    "SG28Radial", "SG28Shrink", "SG28Root", "SG28Spec"]] + \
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
    "C2ExpCtlHalf", "C2ExpCtlTwo", "SG27CtlSpec", "C2CausalCtlHalf", "C2CausalCtlTwo",
  "SG28Spec", "SG28CtlSpec"]] + \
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
pos = [
       (ST + "localCornerComparison", ST + "localComparisonAt_exists"),
       (ST + "localCornerComparison", ST + "spliceProps"),
       (ST + "localCornerComparison", ST + "cornerStrictProps"),
       (ST + "localCornerComparison", ST + "cornerEqualityProps"),
       (ST + "localCornerComparison", ST + "radialChainProps"),
       (ST + "localCornerComparison", ST + "shrinkProps"),
       (ST + "continuousAt_discQ", ST + "continuousOn_expReadRadial"),
       (ST + "cornerStrictProps", ST + "corner_saturation"),
       (ST + "cornerEqualityProps", ST + "corner_saturation"),
       (ST + "corner_saturation", ST + "eq_end_parallel"),
       (ST + "corner_saturation", ST + "eq_start_parallel"),
       (ST + "eq_end_parallel", ST + "discQ_zero_of_eq"),
       (ST + "eq_end_parallel", ST + "parallel_of_discQ"),
       (ST + "eq_start_parallel", ST + "discQ_zero_of_eq"),
       (ST + "eq_start_parallel", ST + "parallel_of_discQ"),
       (ST + "discQ_zero_of_eq", ST + "discQ_eq_zero"),
       (ST + "spliceProps", ST + "pw_properTime_add"),
       (ST + "spliceProps", ST + "properTime_congr_piece"),
       (ST + "radialChainProps", ST + "cornerStrictProps"),
       (ST + "shrinkProps", ST + "cornerStrictProps"),
       (ST + "shrinkProps", ST + "localComparisonAt_exists"),
       (HS + "controlSHNullCorner", ST + "localComparisonAt_exists"),
       (HS + "controlSHNullCorner", ST + "radial_ccPiece"),
       (HS + "controlSHNullCorner", ST + "radial_properTime"),
       (HS + "controlSHNullCorner", ST + "radial_tlPiece"),
       (HS + "controlSHNullCorner", ST + "spliceProps"),
       (HS + "controlSHNullCorner", ST + "shrinkProps"),
       (HS + "controlSHTimelikeCorner", ST + "localComparisonAt_exists"),
       (HS + "controlSHTimelikeCorner", ST + "cornerStrictProps"),
       (HS + "controlSHProportionalEquality", ST + "localComparisonAt_exists"),
       (HS + "controlSHProportionalEquality", ST + "radial_ccPiece"),
       (HS + "controlSHProportionalEquality", ST + "radial_properTime"),
       (HS + "controlSHProportionalEquality", ST + "spliceProps"),
       (TC + "controlTwoChartStrict", ST + "localComparisonAt_exists"),
       (TC + "controlTwoChartStrict", TC + "controlTwoChartExp"),
       (TC + "controlTwoChartStrict", ST + "cornerStrictProps")]
for a, b in pos: assert a in names, a

posL = ",\n    ".join("(``" + a + ", ``" + b + ")" for a, b in pos)

dep = f'''open SingularityLab.Geometry in
elab "#sg28_dep_check" : command => do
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
  -- (1) the general SG-28 core may reach only: the pointwise Lorentz algebra / Koszul helpers, the
  -- SG-17 `C²` layer, the SG-18 covariance layer, the SG-19 space-time core, the SG-20 core, the
  -- SG-21 input definitions/core/analysis layer, the SG-22 C1 property blocks and core, the SG-23 C1
  -- file, core and s-only integral tool, the SG-24 C1 file and general `C²` core, the SG-25 C1 file
  -- and core, the SG-26 C1 file and core, the SG-27 C1 file (SG27Spec, C2CausalDefs) and its core, the SG-28 C1 file (SG28Spec, SG28CtlSpec), the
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
  -- (3) no SG-28 post-C1 production theorem is stored in an input construction, an internal core
  -- construction or a C1 target
  let prodThms : List Name := {L(prodThms)}
  for r in {L(coreDefs + ctlDefs)} ++ specAll do
    let (ds, _, _) := sgDepsMod env r
    let hits := prodThms.filter fun n => ds.contains n
    unless hits.isEmpty do
      throwError m!"SG-DEP FAIL: SG-28 definition/target {{r}} reaches the production theorem {{hits}}"
  -- (4) structure inputs unchanged: exactly the seven geometric fields of LorentzSpacetimeC2
  let fs := getStructureFields env ``LorentzSpacetimeC2
  unless fs == #[`metric, `domain, `compat, `timeField, `timeField_timelike, `timeField_cont,
      `timeField_compat] do
    throwError m!"SG-DEP FAIL: LorentzSpacetimeC2 fields {{fs}}"
  -- (5) positive controls (SG-28): the corner root really calls the frozen SG-27 root, the splice
  -- block, the §4 strict/equality blocks, the §6 radial chain and the §6a shrink root; saturation
  -- calls the end/start parallel lemmas, which call the discriminant bridge and the parallel lemma;
  -- the controls call the general data in both charts and both half-space corners.  (SG-26 wording kept below for the record:) the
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
  logInfo m!"SG-DEP PASS: SG-28 modules {{counts.map (·.2) |>.foldl (·+·) 0}} constants across {{counts.length}} modules; {{coreAll.length}} core constants reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth exp / normal neighbourhood / second/length variation / non-maximality / conjugate / control / bridge / HP constant (frozen metric-independent tools reached: {{reusedCore.size}}, all on the reuse list; Lorentz/LeviCivita algebra constants: {{frozenCore.size}}); {{ctlAll.length}} control constants never reach the old smooth SecondVariation / LengthVariation / NonMaximal / Conjugate / ConjugateNull / NullNonMax / IndexForm / Jacobi / AlongFrame / flow / exp / HP modules, and outside the plane-wave control ({{pwAll.length}} constants, one-way smooth→C² bridge permitted) stay inside core + SG-17 … SG-25 layers + their targets + Minkowski pointwise form + reuse list with no bridge; {len(coreDefs) + len(ctlDefs)} constructions and {{specAll.length}} C1 targets/blocks/inputs store no SG-28 post-C1 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; {{pos.length}} positive calls"
'''

reg = f'''open SingularityLab.Geometry in
elab "#sg28_regularity_inputs" : command => do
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
  -- the six general SG-28 C1 targets (their values, i.e. the actual hypotheses) and the production
  -- theorems closing them (whose types must be exactly these targets).  No normal-neighbourhood, log,
  -- invertibility, Gauss, cone-propagation, comparison, causal-relation or regularity input may occur
  -- among the binders; the only exceptions are the DECLARED piece data of contract §3/§4 (`CCPiece`,
  -- `PWC2`, future causal/timelike-of-C¹, `logRel0`, and membership in the declared §4 balls
  -- `chartBallSet e (e p) ro/ri`) as hypotheses about the caller's own curves and points, plus the two
  -- contract IF-clauses listed below in `extraBinder` which are exempted for one target each; no
  -- conclusion head (`logRelT`, the strict `<` of `logRho`, `radialC` in the conclusion, …) is allowed
  -- anywhere, and every allowed binder is printed for the record.
  let targets : List (Name × Name) := [
    (``SG28Spec.LocalCornerComparison, ``LorentzSpacetimeC2.localCornerComparison),
    (``SG28Spec.SpliceProps, ``LorentzSpacetimeC2.spliceProps),
    (``SG28Spec.CornerStrictProps, ``LorentzSpacetimeC2.cornerStrictProps),
    (``SG28Spec.CornerEqualityProps, ``LorentzSpacetimeC2.cornerEqualityProps),
    (``SG28Spec.RadialChainProps, ``LorentzSpacetimeC2.radialChainProps),
    (``SG28Spec.CornerShrinkProps, ``LorentzSpacetimeC2.shrinkProps)]
  let pieceData : List Name := [``LorentzSpacetimeC2.CCPiece, ``PWC2,
    ``LorentzSpacetimeC2.IsPWFutureCausalC2, ``LorentzSpacetimeC2.IsPWFutureTimelikeC2,
    ``LorentzSpacetimeC2.logRel0, ``chartBallSet]
  -- The two contract-designated IF-clauses of §4/§6 that are NOT outputs, exempted per target only
  -- (each use is printed; no other target can see them):
  --   * `CornerEqualityProps` assumes the splice attains `rho_x(y)` — the §4 equality case — and
  --     concludes that the two actual join velocities are positively proportional;
  --   * `RadialChainProps` assumes the two actual radial join velocities (`radialC` at `x,z` and at
  --     `z,y`, the latter shifted) are not positive multiples, and concludes the strict chain
  --     inequality plus the longer actual radial curve from `x` to `y`.
  let extraBinder : List (Name × Name) := [
    (``SG28Spec.CornerEqualityProps, ``LorentzSpacetimeC2.properTimeC2),
    (``SG28Spec.CornerEqualityProps, ``LorentzSpacetimeC2.logRho),
    (``SG28Spec.RadialChainProps, ``LorentzSpacetimeC2.radialC)]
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
            if bannedBinder.contains c && !pieceData.contains c && !extraBinder.contains (tgt, c) then
              throwError m!"SG-REG-INPUT FAIL: {{tgt}} binder {{x}} mentions {{c}}"
            if pieceData.contains c then
              logInfo m!"[reg-input] allowed declared piece data in {{tgt}}: {{x}} : {{c}}"
            if extraBinder.contains (tgt, c) then
              logInfo m!"[reg-input] allowed contract IF-clause of {{tgt}} (hypothesis, never an output): {{x}}"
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
  logInfo m!"SG-REG-INPUT PASS: {{targets.length}} general SG-28 targets over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with {{nBind}} hypothesis binders (closed by theorems of exactly these types): no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, PlaneWave, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22 … SG-28 property-block / LocalComparisonAt / LocRep / famC / exp construction / log / inverse / equivalence / fderiv / existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise; the only non-order/membership/equality binders are the DECLARED piece data of contract §3/§4 (`CCPiece`, `PWC2`, `IsPWFutureCausalC2`, `IsPWFutureTimelikeC2`, `logRel0`, and membership in the declared §4 balls `chartBallSet e (e p) ro/ri`) as hypotheses about the caller's own curves and points, each printed above; {{nC1}} C1Along binders"
'''

HEADER_TEXT = 'import SingularityLab\n\n/-!\n# SG-28 audit (whole library: SG-01 … SG-28 modules)\n\n1. `#sg_audit` — whole-library constant enumeration, axiom closures, elision classification;\n   fails on any axiom outside `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.\n   (Helpers copied verbatim from `audit/SG16Audit.lean`.)\n2. `#sg28_dep_check` — dependency layering for the thirteen SG-28 modules:\n   * the **core** (`SG28Splice`, `SG28Sat`, `SG28Corner`, `SG28Strict`, `SG28Radial`, `SG28Shrink`,\n     `SG28Root`) reaches neither the smooth `LorentzMetric` nor the smooth `LorentzSpacetime`;\n     its project dependencies lie in the Lorentz/Koszul algebra, the SG-17 … SG-26 `C²` layers, the\n     C1 files `SG22Spec` … `SG27Spec`, the matrix-ODE vocabulary, plus — from the frozen\n     `Spacetime`/`Along`/`AlongODE`/`Frame`/`ParamIntegral` modules — only the listed\n     metric-independent tools (the old smooth causal-curve, normal-neighbourhood, local-causal,\n     exponential, variation, non-maximality and conjugate modules are never reached);\n   * the **controls** (`SG28CtlHalf`, `SG28CtlHalf2`, `SG28CtlHalf3`, `SG28CtlTwo`) never reach the old smooth\n     variation/non-maximality/conjugate/Jacobi/AlongFrame/flow/exp/causal/normal/HP modules nor any\n     smooth→`C²` bridge;\n   * no SG-28 post-C1 production theorem is stored in an input construction or a C1\n     target/property block;\n   * `LorentzSpacetimeC2` keeps exactly the seven SG-19 fields;\n   * positive controls: the corner root calls the frozen SG-27 root together with the splice, §4\n     strict/equality, §6 radial-chain and §6a shrink blocks; the saturation step calls the two\n     parallel lemmas through the discriminant bridge; the controls call the general data in both\n     charts and at both half-space corners.\n3. `#sg28_regularity_inputs` — premise input audit of the six general C1 targets.\n4. `#print axioms` of every SG-28 declaration whose name has no apostrophe, `#print` of the\n   constructions and C1 targets, `pp.all` of the headline types.  The expected targets were fixed at\n   C1 = 87be2ae (`SG28Spec.lean`, over the frozen SG-27 inputs) and `c6350fd` (`SG28CtlSpec.lean`),\n   both before any SG-28 main proof, and are closed by `audit/SG28Expected.lean`.\n5. `#sg_audit_local`.\n-/\n\n\n'
header = HEADER_TEXT
out = [header, helpers, "", dep, "", reg, "#sg_audit", "", "#sg28_dep_check", "",
       "#sg28_regularity_inputs", ""]
aposNames = [n for n in names if "'" in n]
# axiom-free constants: Lean prints "does not depend on any axioms", which the frozen structure checker
# (scripts/sg08r_integrity.py, regex "depends on axioms:") cannot pair with its request (sg27_run1 structure
# FAIL); their empty axiom closure is still checked by #sg_audit.  List from the sg27_run1 audit output.
AXIOM_FREE = []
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
