"""SG-26: assemble audit/SG26Audit.lean (new file scripts/sg26_gen_audit.py, derived from the SG-25
generator; the frozen SG-25 generator stays unchanged).  Helpers (`open Lean Elab Command Meta` .. end of
`sgDepsPrefix`) are copied verbatim from audit/SG16Audit.lean (unchanged since SG-15, also used by
SG-17 … SG-25); the `#print axioms` list covers every declaration of the nine SG-26 modules whose name
has no apostrophe, read from the sources.
usage: python3 -I scripts/sg26_gen_audit.py | python3 -I scripts/sg26_guard.py write --audit-data audit/SG26Audit.lean"""
import re, sys
ROOT = "."
a16 = open(f"{ROOT}/audit/SG16Audit.lean", encoding="utf-8").read().split("\n")
start = a16.index("open Lean Elab Command Meta")
end = next(i for i, l in enumerate(a16) if l.startswith("open SingularityLab.Geometry in"))
helpers = "\n".join(a16[start:end]).rstrip() + "\n"
DEFS_M = ["Geometry/C2ExpDefs"]
CORE_M = ["Geometry/" + m for m in ["C2ExpDomain", "C2ExpLog", "C2ExpRadial"]]
CTL_M = ["Geometry/" + m for m in ["C2ExpCtlHalf", "C2ExpCtlTwo", "C2ExpCtlPW"]]
PW_M = ["Geometry/C2ExpCtlPW"]
C1_M = ["Geometry/C2ExpDefs", "Geometry/SG26Spec", "Geometry/SG26CtlSpec"]
SPEC_M = ["Geometry/SG26Spec", "Geometry/SG26CtlSpec"]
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
SP = G + "SG26Spec."
def grp(ms): return [n for m in ms for n in byMod[m]]
defNames = grp(DEFS_M); coreGeo = grp(CORE_M); ctlNames = grp(CTL_M)
specNames = grp(SPEC_M); pwNames = grp(PW_M)
coreNames = defNames + coreGeo
assert sorted(coreNames + ctlNames + specNames) == sorted(names)
coreDefs = [ST + n for n in ["expCurve", "expPoint", "expRead", "endPair"]]
for d in coreDefs: assert d in coreNames, d
assert sorted(coreDefs) == sorted(defNames), sorted(defNames)
ctlDefs = [PWn + "gamNpi"]
for d in ctlDefs: assert d in ctlNames, d
specs = [SP + n for n in ["ExpDomainProps", "ExpZeroProps", "ExpLogProps", "ExpRadialProps",
    "ExpGaussProps", "ExpCommonDomain", "ExpZeroSection", "ExpTwoPointLog", "ExpRadial", "ExpGauss",
    "UniformLocalExp", "ExpChartChange", "ControlHalfExp", "NegativeHalfExpDomain",
    "ControlTwoChartExp", "jPWpi", "ControlPWExpKernel"]]
assert sorted(specs) == sorted(specNames), sorted(specNames)
coreHead = [ST + n for n in ["uniformLocalExp", "expCommonDomain", "expZeroSection", "expTwoPointLog",
    "expRadial", "expGauss", "expChartChange"]]
coreKey = [ST + n for n in ["exists_tube_ball", "exp_tube", "domainProps_of_tube", "zeroProps_of_tube",
    "exists_log", "radialProps_of_tube", "gaussProps_of_tube", "famC_radial", "LocRep.varEq",
    "IsSpacetimeGeodesic.comp_mul", "famC_zero", "phaseRead_famC_init"]] + \
    [C + "hasFDerivAt_geodesicField_zero", C + "IsGeodesic.comp_mul", G + "prod_fst_equiv"]
coreMore = [ST + n for n in ["vel_const_curve", "phaseRead_famC_zero", "Ioo_half_subset",
    "vel_mul_reparam"]]
for h in coreHead + coreKey + coreMore: assert h in coreNames, h
assert sorted(coreHead + coreKey + coreMore + coreDefs) == sorted(coreNames), sorted(set(coreNames) - set(coreHead + coreKey + coreMore + coreDefs))
ctlHead = [HS + "controlHalfExp", HS + "negativeHalfExpDomain", TC + "controlTwoChartExp",
    PWn + "controlPWExpKernel"]
headline = coreHead + coreKey + coreMore + ctlHead + [HS + n for n in ["chart_affine",
    "line_isSpacetimeGeodesic"]] + [TC + n for n in ["gamma_mul_geo", "famC_eMinus_axis",
    "famC_ePlus_axis", "norm_smul_ev_le"]] + [PWn + n for n in ["gamNpi_geo", "hasDerivAt_gamNpi",
    "vel_gamNpi", "covDA_gamNpi", "alongDiffAt_gamNpi", "riemA_gamNpi", "hasDerivAt_jPWpi",
    "covDA_jPWpi", "jPWpi_jacobi"]]
for h in headline: assert h in names, h
assert len(headline) == len(set(headline))
c1Names = grp(C1_M)
prodThms = [n for n in names if kind[n] in ("theorem", "lemma") and n not in c1Names]
# metric-independent frozen tools the core may reuse (contract §2: the SG-23/SG-24/SG-25 list, unchanged)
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
    "C2ExpRadial"]] + \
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
    "C2RadialCtlTwo", "SG24CtlSpec", "C2ConjCtlHalf", "SG25CtlSpec", "SG26CtlSpec"]] + \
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
pos = [(ST + "uniformLocalExp", ST + "exists_log"),
       (ST + "uniformLocalExp", ST + "domainProps_of_tube"),
       (ST + "uniformLocalExp", ST + "zeroProps_of_tube"),
       (ST + "uniformLocalExp", ST + "radialProps_of_tube"),
       (ST + "uniformLocalExp", ST + "gaussProps_of_tube"),
       (ST + "exists_log", ST + "exists_tube_ball"),
       (ST + "exists_log", "HasStrictFDerivAt.toOpenPartialHomeomorph"),
       (ST + "exists_log", "OpenPartialHomeomorph.contDiffAt_symm"),
       (ST + "exists_log", "OpenPartialHomeomorph.hasFDerivAt_symm"),
       (ST + "exists_log", "ContinuousLinearEquiv.isOpen"),
       (ST + "exists_log", G + "prod_fst_equiv"),
       (ST + "exists_tube_ball", ST + "exp_tube"),
       (ST + "exp_tube", ST + "locRep_along"),
       (ST + "exp_tube", ST + "isSpacetimeGeodesic_const"),
       (ST + "exp_tube", "IsCompact.eventually_forall_of_forall_eventually"),
       (ST + "domainProps_of_tube", ST + "LocRep.read"),
       (ST + "domainProps_of_tube", ST + "LocRep.read_slice"),
       (ST + "domainProps_of_tube", ST + "phaseRead_famC_init"),
       (ST + "zeroProps_of_tube", ST + "LocRep.varEq"),
       (ST + "zeroProps_of_tube", C + "hasFDerivAt_geodesicField_zero"),
       (ST + "zeroProps_of_tube", ST + "phaseRead_famC_zero"),
       (ST + "LocRep.varEq", ST + "LocRep.outFlow"),
       (ST + "famC_zero", ST + "isSpacetimeGeodesic_const"),
       (ST + "radialProps_of_tube", ST + "famC_radial"),
       (ST + "famC_radial", ST + "IsSpacetimeGeodesic.comp_mul"),
       (ST + "famC_radial", ST + "famC_spec"),
       (ST + "famC_radial", ST + "famC_zero"),
       (ST + "IsSpacetimeGeodesic.comp_mul", C + "IsGeodesic.comp_mul"),
       (ST + "gaussProps_of_tube", ST + "LocRep.variation"),
       (ST + "gaussProps_of_tube", ST + "LocRep.varEq"),
       (ST + "gaussProps_of_tube", ST + "jacobi_tangent_affine"),
       (ST + "gaussProps_of_tube", ST + "radialProps_of_tube"),
       (ST + "gaussProps_of_tube", ST + "gA_chart"),
       (ST + "expChartChange", G + "trD_comp"),
       (HS + "controlHalfExp", ST + "uniformLocalExp"),
       (HS + "controlHalfExp", HS + "chart_affine"),
       (HS + "controlHalfExp", HS + "line_isSpacetimeGeodesic"),
       (HS + "negativeHalfExpDomain", HS + "chart_affine"),
       (TC + "controlTwoChartExp", ST + "uniformLocalExp"),
       (TC + "controlTwoChartExp", ST + "expChartChange"),
       (TC + "famC_eMinus_axis", ST + "locRep_along"),
       (TC + "famC_ePlus_axis", ST + "locRep_along"),
       (TC + "gamma_mul_geo", ST + "IsSpacetimeGeodesic.comp_mul"),
       (PWn + "controlPWExpKernel", ST + "locRep_along"),
       (PWn + "controlPWExpKernel", ST + "LocRep.variation"),
       (PWn + "controlPWExpKernel", ST + "LocRep.varEq"),
       (PWn + "controlPWExpKernel", ST + "IsJacobiAlong.eqOn"),
       (PWn + "controlPWExpKernel", PWn + "jPWpi_jacobi"),
       (PWn + "gamNpi_geo", ST + "IsSpacetimeGeodesic.comp_mul")]
for a, b in pos: assert a in names, a

posL = ",\n    ".join("(``" + a + ", ``" + b + ")" for a, b in pos)

dep = f'''open SingularityLab.Geometry in
elab "#sg26_dep_check" : command => do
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
  -- (1) the general SG-26 core may reach only: the pointwise Lorentz algebra / Koszul helpers, the
  -- SG-17 `C²` layer, the SG-18 covariance layer, the SG-19 space-time core, the SG-20 core, the
  -- SG-21 input definitions/core/analysis layer, the SG-22 C1 property blocks and core, the SG-23 C1
  -- file, core and s-only integral tool, the SG-24 C1 file and general `C²` core, the SG-25 C1 file
  -- and core, the SG-26 C1 file (SG26Spec, C2ExpDefs) and core, the matrix-ODE vocabulary, and --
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
  -- (3) no SG-26 post-C1 production theorem is stored in an input construction, an internal core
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
  -- (5) positive controls: the SG-26 main root really calls the log, domain, zero-section, radial and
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
  logInfo m!"SG-DEP PASS: SG-26 modules {{counts.map (·.2) |>.foldl (·+·) 0}} constants across {{counts.length}} modules; {{coreAll.length}} core constants reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth exp / normal neighbourhood / second/length variation / non-maximality / conjugate / control / bridge / HP constant (frozen metric-independent tools reached: {{reusedCore.size}}, all on the reuse list; Lorentz/LeviCivita algebra constants: {{frozenCore.size}}); {{ctlAll.length}} control constants never reach the old smooth SecondVariation / LengthVariation / NonMaximal / Conjugate / ConjugateNull / NullNonMax / IndexForm / Jacobi / AlongFrame / flow / exp / HP modules, and outside the plane-wave control ({{pwAll.length}} constants, one-way smooth→C² bridge permitted) stay inside core + SG-17 … SG-25 layers + their targets + Minkowski pointwise form + reuse list with no bridge; {len(coreDefs) + len(ctlDefs)} constructions and {{specAll.length}} C1 targets/blocks/inputs store no SG-26 post-C1 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; {{pos.length}} positive calls"
'''

reg = f'''open SingularityLab.Geometry in
elab "#sg26_regularity_inputs" : command => do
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
    ``SG26Spec.ExpRadialProps, ``SG26Spec.ExpGaussProps, ``ContinuousLinearEquiv, ``fderiv]
  let smoothPre : List Name := [`SingularityLab.Geometry.LorentzMetric,
    `SingularityLab.Geometry.LorentzSpacetime, `SingularityLab.Geometry.Minkowski,
    `SingularityLab.Geometry.StrictC2, `SingularityLab.Geometry.TwoChart,
    `SingularityLab.Analysis.FlowSmooth, `SingularityLab.Analysis.Nemytskii,
    `SingularityLab.Geometry.ChartChange, `SingularityLab.Geometry.GeodesicFlow,
    `SingularityLab.Geometry.ExpMap, `SingularityLab.Geometry.HalfSpace,
    `SingularityLab.Geometry.PlaneWave]
  -- the seven general C1 targets (their values, i.e. the actual hypotheses) and the core theorems
  -- closing them (whose types must be exactly these targets).  No normal-neighbourhood, log,
  -- invertibility, Gauss, exp-regularity or causal input may occur among the binders.
  let targets : List (Name × Name) := [
    (``SG26Spec.UniformLocalExp, ``LorentzSpacetimeC2.uniformLocalExp),
    (``SG26Spec.ExpCommonDomain, ``LorentzSpacetimeC2.expCommonDomain),
    (``SG26Spec.ExpZeroSection, ``LorentzSpacetimeC2.expZeroSection),
    (``SG26Spec.ExpTwoPointLog, ``LorentzSpacetimeC2.expTwoPointLog),
    (``SG26Spec.ExpRadial, ``LorentzSpacetimeC2.expRadial),
    (``SG26Spec.ExpGauss, ``LorentzSpacetimeC2.expGauss),
    (``SG26Spec.ExpChartChange, ``LorentzSpacetimeC2.expChartChange)]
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
  logInfo m!"SG-REG-INPUT PASS: {{targets.length}} general SG-26 targets over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with {{nBind}} hypothesis binders (closed by theorems of exactly these types): no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, PlaneWave, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22 … SG-26 property-block / LocRep / famC / exp construction / log / inverse / equivalence / fderiv / existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise; the binders are only the chart, its atlas membership, the point and its source membership (chart coordination: the two charts, their atlas membership, the data and the overlap membership `e.symm x ∈ e'.source`); {{nC1}} C1Along binders"
'''

HEADER_TEXT = 'import SingularityLab\n\n/-!\n# SG-26 audit (whole library: SG-01 … SG-26 modules)\n\n1. `#sg_audit` — whole-library constant enumeration, axiom closures, elision classification;\n   fails on any axiom outside `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.\n   (Helpers copied verbatim from `audit/SG16Audit.lean`.)\n2. `#sg26_dep_check` — dependency layering for the nine SG-26 modules:\n   * the **core** (`C2ExpDefs`, `C2ExpDomain`, `C2ExpLog`, `C2ExpRadial`) reaches neither the smooth\n     `LorentzMetric` nor the smooth `LorentzSpacetime`; its project dependencies lie in the\n     Lorentz/Koszul algebra, the SG-17 … SG-25 `C²` layers, the C1 files `SG22Spec` … `SG26Spec`,\n     the matrix-ODE vocabulary, plus — from the frozen `Spacetime`/`Along`/`AlongODE`/`Frame`/\n     `ParamIntegral` modules — only the listed metric-independent tools (the old smooth exponential\n     map, normal neighbourhood, second/length variation, non-maximality and conjugate modules are\n     never reached);\n   * the **controls** (`C2ExpCtlHalf`, `C2ExpCtlTwo`, `C2ExpCtlPW`) never reach the old smooth\n     SecondVariation/LengthVariation/NonMaximal/Conjugate/ConjugateNull/NullNonMax/IndexForm/Jacobi/\n     AlongFrame/flow/exp/HP modules; only the plane-wave control uses the one-way smooth→`C²` bridge;\n   * no SG-26 post-C1 production theorem is stored in an input construction or a C1\n     target/property block;\n   * `LorentzSpacetimeC2` keeps exactly the seven SG-19 fields;\n   * positive controls: the main root calls the log/domain/zero/radial/Gauss blocks; the log calls\n     Mathlib’s C¹ inverse function theorem on the actual `endPair`; the tube calls SG-22\n     `locRep_along` along the actual constant geodesic and the compact tube lemma; the zero section\n     calls the actual first variation and linearized spray; the radial block calls the actual affine\n     rescaling; Gauss calls the SG-22 actual variation and the SG-24 pairing lemma; the controls call\n     the general roots.\n3. `#sg26_regularity_inputs` — premise input audit of the seven general C1 targets.\n4. `#print axioms` of every SG-26 declaration whose name has no apostrophe, `#print` of the\n   constructions and C1 targets, `pp.all` of the headline types.  The expected targets were fixed at\n   C1 = a687b00 (`SG26Spec.lean`, `SG26CtlSpec.lean`, `C2ExpDefs.lean`, before any main proof) and\n   are closed by `audit/SG26Expected.lean`.\n5. `#sg_audit_local`.\n-/\n\n\n'
header = HEADER_TEXT
out = [header, helpers, "", dep, "", reg, "#sg_audit", "", "#sg26_dep_check", "",
       "#sg26_regularity_inputs", ""]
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
