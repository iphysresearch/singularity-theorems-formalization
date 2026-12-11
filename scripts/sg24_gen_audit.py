"""SG-24: assemble audit/SG24Audit.lean (new file scripts/sg24_gen_audit.py, derived from the SG-23
generator; the frozen SG-23 generator stays unchanged).  Helpers (`open Lean Elab Command Meta` .. end of
`sgDepsPrefix`) are copied verbatim from audit/SG16Audit.lean (unchanged since SG-15, also used by
SG-17 … SG-23); the `#print axioms` list covers every declaration of the eleven SG-24 modules whose name
has no apostrophe, read from the sources.
usage: python3 -I scripts/sg24_gen_audit.py | python3 -I scripts/sg24_guard.py write --audit-data audit/SG24Audit.lean"""
import re, sys
ROOT = "."
a16 = open(f"{ROOT}/audit/SG16Audit.lean", encoding="utf-8").read().split("\n")
start = a16.index("open Lean Elab Command Meta")
end = next(i for i, l in enumerate(a16) if l.startswith("open SingularityLab.Geometry in"))
helpers = "\n".join(a16[start:end]).rstrip() + "\n"
DEFS_M = ["Geometry/C2ConjDefs"]
CORE_M = ["Geometry/" + m for m in ["C2ConjAlong", "C2ConjIndex", "C2ConjFree", "C2ConjMain"]]
CTL_M = ["Geometry/" + m for m in ["C2ConjCtlPW", "C2ConjCtlTwo", "C2ConjCtlHalf"]]
PW_M = ["Geometry/C2ConjCtlPW"]
BRIDGE_M = ["Geometry/C2ConjBridge"]
C1_M = ["Geometry/C2ConjDefs", "Geometry/SG24Spec", "Geometry/SG24CtlSpec"]
SPEC_M = ["Geometry/SG24Spec", "Geometry/SG24CtlSpec"]
MODS = DEFS_M + CORE_M + CTL_M + BRIDGE_M + SPEC_M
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
SP = G + "SG24Spec."
def grp(ms): return [n for m in ms for n in byMod[m]]
defNames = grp(DEFS_M); coreGeo = grp(CORE_M); ctlNames = grp(CTL_M)
specNames = grp(SPEC_M); pwNames = grp(PW_M); bridgeNames = grp(BRIDGE_M)
coreNames = defNames + coreGeo
assert sorted(coreNames + ctlNames + bridgeNames + specNames) == sorted(names)
coreDefs = [G + "conjBump", G + "conjCorrector", G + "conjEps"] + [ST + n for n in
    ["IsConjugateAlong", "indexBilin", "bilinDensity"]]
for d in coreDefs: assert d in coreNames, d
ctlDefs = []
specs = [SP + n for n in ["ConjugateBridge", "JacobiParallelC1", "JacobiTangentAffine",
    "ConjugateOrthogonal", "BrokenJacobiIndex", "ProperTimeFreeProps", "TimelikeFreeVariation",
    "SpliceProps", "TimelikeSplice", "PiecewiseLongerProps", "ConjugateLonger", "jPW", "famPW",
    "ControlPWConjugate", "NegativeEndConjugate", "ControlTwoChartSplice",
    "NegativeFlatNoConjugate"]]
assert sorted(specs) == sorted(specNames), sorted(specNames)
coreHead = [G + n for n in ["conjugateLonger", "brokenJacobiIndex", "timelikeSplice",
    "timelikeFreeVariation", "jacobiParallelC1", "jacobiTangentAffine", "conjugateOrthogonal"]]
coreKey = [ST + n for n in ["conjugate_orthogonal", "indexDensity_add_smul", "properTimeFreeProps",
    "c1Along_of_jacobi", "c1Along_of_parallel", "jacobi_tangent_affine"]]
coreMore = [ST + n for n in ["exists_chart_interval", "contDiffAt_of_hasDerivAt_on", "jacobi_zero",
    "covDA_fsmul", "riemA_add_smul", "riemA_smul", "indexDensity_smul",
    "indexDensity_intervalIntegrable", "bilinDensity_intervalIntegrable",
    "hasDerivAt_gA_covDA_jacobi", "covDA_zero_field", "indexDensity_zero_field",
    "indexForm_zero_field", "radialSlice_zero_field", "futureTimelike_geodesic",
    "properTimeC2_geodesic"]] + [G + n for n in ["rep_fsmul", "rep_add_smul", "c1Along_fsmul",
    "c1Along_add_smul", "c1Along_smul", "C1Along.alongDiffAt", "contDiff_conjBump", "rep_zero_field",
    "c1Along_zero_field"]]
for h in coreHead + coreKey + coreMore: assert h in coreNames, h
ctlHead = [G + n for n in ["controlPWConjugate", "negativeEndConjugate", "controlTwoChartSplice",
    "negativeFlatNoConjugate"]]
bridgeHead = [G + "conjugateBridge"]
assert sorted(bridgeHead) == sorted(bridgeNames)
headline = coreHead + coreKey + coreMore + ctlHead + bridgeHead + [PWn + n for n in ["covDA_pw_e2",
    "riemA_pw_e2", "jPW_jacobi", "pw_conj", "isGeodesic_transverseLine", "radialVar_jPW",
    "energy_jPW"]] + [G + "flat_jacobi_zero"]
for h in headline: assert h in names, h
assert len(headline) == len(set(headline))
c1Names = grp(C1_M)
prodThms = [n for n in names if kind[n] in ("theorem", "lemma") and n not in c1Names]
# metric-independent frozen tools the core may reuse (contract §2: the SG-23 list, unchanged)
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
    "C2ConjFree", "C2ConjMain"]] + \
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
    "C2RadialCtlTwo", "SG24CtlSpec"]] + \
    ["SingularityLab." + m.replace("/", ".") for m in CTL_M]
# banned for every control: old smooth second/length variation, non-maximality, conjugate/focal,
# old Jacobi/AlongFrame, smooth flow/Nemytskii/exp, HP
ctlBanned = [P + m for m in ["SecondVariation", "LengthVariation", "NonMaximal", "Conjugate",
    "ConjugateNonMax", "ConjugateNull", "NullNonMax", "Focal", "IndexForm",
    "GeodesicFlow", "GeodesicFamily", "GeodesicFamilyP", "ExpMap", "Jacobi", "AlongFrame",
    "HawkingPenrose", "ClassicalHP"]] + ["SingularityLab.Analysis.FlowSmooth",
    "SingularityLab.Analysis.Nemytskii"]
# banned for the smooth<->C2 conjugacy bridge (which necessarily reaches the smooth predicate)
bridgeBanned = [P + m for m in ["SecondVariation", "LengthVariation", "NonMaximal",
    "ConjugateNonMax", "NullNonMax", "Focal", "IndexForm", "GeodesicFlow", "GeodesicFamily",
    "GeodesicFamilyP", "ExpMap", "HawkingPenrose", "ClassicalHP", "Causal", "CausalCurve"]] + \
    ["SingularityLab.Analysis.FlowSmooth", "SingularityLab.Analysis.Nemytskii"]
# banned for the non-plane-wave controls only (the plane-wave controls use the one-way bridge and
# the frozen smooth space-time structure, whose chart compatibility is stated with ChartChange.pullForm)
ctlBannedNonPW = [P + m for m in ["ChartChange", "C2SpacetimeBridgeDefs", "C2SpacetimeBridge", "C2ChartBridge",
    "C2AlongBridge", "C2Bridge"]]
pos = [(G + "conjugateLonger", G + "brokenJacobiIndex"),
       (G + "conjugateLonger", G + "timelikeSplice"),
       (G + "conjugateLonger", ST + "exists_parallelAlong"),
       (G + "conjugateLonger", ST + "radialSlice_zero_field"),
       (ST + "radialSlice_zero_field", ST + "radialVar_of_zero"),
       (G + "brokenJacobiIndex", ST + "conjugate_orthogonal"),
       (G + "brokenJacobiIndex", ST + "indexDensity_add_smul"),
       (G + "brokenJacobiIndex", ST + "hasDerivAt_gA_covDA_jacobi"),
       (G + "brokenJacobiIndex", ST + "c1Along_of_jacobi"),
       (G + "brokenJacobiIndex", ST + "c1Along_of_parallel"),
       (G + "brokenJacobiIndex", ST + "IsParallelAlong.gA_const"),
       (ST + "indexDensity_add_smul", C + "tidal_form_symm"),
       (ST + "indexDensity_intervalIntegrable", G + "radialSecondVariation"),
       (ST + "hasDerivAt_gA_covDA_jacobi", ST + "hasDerivAt_gA"),
       (ST + "conjugate_orthogonal", ST + "jacobi_tangent_affine"),
       (ST + "conjugate_orthogonal", ST + "IsJacobiAlong.eqOn₂"),
       (ST + "conjugate_orthogonal", G + "IsLorentzian.pos_of_perp_timelike"),
       (ST + "jacobi_tangent_affine", ST + "hasDerivAt_gA"),
       (ST + "jacobi_tangent_affine", C + "g_riem_tangent"),
       (ST + "c1Along_of_jacobi", ST + "isJacobiAlong_iff_chart"),
       (ST + "c1Along_of_jacobi", C + "IsJacobiField.hasDerivAt_sys"),
       (ST + "c1Along_of_parallel", ST + "parallelAt_iff_chart"),
       (G + "timelikeSplice", G + "timelikeFreeVariation"),
       (G + "timelikeSplice", AN + "lt_of_deriv2_pos"),
       (G + "timelikeFreeVariation", ST + "properTimeFreeProps"),
       (G + "timelikeFreeVariation", ST + "radial_uniform"),
       (ST + "properTimeFreeProps", ST + "future_tube"),
       (ST + "properTimeFreeProps", ST + "gPU_zero_eq_zero"),
       (ST + "properTimeFreeProps", ST + "energyProps"),
       (ST + "properTimeFreeProps", AN + "hasDerivAt_integral_of_sDeriv"),
       (G + "controlPWConjugate", G + "conjugateLonger"),
       (G + "controlPWConjugate", PWn + "pw_conj"),
       (PWn + "pw_conj", PWn + "jPW_jacobi"),
       (PWn + "jPW_jacobi", PWn + "riemA_pw_e2"),
       (PWn + "riemA_pw_e2", PWn + "riem_eq"),
       (PWn + "covDA_pw_e2", PWn + "Γ_axis"),
       (G + "negativeEndConjugate", G + "timelikeSecondVariation"),
       (G + "negativeEndConjugate", PWn + "radialVar_jPW"),
       (PWn + "radialVar_jPW", ST + "maxGeo_spec"),
       (PWn + "radialVar_jPW", PWn + "isGeodesic_transverseLine"),
       (G + "controlTwoChartSplice", G + "timelikeSplice"),
       (G + "controlTwoChartSplice", G + "control_twoChart"),
       (G + "negativeFlatNoConjugate", G + "flat_jacobi_zero"),
       (G + "conjugateBridge", G + "LorentzSpacetime.toC2_isJacobiAlong_iff"),
       (G + "conjugateBridge", G + "LorentzSpacetime.toC2_isSpacetimeGeodesic_iff")]
for a, b in pos: assert a in names, a

posL = ",\n    ".join("(``" + a + ", ``" + b + ")" for a, b in pos)

dep = f'''open SingularityLab.Geometry in
elab "#sg24_dep_check" : command => do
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
  -- (1) the general SG-24 core may reach only: the pointwise Lorentz algebra / Koszul helpers, the
  -- SG-17 `C²` layer, the SG-18 covariance layer, the SG-19 space-time core, the SG-20 core, the
  -- SG-21 input definitions/core/analysis layer, the SG-22 C1 property blocks and core, the SG-23 C1
  -- file, core and s-only integral tool, the SG-24 C1 file (SG24Spec, C2ConjDefs) and core, the
  -- matrix-ODE vocabulary, and -- from the frozen modules `Spacetime`/`Along`/`AlongODE`/`Frame`/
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
  -- (2) controls: never the old smooth SecondVariation/LengthVariation/NonMaximal/Conjugate/IndexForm,
  -- old Jacobi/AlongFrame, smooth flow/Nemytskii/exp or HP; except the plane-wave controls (one-way
  -- smooth→C² bridge over the frozen smooth plane wave permitted), they stay inside core + SG-17 …
  -- SG-23 layers + their targets (StrictC2, TwoChart, two-chart control modules, the frozen pointwise
  -- Minkowski form, the SG-22 half-space input, the SG-23 controls) + reuse list, with no bridge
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
  -- (2b) the smooth↔C² conjugacy bridge may reach the smooth layer (its statement is about the
  -- smooth predicate) but never the old smooth variation/non-maximality/focal/index-form/flow/exp/
  -- causal/HP modules
  let bridgeBannedMods : List Name := {LN(bridgeBanned)}
  let bridgeAll : List Name := {L(bridgeNames)}
  for r in bridgeAll do
    let (ds, _, _) := sgDepsMod env r
    for n in ds.toList do
      if sgProjConst env n then
        match modOf n with
        | some m =>
          if bridgeBannedMods.contains m then
            throwError m!"SG-DEP FAIL: bridge constant {{r}} reaches {{n}} from {{m}}"
        | none => throwError m!"SG-DEP FAIL: bridge constant {{r}} reaches audit-local {{n}}"
  -- (3) no SG-24 post-C1 production theorem is stored in an input construction, an internal core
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
  -- (5) positive controls: the general SG-24 roots really call the broken-Jacobi index, the splice,
  -- the actual parallel transport, the SG-20 chart dictionaries/first-order Jacobi system/product
  -- rule/double-initial-value uniqueness, the C² tidal symmetry, the Lorentz positivity, the SG-23
  -- general root/tube/proper-time tools and lt_of_deriv2_pos; the controls call the general roots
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
  logInfo m!"SG-DEP PASS: SG-24 modules {{counts.map (·.2) |>.foldl (·+·) 0}} constants across {{counts.length}} modules; {{coreAll.length}} core constants reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth second/length variation / non-maximality / conjugate / exp / control / bridge / HP constant (frozen metric-independent tools reached: {{reusedCore.size}}, all on the reuse list; Lorentz/LeviCivita algebra constants: {{frozenCore.size}}); {{ctlAll.length}} control constants never reach the old smooth SecondVariation / LengthVariation / NonMaximal / Conjugate / IndexForm / Jacobi / AlongFrame / flow / exp / HP modules, and outside the plane-wave controls ({{pwAll.length}} constants, one-way smooth→C² bridge permitted) stay inside core + SG-17 … SG-23 layers + their targets + Minkowski pointwise form + reuse list with no bridge; {{bridgeAll.length}} bridge constants reach no old smooth variation / non-maximality / focal / index-form / flow / exp / causal / HP module; {len(coreDefs) + len(ctlDefs)} constructions and {{specAll.length}} C1 targets/blocks/inputs store no SG-24 post-C1 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; {{pos.length}} positive calls"
'''

reg = f'''open SingularityLab.Geometry in
elab "#sg24_regularity_inputs" : command => do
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
    ``LorentzSpacetimeC2.indexForm, ``LorentzSpacetimeC2.indexBilin, ``SG24Spec.ProperTimeFreeProps,
    ``SG24Spec.SpliceProps, ``SG24Spec.PiecewiseLongerProps, ``conjEps, ``conjCorrector,
    ``conjBump]
  let smoothPre : List Name := [`SingularityLab.Geometry.LorentzMetric,
    `SingularityLab.Geometry.LorentzSpacetime, `SingularityLab.Geometry.Minkowski,
    `SingularityLab.Geometry.StrictC2, `SingularityLab.Geometry.TwoChart,
    `SingularityLab.Analysis.FlowSmooth, `SingularityLab.Analysis.Nemytskii,
    `SingularityLab.Geometry.ChartChange, `SingularityLab.Geometry.GeodesicFlow,
    `SingularityLab.Geometry.ExpMap, `SingularityLab.Geometry.HalfSpace,
    `SingularityLab.Geometry.PlaneWave]
  -- the seven general C1 targets (their values, i.e. the actual hypotheses) and the core theorems
  -- closing them (whose types must be exactly these targets); the smooth↔C² bridge target is not a
  -- general C² root and is audited by `#sg24_dep_check` (2b)
  let targets : List (Name × Name) := [(``SG24Spec.ConjugateLonger, ``conjugateLonger),
    (``SG24Spec.BrokenJacobiIndex, ``brokenJacobiIndex),
    (``SG24Spec.TimelikeSplice, ``timelikeSplice),
    (``SG24Spec.TimelikeFreeVariation, ``timelikeFreeVariation),
    (``SG24Spec.ConjugateOrthogonal, ``conjugateOrthogonal),
    (``SG24Spec.JacobiParallelC1, ``jacobiParallelC1),
    (``SG24Spec.JacobiTangentAffine, ``jacobiTangentAffine)]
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
          else if hd == ``Ne then cls := "nontriviality D_tJ(t₀) ≠ 0"
          else if hd == ``LE.le then cls := "order of the parameters (degenerate first piece allowed)"
          else if hd == ``Membership.mem then cls := "membership"
          else if hd == ``LT.lt then cls := "order of the endpoints"
          else if hd == ``HasSubset.Subset then cls := "segment inside the parameter set"
          else if hd == ``Eq then cls := "equality of data (unit speed / zero values / junction match / P(t₁) = −D_tJ(t₁))"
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
  logInfo m!"SG-REG-INPUT PASS: {{targets.length}} general SG-24 targets over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with {{nBind}} hypothesis binders (closed by theorems of exactly these types): no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, PlaneWave, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22, SG-23 or SG-24 property-block / LocRep / famC / radial-family / energy / proper-time / index / corrector premise, an existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise; the only field regularity is {{nC1}} C1Along binders (single-piece and splice targets); the conjugacy input is the pure C² predicate or the actual Jacobi witness"
'''

HEADER_TEXT = 'import SingularityLab\n\n/-!\n# SG-24 audit (whole library: SG-01 … SG-24 modules)\n\n1. `#sg_audit` — whole-library constant enumeration, axiom closures, elision classification;\n   fails on any axiom outside `{propext, Classical.choice, Quot.sound}` or any declared `axiom`.\n   (Helpers copied verbatim from `audit/SG16Audit.lean`.)\n2. `#sg24_dep_check` — dependency layering for the eleven SG-24 modules:\n   * the **core** (`C2ConjDefs`, `C2ConjAlong`, `C2ConjIndex`, `C2ConjFree`, `C2ConjMain`) reaches\n     neither the smooth `LorentzMetric` nor the smooth `LorentzSpacetime`; its project dependencies lie in\n     the Lorentz/Koszul algebra, the SG-17 … SG-23 `C²` layers, the C1 files `SG23Spec`/`SG24Spec`,\n     the matrix-ODE vocabulary, plus — from the frozen `Spacetime`/`Along`/`AlongODE`/`Frame`/\n     `ParamIntegral` modules — only the listed metric-independent tools (the old smooth\n     second/length variation, non-maximality, conjugate and index-form modules are never reached);\n   * the **controls** (`C2ConjCtlPW`, `C2ConjCtlTwo`, `C2ConjCtlHalf`) never reach the old smooth\n     SecondVariation/LengthVariation/NonMaximal/Conjugate/IndexForm/Jacobi/AlongFrame/flow/exp/HP\n     modules; only the plane-wave controls use the one-way smooth→`C²` bridge;\n   * the **bridge** `C2ConjBridge` (smooth ↔ `C²` conjugacy) reaches no old smooth variation /\n     non-maximality / focal / index-form / flow / exp / causal / HP module;\n   * no SG-24 post-C1 production theorem is stored in an input construction, an internal\n     construction or a C1 target/property block;\n   * `LorentzSpacetimeC2` keeps exactly the seven SG-19 fields;\n   * positive controls: the main root calls the broken-Jacobi index, the splice and the actual\n     parallel transport; the index calls the SG-20 product rule, chart dictionaries, double-initial-\n     value uniqueness, the C² tidal symmetry and the Lorentz positivity; the splice calls the SG-23\n     general root/tube/proper-time tools and `lt_of_deriv2_pos`; the controls call the general roots.\n3. `#sg24_regularity_inputs` — premise input audit of the seven general C1 targets.\n4. `#print axioms` of every SG-24 declaration whose name has no apostrophe, `#print` of the\n   constructions and C1 targets, `pp.all` of the headline types.  The expected targets were fixed at\n   C1 = 63a9a48 (`SG24Spec.lean`, `SG24CtlSpec.lean`, `C2ConjDefs.lean`, before any main proof) and\n   are closed by `audit/SG24Expected.lean`.\n5. `#sg_audit_local`.\n-/\n\n\n'
header = HEADER_TEXT
out = [header, helpers, "", dep, "", reg, "#sg_audit", "", "#sg24_dep_check", "",
       "#sg24_regularity_inputs", ""]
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
