import SingularityLab.Geometry.C2ConjMain

/-!
# SG-24 import control (general core only)

Importing **only** `SingularityLab.Geometry.C2ConjMain` must expose the general SG-24 results
(`conjugateLonger`, `brokenJacobiIndex`, `timelikeSplice`, `timelikeFreeVariation`,
`conjugateOrthogonal`, `jacobiParallelC1`, `jacobiTangentAffine`, the key core lemmas) and must
**not** bring into the closure the SG-24 control proofs (`C2ConjCtlPW`, `C2ConjCtlTwo`,
`C2ConjCtlHalf`), the smooth↔`C²` conjugacy bridge proof `C2ConjBridge`, the control C1 file
`SG24CtlSpec`, the SG-23 control proofs and control C1 file, the old smooth second-variation /
length-variation / non-maximality / conjugate non-maximality / null non-maximality / causal modules,
the plane-wave modules, the SG-22 … SG-19 control proofs and C1 target files, the strict-model
proofs, the smooth→`C²` bridge proof modules `C2SpacetimeBridge`/`C2AlongBridge`/`C2Bridge`/
`C2ChartBridge`, the `C^∞` flow / Nemytskii / exponential-map layers, the old smooth geodesic
flow/family layers or any HP root.

Disclosed (module level): the core states its results through the C1 file `SG24Spec` and the C1
input definitions `C2ConjDefs`.  Because the C1 bridge target `SG24Spec.ConjugateBridge` mentions
the smooth predicate `LorentzSpacetime.IsConjugateAlong` and `LorentzSpacetime.toC2`, the C1 file
imports `AlongFrame` (which imports the frozen smooth `ConjugateNull`/`Conjugate` chain) and the
one-way lowering definition `C2SpacetimeBridgeDefs`; these are present at module level only.  No
core constant reaches them (constant level, `#sg24_dep_check` in `audit/SG24Audit.lean`: the core
reaches neither `LorentzMetric` nor `LorentzSpacetime`).  The SG-23 disclosures (SG-23/SG-22 C1
files and input definitions, frozen `Minkowski`, `Analysis.ParamIntegral`, the frozen smooth
`Frame` chain with `Focal`/`Conjugate`/`IndexForm` at module level) carry over.

Run: `lake env lean -DautoImplicit=false audit/SG24ImportControl.lean`.
-/

open Lean Elab Command

#check @SingularityLab.Geometry.conjugateLonger
#check @SingularityLab.Geometry.brokenJacobiIndex

elab "#sg24_import_control" : command => do
  let env ← getEnv
  let expect : List (Name × Name) := [
    (``SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_of_jacobi,
      `SingularityLab.Geometry.C2ConjAlong),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_of_parallel,
      `SingularityLab.Geometry.C2ConjAlong),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_tangent_affine,
      `SingularityLab.Geometry.C2ConjAlong),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.conjugate_orthogonal,
      `SingularityLab.Geometry.C2ConjAlong),
    (``SingularityLab.Geometry.jacobiParallelC1, `SingularityLab.Geometry.C2ConjAlong),
    (``SingularityLab.Geometry.jacobiTangentAffine, `SingularityLab.Geometry.C2ConjAlong),
    (``SingularityLab.Geometry.conjugateOrthogonal, `SingularityLab.Geometry.C2ConjAlong),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_add_smul,
      `SingularityLab.Geometry.C2ConjIndex),
    (``SingularityLab.Geometry.brokenJacobiIndex, `SingularityLab.Geometry.C2ConjIndex),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeFreeProps,
      `SingularityLab.Geometry.C2ConjFree),
    (``SingularityLab.Geometry.timelikeFreeVariation, `SingularityLab.Geometry.C2ConjFree),
    (``SingularityLab.Geometry.timelikeSplice, `SingularityLab.Geometry.C2ConjFree),
    (``SingularityLab.Geometry.conjugateLonger, `SingularityLab.Geometry.C2ConjMain),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.IsConjugateAlong,
      `SingularityLab.Geometry.C2ConjDefs),
    (``SingularityLab.Geometry.SG24Spec.ConjugateLonger, `SingularityLab.Geometry.SG24Spec),
    (``SingularityLab.Geometry.SG24Spec.TimelikeSplice, `SingularityLab.Geometry.SG24Spec)]
  for (n, m) in expect do
    let some idx := env.getModuleIdxFor? n | throwError "SG-IMPORT FAIL: {n} not imported"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "SG-IMPORT FAIL: {n} is declared in {env.header.moduleNames[idx.toNat]!}, expected {m}"
  let projMods := env.header.moduleNames.filter fun m => (`SingularityLab).isPrefixOf m
  let forbidden : List Name := [`SingularityLab.Geometry.C2ConjCtlPW,
    `SingularityLab.Geometry.C2ConjCtlTwo, `SingularityLab.Geometry.C2ConjCtlHalf,
    `SingularityLab.Geometry.C2ConjBridge, `SingularityLab.Geometry.SG24CtlSpec,
    `SingularityLab.Geometry.C2RadialCtlHalf, `SingularityLab.Geometry.C2RadialCtlPW,
    `SingularityLab.Geometry.C2RadialCtlTwo, `SingularityLab.Geometry.SG23CtlSpec,
    `SingularityLab.Geometry.SecondVariation, `SingularityLab.Geometry.LengthVariation,
    `SingularityLab.Geometry.NonMaximal, `SingularityLab.Geometry.ConjugateNonMax,
    `SingularityLab.Geometry.NullNonMax, `SingularityLab.Geometry.Causal,
    `SingularityLab.Geometry.PlaneWaveMetric, `SingularityLab.Geometry.PlaneWaveCurvature,
    `SingularityLab.Geometry.PlaneWaveGeodesic, `SingularityLab.Geometry.PlaneWaveControls,
    `SingularityLab.Geometry.C2CompactCtl, `SingularityLab.Geometry.C2HalfNeg,
    `SingularityLab.Geometry.SG21Spec, `SingularityLab.Geometry.C2TwoChartFlowCtl,
    `SingularityLab.Geometry.C2TwoChartFlowPos, `SingularityLab.Geometry.C2TwoChartFlowVel,
    `SingularityLab.Geometry.C2TwoChartFlowNeg, `SingularityLab.Geometry.SG20Spec,
    `SingularityLab.Geometry.C2AlongBridge, `SingularityLab.Geometry.C2SpacetimeBridge,
    `SingularityLab.Geometry.C2Bridge, `SingularityLab.Geometry.C2ChartBridge,
    `SingularityLab.Geometry.C2TwoChartPhys, `SingularityLab.Geometry.C2TwoChartPara,
    `SingularityLab.Geometry.C2TwoChartCov, `SingularityLab.Geometry.C2TwoChartNull,
    `SingularityLab.Geometry.C2TwoChartPair, `SingularityLab.Geometry.C2TwoChartTFrame,
    `SingularityLab.Geometry.C2TwoChartNFrame, `SingularityLab.Geometry.C2TwoChartJField,
    `SingularityLab.Geometry.C2TwoChartJacobi, `SingularityLab.Geometry.C2TwoChartMatrix,
    `SingularityLab.Geometry.C2TwoChartControl, `SingularityLab.Geometry.C2TwoChart,
    `SingularityLab.Geometry.SG19Spec, `SingularityLab.Geometry.SG18ControlCompletion,
    `SingularityLab.Geometry.C2Example, `SingularityLab.Geometry.C3ShearDefs,
    `SingularityLab.Geometry.C3ShearFlat, `SingularityLab.Geometry.C3ShearStrict,
    `SingularityLab.Geometry.GeodesicFlow, `SingularityLab.Geometry.GeodesicFamily,
    `SingularityLab.Geometry.GeodesicFamilyP, `SingularityLab.Analysis.FlowSmooth,
    `SingularityLab.Analysis.Nemytskii, `SingularityLab.Geometry.ExpMap,
    `SingularityLab.Geometry.HawkingPenrose, `SingularityLab.Geometry.ClassicalHP]
  let bad := projMods.filter fun m => forbidden.contains m
  unless bad.isEmpty do throwError "SG-IMPORT FAIL: forbidden modules in the closure: {bad}"
  let disclosed : List Name := [`SingularityLab.Geometry.SG24Spec,
    `SingularityLab.Geometry.C2ConjDefs, `SingularityLab.Geometry.AlongFrame,
    `SingularityLab.Geometry.ConjugateNull, `SingularityLab.Geometry.Conjugate,
    `SingularityLab.Geometry.C2SpacetimeBridgeDefs, `SingularityLab.Geometry.SG23Spec,
    `SingularityLab.Geometry.C2RadialDefs, `SingularityLab.Geometry.SG22Spec,
    `SingularityLab.Geometry.C2TwoChartFlowDefs, `SingularityLab.Geometry.C2TwoChartFieldDefs,
    `SingularityLab.Geometry.C2TwoChartDefs, `SingularityLab.Geometry.C2ExampleDefs,
    `SingularityLab.Geometry.C2HalfDefs, `SingularityLab.Geometry.Minkowski,
    `SingularityLab.Analysis.ParamIntegral]
  let present := disclosed.filter fun m => projMods.contains m
  logInfo m!"SG-IMPORT PASS: importing only Geometry.C2ConjMain exposes the general SG-24 core ({expect.length} constants in their modules) and the closure ({projMods.size} project modules) contains none of the {forbidden.length} forbidden control-proof/bridge-proof/target/old-variation/non-maximality/plane-wave/model/flow/exp/HP modules; disclosed C1/input-definition/frozen modules present at module level: {present}"

#sg24_import_control
