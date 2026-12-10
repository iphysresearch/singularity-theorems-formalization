import SingularityLab.Geometry.C2NullMain

/-!
# SG-25 import control (general core only)

Importing **only** `SingularityLab.Geometry.C2NullMain` must expose the general SG-25 results
(`nullConjugateConnection`, `nullCorrectionBridge`, `nullCorrectionExists`, `nullConjugateScreen`,
`nullBrokenIndex`, `corrCommonFamily`, `corrEnergyUniform`, the key core lemmas) and must **not**
bring into the closure the SG-25 control proofs (`C2NullCtlPW`, `C2NullCtlTwo`, `C2NullCtlHalf`),
the control C1 file `SG25CtlSpec`, the SG-24 and SG-23 control proofs and control C1 files, the
smooth↔`C²` conjugacy bridge proof `C2ConjBridge`, the old smooth second-variation /
length-variation / non-maximality / conjugate non-maximality / null non-maximality / causal modules,
the plane-wave modules, the SG-22 … SG-19 control proofs and C1 target files, the strict-model
proofs, the smooth→`C²` bridge proof modules `C2SpacetimeBridge`/`C2AlongBridge`/`C2Bridge`/
`C2ChartBridge`, the `C^∞` flow / Nemytskii / exponential-map layers, the old smooth geodesic
flow/family layers or any HP root.

Disclosed (module level): the core states its results through the C1 file `SG25Spec` and the C1
input definitions `C2NullDefs`, and reuses the general SG-24 `C²` core (`C2ConjAlong` …
`C2ConjMain`), whose C1 file `SG24Spec` imports `AlongFrame` (frozen smooth `ConjugateNull`/
`Conjugate` chain) and the one-way lowering definition `C2SpacetimeBridgeDefs`; these are present at
module level only.  No core constant reaches them (constant level, `#sg25_dep_check` in
`audit/SG25Audit.lean`: the core reaches neither `LorentzMetric` nor `LorentzSpacetime`, and in
particular never the old smooth `NullNonMax`).  The SG-24/SG-23 disclosures carry over.

Run: `lake env lean -DautoImplicit=false audit/SG25ImportControl.lean`.
-/

open Lean Elab Command

#check @SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateConnection
#check @SingularityLab.Geometry.nullBrokenIndex

elab "#sg25_import_control" : command => do
  let env ← getEnv
  let expect : List (Name × Name) := [
    (``SingularityLab.Geometry.LorentzSpacetimeC2.aux_uniform,
      `SingularityLab.Geometry.C2NullFamily),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.corrCommonFamily,
      `SingularityLab.Geometry.C2NullFamily),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.corrEnergyUniform,
      `SingularityLab.Geometry.C2NullPeano),
    (``SingularityLab.Geometry.taylor2_bound_uIcc,
      `SingularityLab.Geometry.C2NullPeano),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.piece_timelike,
      `SingularityLab.Geometry.C2NullCorr),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.nullCorrectionBridge,
      `SingularityLab.Geometry.C2NullCorr),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.nullCorrectionExists,
      `SingularityLab.Geometry.C2NullCorr),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.tangent_jacobi,
      `SingularityLab.Geometry.C2NullScreen),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateScreen,
      `SingularityLab.Geometry.C2NullScreen),
    (``SingularityLab.Geometry.nullBrokenIndex,
      `SingularityLab.Geometry.C2NullScreen),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateConnection,
      `SingularityLab.Geometry.C2NullMain),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.corrVar,
      `SingularityLab.Geometry.C2NullDefs),
    (``SingularityLab.Geometry.SG25Spec.NullConjugateConnection,
      `SingularityLab.Geometry.SG25Spec),
    (``SingularityLab.Geometry.SG25Spec.CorrEnergyUniform,
      `SingularityLab.Geometry.SG25Spec)]
  for (n, m) in expect do
    let some idx := env.getModuleIdxFor? n | throwError "SG-IMPORT FAIL: {n} not imported"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "SG-IMPORT FAIL: {n} is declared in {env.header.moduleNames[idx.toNat]!}, expected {m}"
  let projMods := env.header.moduleNames.filter fun m => (`SingularityLab).isPrefixOf m
  let forbidden : List Name := [`SingularityLab.Geometry.C2NullCtlPW,
    `SingularityLab.Geometry.C2NullCtlTwo, `SingularityLab.Geometry.C2NullCtlHalf,
    `SingularityLab.Geometry.SG25CtlSpec, `SingularityLab.Geometry.C2ConjCtlPW,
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
  let disclosed : List Name := [`SingularityLab.Geometry.SG25Spec,
    `SingularityLab.Geometry.C2NullDefs, `SingularityLab.Geometry.SG24Spec,
    `SingularityLab.Geometry.C2ConjDefs, `SingularityLab.Geometry.AlongFrame,
    `SingularityLab.Geometry.ConjugateNull, `SingularityLab.Geometry.Conjugate,
    `SingularityLab.Geometry.C2SpacetimeBridgeDefs, `SingularityLab.Geometry.SG23Spec,
    `SingularityLab.Geometry.C2RadialDefs, `SingularityLab.Geometry.SG22Spec,
    `SingularityLab.Geometry.C2TwoChartFlowDefs, `SingularityLab.Geometry.C2TwoChartFieldDefs,
    `SingularityLab.Geometry.C2TwoChartDefs, `SingularityLab.Geometry.C2ExampleDefs,
    `SingularityLab.Geometry.C2HalfDefs, `SingularityLab.Geometry.Minkowski,
    `SingularityLab.Analysis.ParamIntegral]
  let present := disclosed.filter fun m => projMods.contains m
  logInfo m!"SG-IMPORT PASS: importing only Geometry.C2NullMain exposes the general SG-25 core ({expect.length} constants in their modules) and the closure ({projMods.size} project modules) contains none of the {forbidden.length} forbidden control-proof/bridge-proof/target/old-variation/non-maximality/null-non-maximality/plane-wave/model/flow/exp/HP modules; disclosed C1/input-definition/frozen modules present at module level: {present}"

#sg25_import_control
