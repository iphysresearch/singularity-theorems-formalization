import SingularityLab.Geometry.C2CausalMain

/-!
# SG-27 import control (general core only)

Importing **only** `SingularityLab.Geometry.C2CausalMain` must expose the general SG-27 results
(`localCausalComparison`, `localComparisonAt_exists`, the single-piece, perturbation, finite
piecewise and radial lemmas, the cone algebra) and must **not** bring into the closure the SG-27
control proofs (`C2CausalCtlHalf`, `C2CausalCtlTwo`), the control C1 file `SG27CtlSpec`, the SG-26
control proofs and control C1 file, the old smooth causal-curve / local-causal / normal /
exponential modules (`Causal`, `CausalCurve`, `ChartCausal`, `LocalCausal`, `LocalCausalChart`,
`LocalNormal`, `ExpMap`), the SG-25 core and control proofs and control C1 file, the SG-24 and SG-23
control proofs and control C1 files, the smooth↔`C²` conjugacy bridge proof `C2ConjBridge`, the old
smooth second-variation / length-variation / non-maximality / conjugate / null non-maximality
modules, the plane-wave modules, the SG-22 … SG-19 control proofs and C1 target files, the
strict-model proofs, the smooth→`C²` bridge proof modules, the `C^∞` flow / Nemytskii layers, the
old smooth geodesic flow/family layers or any HP root.

Disclosed (module level): the core states its results through the C1 file `SG27Spec` and the C1
input definitions `C2CausalDefs`, and reuses the SG-26 core (`C2ExpRadial`, whose own module-level
disclosures carry over: `SG26Spec`, `C2ExpDefs`, `SG24Spec` → `AlongFrame` → `ConjugateNull`/
`Conjugate`, `C2SpacetimeBridgeDefs`, …).  No core constant reaches the smooth layers (constant
level, `#sg27_dep_check` in `audit/SG27Audit.lean`).

Run: `lake env lean -DautoImplicit=false audit/SG27ImportControl.lean`.
-/

open Lean Elab Command

#check @SingularityLab.Geometry.LorentzSpacetimeC2.localCausalComparison
#check @SingularityLab.Geometry.LorentzSpacetimeC2.piece_causal

elab "#sg27_import_control" : command => do
  let env ← getEnv
  let expect : List (Name × Name) := [
    (``SingularityLab.Geometry.LorentzSpacetimeC2.localCausalComparison,
      `SingularityLab.Geometry.C2CausalMain),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists,
      `SingularityLab.Geometry.C2CausalMain),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.exists_inner,
      `SingularityLab.Geometry.C2CausalMain),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.pw_compare,
      `SingularityLab.Geometry.C2CausalPW),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.pwProperTimeProps,
      `SingularityLab.Geometry.C2CausalPW),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.piece_causal,
      `SingularityLab.Geometry.C2CausalPiece),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.timelike_perturbation,
      `SingularityLab.Geometry.C2CausalPiece),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.radialVelocityProps,
      `SingularityLab.Geometry.C2CausalRadial),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_logQ,
      `SingularityLab.Geometry.C2CausalRadial),
    (``SingularityLab.Geometry.SG27Cone.reverse_cs,
      `SingularityLab.Geometry.C2CausalCone),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.coneT,
      `SingularityLab.Geometry.C2CausalDefs),
    (``SingularityLab.Geometry.PWC2,
      `SingularityLab.Geometry.C2CausalDefs),
    (``SingularityLab.Geometry.SG27Spec.LocalCausalComparison,
      `SingularityLab.Geometry.SG27Spec),
    (``SingularityLab.Geometry.SG27Spec.LocalComparisonAt,
      `SingularityLab.Geometry.SG27Spec),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.uniformLocalExp,
      `SingularityLab.Geometry.C2ExpRadial)]
  for (n, m) in expect do
    let some idx := env.getModuleIdxFor? n | throwError "SG-IMPORT FAIL: {n} not imported"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "SG-IMPORT FAIL: {n} is declared in {env.header.moduleNames[idx.toNat]!}, expected {m}"
  let projMods := env.header.moduleNames.filter fun m => (`SingularityLab).isPrefixOf m
  let forbidden : List Name := [`SingularityLab.Geometry.C2CausalCtlHalf, `SingularityLab.Geometry.C2CausalCtlTwo,
    `SingularityLab.Geometry.SG27CtlSpec, `SingularityLab.Geometry.CausalCurve,
    `SingularityLab.Geometry.ChartCausal, `SingularityLab.Geometry.LocalCausal,
    `SingularityLab.Geometry.LocalCausalChart, `SingularityLab.Geometry.C2ExpCtlHalf,
    `SingularityLab.Geometry.C2ExpCtlTwo, `SingularityLab.Geometry.C2ExpCtlPW,
    `SingularityLab.Geometry.SG26CtlSpec, `SingularityLab.Geometry.C2NullDefs,
    `SingularityLab.Geometry.SG25Spec, `SingularityLab.Geometry.C2NullFamily,
    `SingularityLab.Geometry.C2NullPeano, `SingularityLab.Geometry.C2NullCorr,
    `SingularityLab.Geometry.C2NullScreen, `SingularityLab.Geometry.C2NullMain,
    `SingularityLab.Geometry.LocalNormal, `SingularityLab.Geometry.C2NullCtlPW,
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
  let disclosed : List Name := [`SingularityLab.Geometry.SG27Spec,
    `SingularityLab.Geometry.C2CausalDefs, `SingularityLab.Geometry.SG26Spec,
    `SingularityLab.Geometry.C2ExpDefs, `SingularityLab.Geometry.SG24Spec,
    `SingularityLab.Geometry.C2ConjDefs, `SingularityLab.Geometry.AlongFrame,
    `SingularityLab.Geometry.ConjugateNull, `SingularityLab.Geometry.Conjugate,
    `SingularityLab.Geometry.C2SpacetimeBridgeDefs, `SingularityLab.Geometry.SG23Spec,
    `SingularityLab.Geometry.C2RadialDefs, `SingularityLab.Geometry.SG22Spec,
    `SingularityLab.Geometry.C2TwoChartFlowDefs, `SingularityLab.Geometry.C2TwoChartFieldDefs,
    `SingularityLab.Geometry.C2TwoChartDefs, `SingularityLab.Geometry.C2ExampleDefs,
    `SingularityLab.Geometry.C2HalfDefs, `SingularityLab.Geometry.Minkowski,
    `SingularityLab.Analysis.ParamIntegral]
  let present := disclosed.filter fun m => projMods.contains m
  logInfo m!"SG-IMPORT PASS: importing only Geometry.C2CausalMain exposes the general SG-27 core ({expect.length} constants in their modules) and the closure ({projMods.size} project modules) contains none of the {forbidden.length} forbidden control-proof/bridge-proof/target/SG-25 core/old-causal/old-exp/normal/variation/non-maximality/plane-wave/model/flow/HP modules; disclosed C1/input-definition/frozen modules present at module level: {present}"

#sg27_import_control
