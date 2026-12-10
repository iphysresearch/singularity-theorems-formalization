import SingularityLab.Geometry.SG28Root

/-!
# SG-28 import control (general core only)

Importing **only** `SingularityLab.Geometry.SG28Root` must expose the general SG-28 results
(`localCornerComparison`, `spliceProps`, `cornerStrictProps`, `cornerEqualityProps`,
`radialChainProps`, `shrinkProps`, the saturation/discriminant/parallel lemmas and the shift
lemmas) and must **not** bring into the closure the SG-28 control targets `SG28CtlSpec`, the SG-28
control proofs (`SG28CtlHalf`, `SG28CtlHalf2`, `SG28CtlHalf3`, `SG28CtlTwo`), the SG-27 control
proofs and control C1 file (`C2CausalCtlHalf`, `C2CausalCtlTwo`, `SG27CtlSpec`), the old smooth
causal-curve / local-causal / normal / exponential modules, the SG-26 … SG-19 control proofs and
control C1 files, the strict-model proofs, the smooth→`C²` bridge modules, the `C^∞` flow /
Nemytskii layers or any HP root.

Disclosed (module level): the core states its results through the C1 file `SG28Spec` and reuses the
frozen SG-27 core `C2CausalMain`, whose own module-level disclosures carry over (`SG27Spec`,
`C2CausalDefs`, `SG26Spec`, `C2ExpDefs`, `SG24Spec` → `AlongFrame` → `ConjugateNull`/`Conjugate`,
`C2SpacetimeBridgeDefs`, …).  No core constant reaches the smooth layers (constant level,
`#sg28_dep_check` in `audit/SG28Audit.lean`).

Run: `lake env lean -DautoImplicit=false audit/SG28ImportControl.lean`.
-/

open Lean Elab Command

#check @SingularityLab.Geometry.LorentzSpacetimeC2.localCornerComparison
#check @SingularityLab.Geometry.LorentzSpacetimeC2.cornerStrictProps

elab "#sg28_import_control" : command => do
  let env ← getEnv
  let expect : List (Name × Name) := [
    (``SingularityLab.Geometry.LorentzSpacetimeC2.localCornerComparison,
      `SingularityLab.Geometry.SG28Root),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.spliceProps,
      `SingularityLab.Geometry.SG28Splice),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.cornerStrictProps,
      `SingularityLab.Geometry.SG28Strict),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.cornerEqualityProps,
      `SingularityLab.Geometry.SG28Strict),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.radialChainProps,
      `SingularityLab.Geometry.SG28Radial),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.shrinkProps,
      `SingularityLab.Geometry.SG28Shrink),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.corner_saturation,
      `SingularityLab.Geometry.SG28Strict),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.eq_end_parallel,
      `SingularityLab.Geometry.SG28Corner),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.vel_shift,
      `SingularityLab.Geometry.SG28Radial),
    (``SingularityLab.Geometry.eq_smul_of_reverse_cs_eq,
      `SingularityLab.Geometry.SG28Sat),
    (``SingularityLab.Geometry.SG28Spec.SpliceProps,
      `SingularityLab.Geometry.SG28Spec),
    (``SingularityLab.Geometry.SG28Spec.LocalCornerComparison,
      `SingularityLab.Geometry.SG28Spec),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.localComparisonAt_exists,
      `SingularityLab.Geometry.C2CausalMain)]
  for (n, m) in expect do
    let some idx := env.getModuleIdxFor? n | throwError "SG-IMPORT FAIL: {n} not imported"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "SG-IMPORT FAIL: {n} is declared in {env.header.moduleNames[idx.toNat]!}, expected {m}"
  let projMods := env.header.moduleNames.filter fun m => (`SingularityLab).isPrefixOf m
  let forbidden : List Name := [`SingularityLab.Geometry.SG28CtlSpec,
    `SingularityLab.Geometry.SG28CtlHalf, `SingularityLab.Geometry.SG28CtlHalf2,
    `SingularityLab.Geometry.SG28CtlHalf3, `SingularityLab.Geometry.SG28CtlTwo,
    `SingularityLab.Geometry.C2CausalCtlHalf, `SingularityLab.Geometry.C2CausalCtlTwo,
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
  let disclosed : List Name := [`SingularityLab.Geometry.SG28Spec,
    `SingularityLab.Geometry.SG27Spec, `SingularityLab.Geometry.C2CausalDefs,
    `SingularityLab.Geometry.SG26Spec, `SingularityLab.Geometry.C2ExpDefs,
    `SingularityLab.Geometry.SG24Spec, `SingularityLab.Geometry.C2ConjDefs,
    `SingularityLab.Geometry.AlongFrame, `SingularityLab.Geometry.ConjugateNull,
    `SingularityLab.Geometry.Conjugate, `SingularityLab.Geometry.C2SpacetimeBridgeDefs,
    `SingularityLab.Geometry.SG23Spec, `SingularityLab.Geometry.C2RadialDefs,
    `SingularityLab.Geometry.SG22Spec, `SingularityLab.Geometry.C2TwoChartFlowDefs,
    `SingularityLab.Geometry.C2TwoChartFieldDefs, `SingularityLab.Geometry.C2TwoChartDefs,
    `SingularityLab.Geometry.C2ExampleDefs, `SingularityLab.Geometry.C2HalfDefs,
    `SingularityLab.Geometry.Minkowski, `SingularityLab.Analysis.ParamIntegral]
  let present := disclosed.filter fun m => projMods.contains m
  logInfo m!"SG-IMPORT PASS: importing only Geometry.SG28Root exposes the general SG-28 core ({expect.length} constants in their modules) and the closure ({projMods.size} project modules) contains none of the {forbidden.length} forbidden control-proof/target/old-causal/old-exp/normal/variation/non-maximality/plane-wave/model/flow/HP modules; disclosed C1/input-definition/frozen modules present at module level: {present}"

#sg28_import_control
