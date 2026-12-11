import SingularityLab.Geometry.C2RadialTime

/-!
# SG-23 import control (general core only)

Importing **only** `SingularityLab.Geometry.C2RadialTime` must expose the general SG-23 results
(`radialSecondVariation`, `timelikeSecondVariation`, `radial_uniform`, `radialFamilyProps`,
`radialJacobiProps`, `energyProps`, `properTimeProps`, the chart dictionary
`isFutureVecC2_iff_chart`, the new `s`-only integral tool) and must **not** bring into the closure
the SG-23 control proofs (`C2RadialCtlHalf`, `C2RadialCtlPW`, `C2RadialCtlTwo`) or control C1 file
(`SG23CtlSpec`), the old smooth second-variation / length-variation / non-maximality / conjugate /
causal modules, the plane-wave modules, the SG-22 control proofs, the SG-21 … SG-19 control proofs
and C1 target files, the strict-model proofs, any bridge, the old smooth along-frame layer, the
`C^∞` flow / Nemytskii / exponential-map layers, the old smooth geodesic flow/family layers or any
HP root.

Disclosed (module level): the core states its results through the C1 file `SG23Spec` and the C1
input definitions `C2RadialDefs`; it builds on the SG-22 core, whose closure contains the SG-22 C1
file `SG22Spec` and its input-definition modules (`C2TwoChartFlowDefs`, `C2TwoChartFieldDefs`,
`C2TwoChartDefs`, `C2ExampleDefs`, `C2HalfDefs`, the frozen pointwise `Minkowski` form); the frozen
metric-independent `Analysis.ParamIntegral` (Mathlib only) hosts the reused strict second-derivative
test `lt_of_deriv2_pos`.  The frozen smooth `Frame` chain (reuse host since SG-17) brings the old
smooth modules `Focal`/`Conjugate`/`IndexForm` into the closure at module level only (already so for
the SG-22 core); they are not forbidden here, and no core constant may reach them (constant level,
`#sg23_dep_check`).  The constant-level separation is checked by `#sg23_dep_check` in
`audit/SG23Audit.lean`.

Run: `lake env lean -DautoImplicit=false audit/SG23ImportControl.lean`.
-/

open Lean Elab Command

#check @SingularityLab.Geometry.radialSecondVariation
#check @SingularityLab.Geometry.timelikeSecondVariation

elab "#sg23_import_control" : command => do
  let env ← getEnv
  let expect : List (Name × Name) := [
    (``SingularityLab.Geometry.LorentzSpacetimeC2.radial_uniform,
      `SingularityLab.Geometry.C2RadialBase),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.radialFamilyProps,
      `SingularityLab.Geometry.C2RadialFamily),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.radial_variation_at,
      `SingularityLab.Geometry.C2RadialFamily),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.radialJacobiProps,
      `SingularityLab.Geometry.C2RadialJacobi),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.energyProps,
      `SingularityLab.Geometry.C2RadialEnergy),
    (``SingularityLab.Geometry.radialSecondVariation, `SingularityLab.Geometry.C2RadialEnergy),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.isFutureVecC2_iff_chart,
      `SingularityLab.Geometry.C2RadialTime),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.properTimeProps,
      `SingularityLab.Geometry.C2RadialTime),
    (``SingularityLab.Geometry.timelikeSecondVariation, `SingularityLab.Geometry.C2RadialTime),
    (``SingularityLab.Analysis.hasDerivAt_integral_of_sDeriv,
      `SingularityLab.Analysis.ParamIntegralS),
    (``SingularityLab.Geometry.SG23Spec.RadialSecondVariation, `SingularityLab.Geometry.SG23Spec),
    (``SingularityLab.Geometry.SG23Spec.TimelikeSecondVariation, `SingularityLab.Geometry.SG23Spec)]
  for (n, m) in expect do
    let some idx := env.getModuleIdxFor? n | throwError "SG-IMPORT FAIL: {n} not imported"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "SG-IMPORT FAIL: {n} is declared in {env.header.moduleNames[idx.toNat]!}, expected {m}"
  let projMods := env.header.moduleNames.filter fun m => (`SingularityLab).isPrefixOf m
  let forbidden : List Name := [`SingularityLab.Geometry.C2RadialCtlHalf,
    `SingularityLab.Geometry.C2RadialCtlPW, `SingularityLab.Geometry.C2RadialCtlTwo,
    `SingularityLab.Geometry.SG23CtlSpec, `SingularityLab.Geometry.SecondVariation,
    `SingularityLab.Geometry.LengthVariation, `SingularityLab.Geometry.NonMaximal,
    `SingularityLab.Geometry.ConjugateNonMax,
    `SingularityLab.Geometry.ConjugateNull, `SingularityLab.Geometry.NullNonMax,
    `SingularityLab.Geometry.Causal, `SingularityLab.Geometry.PlaneWaveMetric,
    `SingularityLab.Geometry.PlaneWaveCurvature, `SingularityLab.Geometry.PlaneWaveGeodesic,
    `SingularityLab.Geometry.PlaneWaveControls, `SingularityLab.Geometry.C2CompactCtl,
    `SingularityLab.Geometry.C2HalfNeg, `SingularityLab.Geometry.SG21Spec,
    `SingularityLab.Geometry.C2TwoChartFlowCtl,
    `SingularityLab.Geometry.C2TwoChartFlowPos, `SingularityLab.Geometry.C2TwoChartFlowVel,
    `SingularityLab.Geometry.C2TwoChartFlowNeg, `SingularityLab.Geometry.SG20Spec,
    `SingularityLab.Geometry.C2AlongBridge,
    `SingularityLab.Geometry.C2TwoChartPhys, `SingularityLab.Geometry.C2TwoChartPara,
    `SingularityLab.Geometry.C2TwoChartCov, `SingularityLab.Geometry.C2TwoChartNull,
    `SingularityLab.Geometry.C2TwoChartPair, `SingularityLab.Geometry.C2TwoChartTFrame,
    `SingularityLab.Geometry.C2TwoChartNFrame, `SingularityLab.Geometry.C2TwoChartJField,
    `SingularityLab.Geometry.C2TwoChartJacobi, `SingularityLab.Geometry.C2TwoChartMatrix,
    `SingularityLab.Geometry.C2TwoChartControl,
    `SingularityLab.Geometry.C2TwoChart, `SingularityLab.Geometry.SG19Spec,
    `SingularityLab.Geometry.C2SpacetimeBridgeDefs, `SingularityLab.Geometry.C2SpacetimeBridge,
    `SingularityLab.Geometry.SG18ControlCompletion,
    `SingularityLab.Geometry.C2Example, `SingularityLab.Geometry.C2Bridge,
    `SingularityLab.Geometry.C2ChartBridge, `SingularityLab.Geometry.C3ShearDefs,
    `SingularityLab.Geometry.C3ShearFlat, `SingularityLab.Geometry.C3ShearStrict,
    `SingularityLab.Geometry.AlongFrame, `SingularityLab.Geometry.GeodesicFlow,
    `SingularityLab.Geometry.GeodesicFamily, `SingularityLab.Geometry.GeodesicFamilyP,
    `SingularityLab.Analysis.FlowSmooth, `SingularityLab.Analysis.Nemytskii,
    `SingularityLab.Geometry.ExpMap, `SingularityLab.Geometry.HawkingPenrose,
    `SingularityLab.Geometry.ClassicalHP]
  let bad := projMods.filter fun m => forbidden.contains m
  unless bad.isEmpty do throwError "SG-IMPORT FAIL: forbidden modules in the closure: {bad}"
  let disclosed : List Name := [`SingularityLab.Geometry.SG23Spec,
    `SingularityLab.Geometry.C2RadialDefs, `SingularityLab.Geometry.SG22Spec,
    `SingularityLab.Geometry.C2TwoChartFlowDefs, `SingularityLab.Geometry.C2TwoChartFieldDefs,
    `SingularityLab.Geometry.C2TwoChartDefs, `SingularityLab.Geometry.C2ExampleDefs,
    `SingularityLab.Geometry.C2HalfDefs, `SingularityLab.Geometry.Minkowski,
    `SingularityLab.Analysis.ParamIntegral, `SingularityLab.Geometry.Conjugate]
  let present := disclosed.filter fun m => projMods.contains m
  logInfo m!"SG-IMPORT PASS: importing only Geometry.C2RadialTime exposes the general SG-23 core ({expect.length} constants in their modules) and the closure ({projMods.size} project modules) contains none of the {forbidden.length} forbidden control-proof/target/old-variation/plane-wave/bridge/model/old-frame/flow/exp/HP modules; disclosed C1/input-definition/frozen-tool modules present at module level: {present}"

#sg23_import_control
