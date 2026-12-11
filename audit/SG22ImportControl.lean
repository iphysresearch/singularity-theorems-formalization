import SingularityLab.Geometry.C2CompactJacobi

/-!
# SG-22 import control (general core only)

Importing **only** `SingularityLab.Geometry.C2CompactJacobi` must expose the general SG-22 results
(`compact_segment`, `exists_compact`, `locRep_along`, `LocRep.outFlow`, `LocRep.variation`, the
property-block theorems) declared in the SG-22 core modules, and must **not** bring into the closure
the SG-22 control proofs (`C2CompactCtl`, `C2HalfNeg`), the SG-21 / SG-20 / SG-19 control proofs
and C1 target files, the strict-model proofs, any bridge, the old smooth along-frame layer, the
`C^∞` flow / Nemytskii / exponential-map layers, the old smooth geodesic flow/family layers or any
HP root.

Disclosed (module level): the core states its results through the C1 property blocks of
`SG22Spec`, so the closure contains the C1 file `SG22Spec` and the input-definition modules it
imports (`C2TwoChartFlowDefs`, `C2TwoChartFieldDefs`, `C2TwoChartDefs`, `C2ExampleDefs`,
`C2HalfDefs`, the frozen pointwise `Minkowski` form and their frozen imports), as well as the frozen
smooth modules hosting the reused metric-independent tools.  The constant-level separation (the
core never reaches `TwoChart`, `StrictC2`, `HalfSpace`, `Minkowski`, `LorentzMetric`,
`LorentzSpacetime`, the smooth flow or the old `C³` Jacobi variation) is checked by
`#sg22_dep_check` in `audit/SG22Audit.lean`.

Run: `lake env lean -DautoImplicit=false audit/SG22ImportControl.lean`.
-/

open Lean Elab Command

#check @SingularityLab.Geometry.LorentzSpacetimeC2.compact_segment
#check @SingularityLab.Geometry.LorentzSpacetimeC2.exists_compact

elab "#sg22_import_control" : command => do
  let env ← getEnv
  let expect : List (Name × Name) := [
    (``SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo_ext, `SingularityLab.Geometry.C2CompactBase),
    (``SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.shift,
      `SingularityLab.Geometry.C2CompactBase),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.locRep_along,
      `SingularityLab.Geometry.C2CompactProp),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.extend,
      `SingularityLab.Geometry.C2CompactProp),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.outFlow,
      `SingularityLab.Geometry.C2CompactFamily),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.exists_compact,
      `SingularityLab.Geometry.C2CompactFamily),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.variation,
      `SingularityLab.Geometry.C2CompactJacobi),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.compact_segment,
      `SingularityLab.Geometry.C2CompactJacobi),
    (``SingularityLab.Geometry.SG22Spec.CompactSegment, `SingularityLab.Geometry.SG22Spec)]
  for (n, m) in expect do
    let some idx := env.getModuleIdxFor? n | throwError "SG-IMPORT FAIL: {n} not imported"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "SG-IMPORT FAIL: {n} is declared in {env.header.moduleNames[idx.toNat]!}, expected {m}"
  let projMods := env.header.moduleNames.filter fun m => (`SingularityLab).isPrefixOf m
  let forbidden : List Name := [`SingularityLab.Geometry.C2CompactCtl,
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
  let disclosed : List Name := [`SingularityLab.Geometry.SG22Spec,
    `SingularityLab.Geometry.C2TwoChartFlowDefs, `SingularityLab.Geometry.C2TwoChartFieldDefs,
    `SingularityLab.Geometry.C2TwoChartDefs, `SingularityLab.Geometry.C2ExampleDefs,
    `SingularityLab.Geometry.C2HalfDefs, `SingularityLab.Geometry.Minkowski]
  let present := disclosed.filter fun m => projMods.contains m
  logInfo m!"SG-IMPORT PASS: importing only Geometry.C2CompactJacobi exposes the general SG-22 core ({expect.length} constants in their modules) and the closure ({projMods.size} project modules) contains none of the {forbidden.length} forbidden control-proof/target/bridge/model/old-frame/flow/exp/HP modules; disclosed C1/input-definition modules present at module level: {present}"

#sg22_import_control
