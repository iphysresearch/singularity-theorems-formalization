import SingularityLab.Geometry.C2PhaseMain

/-!
# SG-21 import control (general core only)

Importing **only** `SingularityLab.Geometry.C2PhaseMain` must expose the general SG-21 results
(`local_phase_flow`, `chart_variation`, `phase_chart`, `variation_jacobi`, `jacobi_realization`,
`spray_derivative`) declared in the SG-21 core modules and the analysis layer, and must **not** bring
into the closure the SG-21 two-chart controls, the SG-21 C1 target file, the SG-20 two-chart
controls / C1 file / smooth bridge, the SG-19 two-chart object and bridge, the SG-17 strict model,
the SG-17/SG-18 bridges, the SG-18 shear controls, the old smooth along-frame layer
(`AlongFrame`), the `C^∞` flow / Nemytskii / exponential-map layers, the old smooth geodesic
flow/family layers or any HP root.

Disclosed: the import closure does contain the frozen smooth modules that host the reused
metric-independent tools (`Spacetime`, `Along`, `AlongODE`, `Frame` and their frozen imports, e.g.
`ChartChange`, `Jacobi`, `Analysis.Partial`); the constant-level separation (the core reaches only
the listed tools and never `LorentzMetric`/`LorentzSpacetime`, the smooth flow or the old `C³`
Jacobi variation) is checked by `#sg21_dep_check` in `audit/SG21Audit.lean`.

Run: `lake env lean -DautoImplicit=false audit/SG21ImportControl.lean`.
-/

open Lean Elab Command

#check @SingularityLab.Geometry.jacobi_realization
#check @SingularityLab.Geometry.local_phase_flow

elab "#sg21_import_control" : command => do
  let env ← getEnv
  let expect : List (Name × Name) := [
    (``SingularityLab.Analysis.exists_c1_flow, `SingularityLab.Analysis.C1Flow),
    (``SingularityLab.Analysis.LocalFlowData.deriv_estimate, `SingularityLab.Analysis.C1FlowVar),
    (``SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow, `SingularityLab.Geometry.C2FlowDefs),
    (``SingularityLab.Geometry.LorentzMetricC2.exists_localPhaseFlow,
      `SingularityLab.Geometry.C2PhaseFlow),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_contDiffAt,
      `SingularityLab.Geometry.C2PhaseSpacetime),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.variationJacobi_of_flow,
      `SingularityLab.Geometry.C2PhaseVariation),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.jacobiRealization,
      `SingularityLab.Geometry.C2JacobiRealize),
    (``SingularityLab.Geometry.jacobi_realization, `SingularityLab.Geometry.C2PhaseMain)]
  for (n, m) in expect do
    let some idx := env.getModuleIdxFor? n | throwError "SG-IMPORT FAIL: {n} not imported"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "SG-IMPORT FAIL: {n} is declared in {env.header.moduleNames[idx.toNat]!}, expected {m}"
  let projMods := env.header.moduleNames.filter fun m => (`SingularityLab).isPrefixOf m
  let forbidden : List Name := [`SingularityLab.Geometry.SG21Spec,
    `SingularityLab.Geometry.C2TwoChartFlowDefs, `SingularityLab.Geometry.C2TwoChartFlowCtl,
    `SingularityLab.Geometry.C2TwoChartFlowPos, `SingularityLab.Geometry.C2TwoChartFlowVel,
    `SingularityLab.Geometry.C2TwoChartFlowNeg, `SingularityLab.Geometry.SG20Spec,
    `SingularityLab.Geometry.C2AlongBridge, `SingularityLab.Geometry.C2TwoChartFieldDefs,
    `SingularityLab.Geometry.C2TwoChartPhys, `SingularityLab.Geometry.C2TwoChartPara,
    `SingularityLab.Geometry.C2TwoChartCov, `SingularityLab.Geometry.C2TwoChartNull,
    `SingularityLab.Geometry.C2TwoChartPair, `SingularityLab.Geometry.C2TwoChartTFrame,
    `SingularityLab.Geometry.C2TwoChartNFrame, `SingularityLab.Geometry.C2TwoChartJField,
    `SingularityLab.Geometry.C2TwoChartJacobi, `SingularityLab.Geometry.C2TwoChartMatrix,
    `SingularityLab.Geometry.C2TwoChartControl, `SingularityLab.Geometry.C2TwoChartDefs,
    `SingularityLab.Geometry.C2TwoChart, `SingularityLab.Geometry.SG19Spec,
    `SingularityLab.Geometry.C2SpacetimeBridgeDefs, `SingularityLab.Geometry.C2SpacetimeBridge,
    `SingularityLab.Geometry.SG18ControlCompletion, `SingularityLab.Geometry.C2ExampleDefs,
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
  logInfo m!"SG-IMPORT PASS: importing only Geometry.C2PhaseMain exposes the general SG-21 core ({expect.length} constants in their modules) and the closure ({projMods.size} project modules) contains none of the {forbidden.length} forbidden control/target/bridge/model/old-frame/flow/exp/HP modules"

#sg21_import_control
