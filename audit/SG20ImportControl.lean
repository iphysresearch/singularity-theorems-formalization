import SingularityLab.Geometry.C2AlongMain

/-!
# SG-20 import control (general core only)

Importing **only** `SingularityLab.Geometry.C2AlongMain` must expose the general SG-20 results
(`parallel_transport`, `jacobi_ivp`, `timelike_frame`, `null_frame`, `tidal_timelike`,
`tidal_null`, `point_source`, `chart_dictionary`, `curvature_algebra`, `jacobi_system`) declared in
the six SG-20 core modules, and must **not** bring into the closure the SG-20 two-chart controls,
the SG-20 C1 target file, the SG-20 smooth bridge, the SG-19 two-chart object and bridge, the SG-17
strict model, the SG-17/SG-18 bridges, the SG-18 shear controls, the old smooth along-frame layer
(`AlongFrame`), the `C^∞` flow / Nemytskii / exponential-map layers or any HP root.

Disclosed: the import closure does contain the frozen smooth modules that host the reused
metric-independent tools (`Spacetime` for `transition`, `Along` for `rep`/`vel`/`trD`, `AlongODE`
for gluing and local linear uniqueness, `Frame` for the dual-frame trace, and their frozen imports,
e.g. `ChartChange`, `Jacobi`, `Analysis.Partial`); the constant-level separation (the core reaches
only the listed tools and never `LorentzMetric`/`LorentzSpacetime`) is checked by `#sg20_dep_check`
in `audit/SG20Audit.lean`.

Run: `lake env lean -DautoImplicit=false audit/SG20ImportControl.lean`.
-/

open Lean Elab Command

#check @SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_ivp
#check @SingularityLab.Geometry.LorentzSpacetimeC2.tidal_null

elab "#sg20_import_control" : command => do
  let env ← getEnv
  let expect : List (Name × Name) := [
    (``SingularityLab.Geometry.LorentzSpacetimeC2.covDA, `SingularityLab.Geometry.C2AlongDefs),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong,
      `SingularityLab.Geometry.C2AlongDefs),
    (``SingularityLab.Geometry.LorentzMetricC2.exists_jacobi, `SingularityLab.Geometry.C2AlongLocal),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.exists_jacobiAlong,
      `SingularityLab.Geometry.C2Along),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.transport_nullFrame,
      `SingularityLab.Geometry.C2AlongFrame),
    (``SingularityLab.Geometry.LorentzMetricC2.ricci_null, `SingularityLab.Geometry.LorentzFrameAlg),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.tidal_timelike,
      `SingularityLab.Geometry.C2AlongMain),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.point_source,
      `SingularityLab.Geometry.C2AlongMain)]
  for (n, m) in expect do
    let some idx := env.getModuleIdxFor? n | throwError "SG-IMPORT FAIL: {n} not imported"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "SG-IMPORT FAIL: {n} is declared in {env.header.moduleNames[idx.toNat]!}, expected {m}"
  let projMods := env.header.moduleNames.filter fun m => (`SingularityLab).isPrefixOf m
  let forbidden : List Name := [`SingularityLab.Geometry.SG20Spec,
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
    `SingularityLab.Analysis.FlowSmooth, `SingularityLab.Analysis.Nemytskii,
    `SingularityLab.Geometry.ExpMap, `SingularityLab.Geometry.HawkingPenrose,
    `SingularityLab.Geometry.ClassicalHP]
  let bad := projMods.filter fun m => forbidden.contains m
  unless bad.isEmpty do throwError "SG-IMPORT FAIL: forbidden modules in the closure: {bad}"
  logInfo m!"SG-IMPORT PASS: importing only Geometry.C2AlongMain exposes the general SG-20 core ({expect.length} constants in their modules) and the closure ({projMods.size} project modules) contains none of the {forbidden.length} forbidden control/target/bridge/model/old-frame/flow/HP modules"

#sg20_import_control
