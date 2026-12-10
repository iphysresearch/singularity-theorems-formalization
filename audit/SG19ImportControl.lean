import SingularityLab.Geometry.C2Spacetime

/-!
# SG-19 import control (general core only)

Importing **only** `SingularityLab.Geometry.C2Spacetime` must expose the general SG-19 results
(`exists_spacetimeGeodesic`, `IsSpacetimeGeodesic.eqOn`, `exists_maximal_spacetimeGeodesic`,
`IsSpacetimeGeodesic.chart`, `gA_vel_chart`, `IsSpacetimeGeodesic.gA_vel_const`, the four overlap
laws) declared in `C2SpacetimeDefs`/`C2Spacetime`, and must **not** bring into the closure the
SG-19 two-chart control, the C1 target file, the SG-19 smooth bridge, the SG-17 strict model
(`C2ExampleDefs`/`C2Example`), the SG-17/SG-18 bridges, the SG-18 shear controls, the
`C^∞` flow / exponential-map layers (`GeodesicFlow`, `FlowSmooth`, `ExpMap`) or any HP root.

Disclosed: the import closure does contain the frozen smooth modules that host the reused
metric-independent chart tools (`Spacetime` for `transition`, `Along` for `vel`/`trD`, `AlongODE`
for the open–closed lemma, and their frozen imports, e.g. `ChartChange`, `Jacobi`,
`Analysis.LinearODE`, `Analysis.Partial`); the constant-level separation
(the core reaches only the listed tools and never `LorentzMetric`/`LorentzSpacetime`) is checked by
`#sg19_dep_check` in `audit/SG19Audit.lean`.

Run: `lake env lean -DautoImplicit=false audit/SG19ImportControl.lean`.
-/

open Lean Elab Command

#check @SingularityLab.Geometry.LorentzSpacetimeC2.exists_maximal_spacetimeGeodesic
#check @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.eqOn

elab "#sg19_import_control" : command => do
  let env ← getEnv
  let expect : List (Name × Name) := [
    (``SingularityLab.Geometry.LorentzSpacetimeC2, `SingularityLab.Geometry.C2SpacetimeDefs),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic,
      `SingularityLab.Geometry.C2SpacetimeDefs),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.exists_spacetimeGeodesic,
      `SingularityLab.Geometry.C2Spacetime),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.eqOn,
      `SingularityLab.Geometry.C2Spacetime),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.exists_maximal_spacetimeGeodesic,
      `SingularityLab.Geometry.C2Spacetime),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.gA_vel_const,
      `SingularityLab.Geometry.C2Spacetime),
    (``SingularityLab.Geometry.LorentzSpacetimeC2.Γ_transition,
      `SingularityLab.Geometry.C2Spacetime)]
  for (n, m) in expect do
    let some idx := env.getModuleIdxFor? n | throwError "SG-IMPORT FAIL: {n} not imported"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "SG-IMPORT FAIL: {n} is declared in {env.header.moduleNames[idx.toNat]!}, expected {m}"
  let projMods := env.header.moduleNames.filter fun m => (`SingularityLab).isPrefixOf m
  let forbidden : List Name := [`SingularityLab.Geometry.C2TwoChartDefs,
    `SingularityLab.Geometry.C2TwoChart, `SingularityLab.Geometry.SG19Spec,
    `SingularityLab.Geometry.C2SpacetimeBridgeDefs, `SingularityLab.Geometry.C2SpacetimeBridge,
    `SingularityLab.Geometry.SG18ControlCompletion, `SingularityLab.Geometry.C2ExampleDefs,
    `SingularityLab.Geometry.C2Example, `SingularityLab.Geometry.C2Bridge,
    `SingularityLab.Geometry.C2ChartBridge, `SingularityLab.Geometry.C3ShearDefs,
    `SingularityLab.Geometry.C3ShearFlat, `SingularityLab.Geometry.C3ShearStrict,
    `SingularityLab.Geometry.GeodesicFlow, `SingularityLab.Geometry.FlowSmooth,
    `SingularityLab.Geometry.ExpMap, `SingularityLab.Geometry.HawkingPenrose,
    `SingularityLab.Geometry.ClassicalHP]
  let bad := projMods.filter fun m => forbidden.contains m
  unless bad.isEmpty do
    throwError "SG-IMPORT FAIL: forbidden project modules in the closure: {bad}"
  if (env.find? `SingularityLab.Geometry.TwoChart.S).isSome then
    throwError "SG-IMPORT FAIL: the two-chart control is visible"
  if (env.find? `SingularityLab.Geometry.LorentzSpacetime.toC2).isSome then
    throwError "SG-IMPORT FAIL: the SG-19 smooth bridge is visible"
  if (env.find? `SingularityLab.Geometry.StrictC2.metric).isSome then
    throwError "SG-IMPORT FAIL: the strict C² model is visible"
  logInfo m!"SG-IMPORT PASS: the general SG-19 results are declared in C2SpacetimeDefs/C2Spacetime; {projMods.size} project modules in the closure ({projMods.toList}); no two-chart control, C1 target, SG-19/SG-18/SG-17 bridge, strict model, shear control, C^∞ flow/exp or HP module imported"

#sg19_import_control
