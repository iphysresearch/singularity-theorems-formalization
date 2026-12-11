import SingularityLab.Geometry.C2Curvature
import SingularityLab.Geometry.C2Geodesic

/-!
# SG-17 import control (core `C²` layer only)

Importing **only** `SingularityLab.Geometry.C2Curvature` and `SingularityLab.Geometry.C2Geodesic`
must expose the general `C²` results (`contDiffOn_Γ`, `continuousOn_ricci`, `exists_geodesic`,
`IsGeodesic.eqOn`, `IsGeodesic.g_velocity_const`), but must **not** bring into the closure the
frozen smooth curvature/curve/flow modules (`Geometry.Curvature`, `Geometry.Curve`,
`Geometry.GeodesicFlow`, `Analysis.FlowSmooth`, `Analysis.Nemytskii`), any space-time module
(`Geometry.Spacetime`), Minkowski, the bridge `C2Bridge` or the strict control `C2Example(Defs)`.
The only frozen modules allowed are `Geometry.Lorentz` and `Geometry.LeviCivita` (for the generic
Koszul helper; the smooth `LorentzMetric` structure is declared there but is reached by no core
constant -- see `#sg17_dep_check`).

Run: `lake env lean -DautoImplicit=false audit/SG17ImportControl.lean`.
-/

open Lean Elab Command

#check @SingularityLab.Geometry.LorentzMetricC2.exists_geodesic
#check @SingularityLab.Geometry.LorentzMetricC2.continuousOn_ricci

elab "#sg17_import_control" : command => do
  let env ← getEnv
  let expect : List (Name × Name) := [
    (``SingularityLab.Geometry.LorentzMetricC2.contDiffOn_Γ, `SingularityLab.Geometry.C2Metric),
    (``SingularityLab.Geometry.LorentzMetricC2.continuousOn_riem, `SingularityLab.Geometry.C2Curvature),
    (``SingularityLab.Geometry.LorentzMetricC2.continuousOn_ricci, `SingularityLab.Geometry.C2Curvature),
    (``SingularityLab.Geometry.LorentzMetricC2.exists_geodesic, `SingularityLab.Geometry.C2Geodesic),
    (``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.eqOn, `SingularityLab.Geometry.C2Geodesic),
    (``SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.g_velocity_const,
      `SingularityLab.Geometry.C2Geodesic),
    (``SingularityLab.Geometry.LorentzMetricC2, `SingularityLab.Geometry.C2Defs)]
  for (n, m) in expect do
    let some idx := env.getModuleIdxFor? n | throwError "SG-IMPORT FAIL: {n} not imported"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "SG-IMPORT FAIL: {n} is declared in {env.header.moduleNames[idx.toNat]!}, expected {m}"
  let projMods := env.header.moduleNames.filter fun m => (`SingularityLab).isPrefixOf m
  let allowed : List Name := [`SingularityLab.Geometry.Lorentz, `SingularityLab.Geometry.LeviCivita,
    `SingularityLab.Geometry.C2Defs, `SingularityLab.Geometry.C2Metric,
    `SingularityLab.Geometry.C2Curvature, `SingularityLab.Geometry.C2Geodesic]
  let extra := projMods.filter fun m => !allowed.contains m
  unless extra.isEmpty do
    throwError "SG-IMPORT FAIL: unexpected project modules in the closure: {extra}"
  if (env.find? `SingularityLab.Geometry.LorentzMetric.toC2_Γ).isSome then
    throwError "SG-IMPORT FAIL: the bridge is visible without C2Bridge"
  if (env.find? `SingularityLab.Geometry.LorentzMetric.riem).isSome then
    throwError "SG-IMPORT FAIL: the smooth curvature is visible"
  logInfo m!"SG-IMPORT PASS: the general C² results are declared in C2Metric/C2Curvature/C2Geodesic; {projMods.size} project modules in the closure ({projMods.toList}); no smooth curvature/curve/flow, space-time, Minkowski, bridge or control module imported"

#sg17_import_control
