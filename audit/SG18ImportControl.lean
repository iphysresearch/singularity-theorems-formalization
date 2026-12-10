import SingularityLab.Geometry.C2Chart

/-!
# SG-18 import control (core covariance layer only)

Importing **only** `SingularityLab.Geometry.C2Chart` must expose the general covariance results
(`Γ_pullback`, `Γ_pullback_apply`, `covD_pullback`, `isGeodesic_comp`, `isGeodesic_iff`,
`riem_pullback`, `ricci_pullback`) but must **not** bring into the closure the frozen smooth
chart-change module (`Geometry.ChartChange`), the smooth curvature/curve/flow modules, any
space-time module, Minkowski, the SG-17 bridge or strict control, the SG-18 bridge or the SG-18
shear controls.  Allowed project modules: `Geometry.Lorentz`, `Geometry.LeviCivita` (generic
Koszul helper) and the SG-17/SG-18 `C²` core.

Run: `lake env lean -DautoImplicit=false audit/SG18ImportControl.lean`.
-/

open Lean Elab Command

#check @SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.isGeodesic_iff
#check @SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.ricci_pullback

elab "#sg18_import_control" : command => do
  let env ← getEnv
  let expect : List (Name × Name) := [
    (``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3, `SingularityLab.Geometry.C2ChartDefs),
    (``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.pullback,
      `SingularityLab.Geometry.C2ChartDefs),
    (``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.Γ_pullback,
      `SingularityLab.Geometry.C2Chart),
    (``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.covD_pullback,
      `SingularityLab.Geometry.C2Chart),
    (``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.isGeodesic_iff,
      `SingularityLab.Geometry.C2Chart),
    (``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.riem_pullback,
      `SingularityLab.Geometry.C2Chart),
    (``SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.ricci_pullback,
      `SingularityLab.Geometry.C2Chart)]
  for (n, m) in expect do
    let some idx := env.getModuleIdxFor? n | throwError "SG-IMPORT FAIL: {n} not imported"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "SG-IMPORT FAIL: {n} is declared in {env.header.moduleNames[idx.toNat]!}, expected {m}"
  let projMods := env.header.moduleNames.filter fun m => (`SingularityLab).isPrefixOf m
  let allowed : List Name := [`SingularityLab.Geometry.Lorentz, `SingularityLab.Geometry.LeviCivita,
    `SingularityLab.Geometry.C2Defs, `SingularityLab.Geometry.C2Metric,
    `SingularityLab.Geometry.C2Curvature, `SingularityLab.Geometry.C2Geodesic,
    `SingularityLab.Geometry.C2ChartDefs, `SingularityLab.Geometry.C2Chart]
  let extra := projMods.filter fun m => !allowed.contains m
  unless extra.isEmpty do
    throwError "SG-IMPORT FAIL: unexpected project modules in the closure: {extra}"
  if (env.find? `SingularityLab.Geometry.LorentzMetric.ChartMap.pullback).isSome then
    throwError "SG-IMPORT FAIL: the frozen smooth chart change is visible"
  if (env.find? `SingularityLab.Geometry.LorentzMetric.ChartMap.toC3).isSome then
    throwError "SG-IMPORT FAIL: the SG-18 bridge is visible without C2ChartBridge"
  if (env.find? `SingularityLab.Geometry.Shear.Phi).isSome then
    throwError "SG-IMPORT FAIL: the shear control is visible"
  logInfo m!"SG-IMPORT PASS: the general covariance results are declared in C2ChartDefs/C2Chart; {projMods.size} project modules in the closure ({projMods.toList}); no smooth chart-change/curvature/curve/flow, space-time, Minkowski, bridge or control module imported"

#sg18_import_control
