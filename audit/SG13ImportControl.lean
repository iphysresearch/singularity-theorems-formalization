import SingularityLab.Geometry.FlrwCausal

/-!
# SG-13 single-module import control

Importing **only** `SingularityLab.Geometry.FlrwCausal` must expose chronology, genericity, the
no-complete-causal-geodesic theorem and the averaged conditions (declared there), the curvature
(`FlrwCurvature`) and the model (`FlrwMetric`), but must **not** expose the trapped-surface file
(`FlrwTrapped`) or the package (`FlrwPackage`): the vacuity diagnostic is available without the
trapped surface and without the HP root call.
Run: `lake env lean -DautoImplicit=false audit/SG13ImportControl.lean`.
-/

open Lean Elab Command

#check @SingularityLab.Geometry.Flrw.no_complete_future_causal_geodesic
#check @SingularityLab.Geometry.Flrw.causalGeneric

elab "#sg13_import_control" : command => do
  let env ← getEnv
  let expect : List (Name × Name) := [
    (``SingularityLab.Geometry.Flrw.no_complete_future_causal_geodesic,
      `SingularityLab.Geometry.FlrwCausal),
    (``SingularityLab.Geometry.Flrw.isChronological, `SingularityLab.Geometry.FlrwCausal),
    (``SingularityLab.Geometry.Flrw.causalGeneric, `SingularityLab.Geometry.FlrwCausal),
    (``SingularityLab.Geometry.Flrw.timelikePlateauAverage, `SingularityLab.Geometry.FlrwCausal),
    (``SingularityLab.Geometry.Flrw.not_ricciConvergence, `SingularityLab.Geometry.FlrwCurvature),
    (``SingularityLab.Geometry.Flrw.spacetime, `SingularityLab.Geometry.FlrwMetric)]
  for (n, m) in expect do
    let some idx := env.getModuleIdxFor? n | throwError "SG-IMPORT FAIL: {n} not imported"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "SG-IMPORT FAIL: {n} is declared in {env.header.moduleNames[idx.toNat]!}, expected {m}"
  for m in [`SingularityLab.Geometry.FlrwTrapped, `SingularityLab.Geometry.FlrwPackage,
      `SingularityLab.Geometry.HalfLineHP] do
    if env.header.moduleNames.contains m then
      throwError "SG-IMPORT FAIL: {m} is in the import closure"
  if (env.find? `SingularityLab.Geometry.Flrw.hpTrappingCondition).isSome then
    throwError "SG-IMPORT FAIL: the trapped-surface result is visible without FlrwTrapped"
  let projMods := env.header.moduleNames.filter fun m => (`SingularityLab).isPrefixOf m
  logInfo m!"SG-IMPORT PASS: chronology, genericity, the vacuity diagnostic and the averaged conditions are declared in SingularityLab.Geometry.FlrwCausal; {projMods.size} project modules in the closure; FlrwTrapped, FlrwPackage and HalfLineHP not imported"

#sg13_import_control
