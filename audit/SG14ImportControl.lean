import SingularityLab.Geometry.CosmicFlrwRigidity

/-!
# SG-14 single-module import control

Importing **only** `SingularityLab.Geometry.CosmicFlrwRigidity` must expose the main theorem
`timelikePlateauAverage_iff`, the exclusion `not_TPA_and_causalGeneric` and the comoving lines
(declared there), the constructed curvature (`CosmicFlrwCurvature`) and the model
(`CosmicFlrwMetric`), but must **not** expose the controls file (`CosmicFlrwControls`), the SG-13
causal/package files (`FlrwCausal`, `FlrwPackage`) or the SG-06 HP root (`HalfLineHP`): the main
theorem and the exclusion are available without the controls and without the HP root module.
Run: `lake env lean -DautoImplicit=false audit/SG14ImportControl.lean`.
-/

open Lean Elab Command

#check @SingularityLab.Geometry.CosmicFlrw.timelikePlateauAverage_iff
#check @SingularityLab.Geometry.CosmicFlrw.not_TPA_and_causalGeneric

elab "#sg14_import_control" : command => do
  let env ← getEnv
  let expect : List (Name × Name) := [
    (``SingularityLab.Geometry.CosmicFlrw.timelikePlateauAverage_iff,
      `SingularityLab.Geometry.CosmicFlrwRigidity),
    (``SingularityLab.Geometry.CosmicFlrw.not_TPA_and_causalGeneric,
      `SingularityLab.Geometry.CosmicFlrwRigidity),
    (``SingularityLab.Geometry.CosmicFlrw.line_maximal, `SingularityLab.Geometry.CosmicFlrwRigidity),
    (``SingularityLab.Geometry.CosmicFlrw.ricA_line, `SingularityLab.Geometry.CosmicFlrwRigidity),
    (``SingularityLab.Geometry.CosmicFlrw.ricci_eq, `SingularityLab.Geometry.CosmicFlrwCurvature),
    (``SingularityLab.Geometry.CosmicFlrw.spacetime, `SingularityLab.Geometry.CosmicFlrwMetric)]
  for (n, m) in expect do
    let some idx := env.getModuleIdxFor? n | throwError "SG-IMPORT FAIL: {n} not imported"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "SG-IMPORT FAIL: {n} is declared in {env.header.moduleNames[idx.toNat]!}, expected {m}"
  for m in [`SingularityLab.Geometry.CosmicFlrwControls, `SingularityLab.Geometry.FlrwCausal,
      `SingularityLab.Geometry.FlrwPackage, `SingularityLab.Geometry.HalfLineHP] do
    if env.header.moduleNames.contains m then
      throwError "SG-IMPORT FAIL: {m} is in the import closure"
  if (env.find? `SingularityLab.Geometry.CosmicFlrw.exp_not_TPA).isSome then
    throwError "SG-IMPORT FAIL: the a = exp control is visible without CosmicFlrwControls"
  let projMods := env.header.moduleNames.filter fun m => (`SingularityLab).isPrefixOf m
  logInfo m!"SG-IMPORT PASS: the main iff, the exclusion and the comoving lines are declared in SingularityLab.Geometry.CosmicFlrwRigidity; {projMods.size} project modules in the closure; CosmicFlrwControls, FlrwCausal, FlrwPackage and HalfLineHP not imported"

#sg14_import_control
