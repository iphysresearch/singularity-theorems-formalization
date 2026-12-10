import SingularityLab.Geometry.PointPlateauBudget

/-!
# SG-09 single-module import control

Importing **only** `SingularityLab.Geometry.PointPlateauBudget` must expose the point-source finite
budget predicate, the real point-cone exit and the two point-source branch roots, and must **not**
expose the unified three-branch root module or the controls module.
Run: `lake env lean -DautoImplicit=false audit/SG09ImportControl.lean`.
-/

open Lean Elab Command

#check @SingularityLab.Geometry.LorentzSpacetime.ReconvergingFiniteBudget
#check @SingularityLab.Geometry.LorentzSpacetime.exit_of_reconverging_pointBudget
#check @SingularityLab.Geometry.LorentzSpacetime.incomplete_of_futureReconvergingCone_budget

elab "#sg09_import_control" : command => do
  let env ← getEnv
  for n in [``SingularityLab.Geometry.LorentzSpacetime.ReconvergingFiniteBudget,
      ``SingularityLab.Geometry.LorentzSpacetime.exit_of_reconverging_pointBudget,
      ``SingularityLab.Geometry.LorentzSpacetime.incomplete_of_futureReconvergingCone_budget,
      ``SingularityLab.Geometry.LorentzSpacetime.conjugate_of_finiteWindow_null_along] do
    let some idx := env.getModuleIdxFor? n | throwError "SG-IMPORT FAIL: {n} not imported"
    let mod := env.header.moduleNames[idx.toNat]!
    unless mod == `SingularityLab.Geometry.PointPlateauBudget ||
        mod == `SingularityLab.Geometry.PointSourceBudgetAlong do
      throwError "SG-IMPORT FAIL: {n} is declared in {mod}"
  for m in [`SingularityLab.Geometry.FiniteBudgetHP, `SingularityLab.Geometry.PointBudgetControls] do
    if env.header.moduleNames.contains m then
      throwError "SG-IMPORT FAIL: {m} is in the import closure"
  if (env.find? `SingularityLab.Geometry.LorentzSpacetime.HPFiniteBudgetTrappingCondition).isSome then
    throwError "SG-IMPORT FAIL: the unified trapping predicate is visible"
  let projMods := env.header.moduleNames.filter fun m => (`SingularityLab).isPrefixOf m
  logInfo m!"SG-IMPORT PASS: the point-source budget predicate, exit and branch roots are declared in SingularityLab.Geometry.PointPlateauBudget (with the 09A criterion in PointSourceBudgetAlong); {projMods.size} project modules in the closure; FiniteBudgetHP and PointBudgetControls not imported"

#sg09_import_control
