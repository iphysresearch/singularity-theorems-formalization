import SingularityLab.MatrixODE.PlateauBudget

/-!
# SG-08 single-module import control

Importing **only** `SingularityLab.MatrixODE.PlateauBudget` must expose the finite-window index
cost and its focusing theorem, and must **not** expose the geometry layer
(`Geometry.NullPlateauBudget`, `Geometry.SurfaceBudgetHP`) nor the ODE controls module.
Run: `lake env lean -DautoImplicit=false audit/SG08ImportControl.lean`.
-/

open Lean Elab Command

#check @SingularityLab.MatrixODE.exists_det_zero_of_indexCost
#check @SingularityLab.MatrixODE.sum_indexForm_half_eq_indexCost
#check @SingularityLab.MatrixODE.PlateauFocusingBudget

elab "#sg08_import_control" : command => do
  let env ← getEnv
  for n in [``SingularityLab.MatrixODE.exists_det_zero_of_indexCost,
      ``SingularityLab.MatrixODE.sum_indexForm_half_eq_indexCost,
      ``SingularityLab.MatrixODE.PlateauFocusingBudget,
      ``SingularityLab.MatrixODE.indexCost] do
    let some idx := env.getModuleIdxFor? n | throwError "SG-IMPORT FAIL: {n} not imported"
    let mod := env.header.moduleNames[idx.toNat]!
    unless mod == `SingularityLab.MatrixODE.PlateauBudget do
      throwError "SG-IMPORT FAIL: {n} is declared in {mod}"
  for m in [`SingularityLab.Geometry.NullPlateauBudget, `SingularityLab.Geometry.SurfaceBudgetHP,
      `SingularityLab.MatrixODE.PlateauBudgetControls] do
    if env.header.moduleNames.contains m then
      throwError "SG-IMPORT FAIL: {m} is in the import closure"
  if (env.find? `SingularityLab.Geometry.LorentzSpacetime.TrappedSurfaceFiniteBudget).isSome then
    throwError "SG-IMPORT FAIL: the surface budget predicate is visible"
  let projMods := env.header.moduleNames.filter fun m => (`SingularityLab).isPrefixOf m
  logInfo m!"SG-IMPORT PASS: the matrix-layer budget theorem, trace identity and predicate are declared in SingularityLab.MatrixODE.PlateauBudget; {projMods.size} project modules in the closure; NullPlateauBudget, SurfaceBudgetHP and PlateauBudgetControls not imported"

#sg08_import_control
