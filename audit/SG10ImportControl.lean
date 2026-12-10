import SingularityLab.Geometry.MatterConvergence

/-!
# SG-10 single-module import control

Importing **only** `SingularityLab.Geometry.MatterConvergence` must expose the independent matter
averaged conditions and their equivalence with the geometric averages (declared there), together
with the stress tensor (`StressTensor`) and the metric trace (`EinsteinTrace`) they are built on,
and must **not** expose the matter budget / trigger module, the controls module or the kinetic
module.
Run: `lake env lean -DautoImplicit=false audit/SG10ImportControl.lean`.
-/

open Lean Elab Command

#check @SingularityLab.Geometry.LorentzSpacetime.NullMatterPlateauAverage
#check @SingularityLab.Geometry.LorentzSpacetime.TimelikeMatterPlateauAverage
#check @SingularityLab.Geometry.LorentzSpacetime.nullMatter_iff_nullPlateau
#check @SingularityLab.Geometry.LorentzSpacetime.EinsteinEquation

elab "#sg10_import_control" : command => do
  let env ← getEnv
  let expect : List (Name × Name) := [
    (``SingularityLab.Geometry.LorentzSpacetime.NullMatterPlateauAverage,
      `SingularityLab.Geometry.MatterConvergence),
    (``SingularityLab.Geometry.LorentzSpacetime.TimelikeMatterPlateauAverage,
      `SingularityLab.Geometry.MatterConvergence),
    (``SingularityLab.Geometry.LorentzSpacetime.nullMatter_iff_nullPlateau,
      `SingularityLab.Geometry.MatterConvergence),
    (``SingularityLab.Geometry.LorentzSpacetime.EinsteinEquation,
      `SingularityLab.Geometry.StressTensor),
    (``SingularityLab.Geometry.LorentzMetric.traceG, `SingularityLab.Geometry.EinsteinTrace)]
  for (n, m) in expect do
    let some idx := env.getModuleIdxFor? n | throwError "SG-IMPORT FAIL: {n} not imported"
    let mod := env.header.moduleNames[idx.toNat]!
    unless mod == m do
      throwError "SG-IMPORT FAIL: {n} is declared in {mod}, expected {m}"
  for m in [`SingularityLab.Geometry.MatterBudgetHP, `SingularityLab.Geometry.MatterControls,
      `SingularityLab.Geometry.MatterKinetic] do
    if env.header.moduleNames.contains m then
      throwError "SG-IMPORT FAIL: {m} is in the import closure"
  if (env.find? `SingularityLab.Geometry.LorentzSpacetime.HPMatterBudgetTrappingCondition).isSome then
    throwError "SG-IMPORT FAIL: the matter trapping predicate is visible"
  let projMods := env.header.moduleNames.filter fun m => (`SingularityLab).isPrefixOf m
  logInfo m!"SG-IMPORT PASS: the independent matter averages and their equivalence are declared in SingularityLab.Geometry.MatterConvergence (stress tensor in StressTensor, metric trace in EinsteinTrace); {projMods.size} project modules in the closure; MatterBudgetHP, MatterControls and MatterKinetic not imported"

#sg10_import_control
