import SingularityLab.Geometry.ScalarMatterTrigger

/-!
# SG-11R single-module import control

Importing **only** `SingularityLab.Geometry.ScalarMatterTrigger` must expose the trigger conversion
and both original-trigger matter roots (declared there), but must **not** expose the smooth
potential / KG system (`ScalarPotential`, `ScalarKGHP`) or the point-source control
(`ScalarPointControls`).
Run: `lake env lean -DautoImplicit=false audit/SG11RImportControl.lean`.
-/

open Lean Elab Command

#check @SingularityLab.Geometry.LorentzSpacetime.originalTrigger_implies_matterBudget
#check @SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar_via_matter

elab "#sg11r_import_control" : command => do
  let env ← getEnv
  let expect : List (Name × Name) := [
    (``SingularityLab.Geometry.LorentzSpacetime.originalTrigger_implies_matterBudget,
      `SingularityLab.Geometry.ScalarMatterTrigger),
    (``SingularityLab.Geometry.LorentzSpacetime.originalTriggerDual_implies_matterBudget,
      `SingularityLab.Geometry.ScalarMatterTrigger),
    (``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar_via_matter,
      `SingularityLab.Geometry.ScalarMatterTrigger)]
  for (n, m) in expect do
    let some idx := env.getModuleIdxFor? n | throwError "SG-IMPORT FAIL: {n} not imported"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "SG-IMPORT FAIL: {n} is declared in {env.header.moduleNames[idx.toNat]!}, expected {m}"
  for m in [`SingularityLab.Geometry.ScalarPotential, `SingularityLab.Geometry.ScalarKGHP,
      `SingularityLab.Geometry.ScalarPointControls] do
    if env.header.moduleNames.contains m then
      throwError "SG-IMPORT FAIL: {m} is in the import closure"
  if (env.find? `SingularityLab.Geometry.SmoothPotential).isSome then
    throwError "SG-IMPORT FAIL: the smooth potential is visible without ScalarPotential"
  if (env.find? `SingularityLab.Geometry.phiU_scalarStress_conjugate).isSome then
    throwError "SG-IMPORT FAIL: the point control is visible without ScalarPointControls"
  let projMods := env.header.moduleNames.filter fun m => (`SingularityLab).isPrefixOf m
  logInfo m!"SG-IMPORT PASS: the trigger conversion and both original-trigger matter roots are declared in SingularityLab.Geometry.ScalarMatterTrigger; {projMods.size} project modules in the closure; ScalarPotential, ScalarKGHP and ScalarPointControls not imported"

#sg11r_import_control
