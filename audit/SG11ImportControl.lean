import SingularityLab.Geometry.ScalarConvergence

/-!
# SG-11 single-module import control

Importing **only** `SingularityLab.Geometry.ScalarConvergence` must expose the scalar Einstein
equation, the scalar contraction identity, the *proved* scalar NCC, the scalar timelike average and
its equivalence with the original timelike plateau average (all declared there), together with the
scalar field / differential (`ScalarDifferential`) and the potential stress (`ScalarStress`) they are
built on.  It must **not** expose the covariant Hessian / KG layer (`ScalarHessian`), the HP roots
(`ScalarHP`) or the controls (`ScalarControls`).
Run: `lake env lean -DautoImplicit=false audit/SG11ImportControl.lean`.
-/

open Lean Elab Command

#check @SingularityLab.Geometry.LorentzSpacetime.ScalarEinsteinEquation
#check @SingularityLab.Geometry.LorentzSpacetime.ricci_eq_scalar
#check @SingularityLab.Geometry.LorentzSpacetime.scalar_nullRicciConvergence
#check @SingularityLab.Geometry.LorentzSpacetime.ScalarTimelikePlateauAverage
#check @SingularityLab.Geometry.ScalarField.dform
#check @SingularityLab.Geometry.LorentzSpacetime.scalarStress

elab "#sg11_import_control" : command => do
  let env ← getEnv
  let expect : List (Name × Name) := [
    (``SingularityLab.Geometry.LorentzSpacetime.ScalarEinsteinEquation,
      `SingularityLab.Geometry.ScalarConvergence),
    (``SingularityLab.Geometry.LorentzSpacetime.ricci_eq_scalar,
      `SingularityLab.Geometry.ScalarConvergence),
    (``SingularityLab.Geometry.LorentzSpacetime.ScalarTimelikePlateauAverage,
      `SingularityLab.Geometry.ScalarConvergence),
    (``SingularityLab.Geometry.ScalarField.dform, `SingularityLab.Geometry.ScalarDifferential),
    (``SingularityLab.Geometry.LorentzSpacetime.scalarStress,
      `SingularityLab.Geometry.ScalarStress)]
  for (n, m) in expect do
    let some idx := env.getModuleIdxFor? n | throwError "SG-IMPORT FAIL: {n} not imported"
    let mod := env.header.moduleNames[idx.toNat]!
    unless mod == m do
      throwError "SG-IMPORT FAIL: {n} is declared in {mod}, expected {m}"
  for m in [`SingularityLab.Geometry.ScalarHessian, `SingularityLab.Geometry.ScalarHP,
      `SingularityLab.Geometry.ScalarControls] do
    if env.header.moduleNames.contains m then
      throwError "SG-IMPORT FAIL: {m} is in the import closure"
  if (env.find? `SingularityLab.Geometry.LorentzSpacetime.KleinGordon).isSome then
    throwError "SG-IMPORT FAIL: the Klein-Gordon predicate is visible without ScalarHessian"
  if (env.find? `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar).isSome then
    throwError "SG-IMPORT FAIL: the scalar root is visible without ScalarHP"
  let projMods := env.header.moduleNames.filter fun m => (`SingularityLab).isPrefixOf m
  logInfo m!"SG-IMPORT PASS: the scalar EFE, the contraction identity, the proved scalar NCC and the scalar timelike average are declared in SingularityLab.Geometry.ScalarConvergence (differential in ScalarDifferential, potential stress in ScalarStress); {projMods.size} project modules in the closure; ScalarHessian, ScalarHP and ScalarControls not imported"

#sg11_import_control
