import SingularityLab.Geometry.PrincipalPressure

/-!
# SG-15 single-module import control

Importing **only** `SingularityLab.Geometry.PrincipalPressure` must expose the type-I metric trace
`TypeI.IsFrame.formTrace_eq`, the pointwise criteria (`TypeI.IsFrame.causalPos_ricci_iff`,
`LorentzSpacetime.ricciConvergenceAt_iff_typeI`, `LorentzSpacetime.matterSECAt_iff_typeI`) and
the transparent definitions (`EnergyConditions`), but must **not** expose the general dictionary
(`EnergyDictionary`), the control data and controls (`EnergyControlData`, `EnergyControls`), the
classical Hawking–Penrose module (`ClassicalHP`) or the SG-06 HP root (`HalfLineHP`): the type-I
criteria are available without any Hawking–Penrose theorem.
Run: `lake env lean -DautoImplicit=false audit/SG15ImportControl.lean`.
-/

open Lean Elab Command

#check @SingularityLab.Geometry.TypeI.IsFrame.formTrace_eq
#check @SingularityLab.Geometry.LorentzSpacetime.ricciConvergenceAt_iff_typeI

elab "#sg15_import_control" : command => do
  let env ← getEnv
  let expect : List (Name × Name) := [
    (``SingularityLab.Geometry.TypeI.IsFrame.formTrace_eq,
      `SingularityLab.Geometry.PrincipalPressure),
    (``SingularityLab.Geometry.TypeI.IsFrame.causalPos_ricci_iff,
      `SingularityLab.Geometry.PrincipalPressure),
    (``SingularityLab.Geometry.LorentzSpacetime.ricciConvergenceAt_iff_typeI,
      `SingularityLab.Geometry.PrincipalPressure),
    (``SingularityLab.Geometry.LorentzSpacetime.matterSECAt_iff_typeI,
      `SingularityLab.Geometry.PrincipalPressure),
    (``SingularityLab.Geometry.LorentzSpacetime.MatterSEC, `SingularityLab.Geometry.EnergyConditions),
    (``SingularityLab.Geometry.LorentzSpacetime.TypeIFrame, `SingularityLab.Geometry.EnergyConditions)]
  for (n, m) in expect do
    let some idx := env.getModuleIdxFor? n | throwError "SG-IMPORT FAIL: {n} not imported"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "SG-IMPORT FAIL: {n} is declared in {env.header.moduleNames[idx.toNat]!}, expected {m}"
  for m in [`SingularityLab.Geometry.EnergyDictionary, `SingularityLab.Geometry.EnergyControlData,
      `SingularityLab.Geometry.EnergyControls, `SingularityLab.Geometry.ClassicalHP,
      `SingularityLab.Geometry.HalfLineHP] do
    if env.header.moduleNames.contains m then
      throwError "SG-IMPORT FAIL: {m} is in the import closure"
  if (env.find? `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterSEC).isSome then
    throwError "SG-IMPORT FAIL: the HP application is visible without EnergyDictionary"
  let projMods := env.header.moduleNames.filter fun m => (`SingularityLab).isPrefixOf m
  logInfo m!"SG-IMPORT PASS: the type-I trace and the pointwise criteria are declared in SingularityLab.Geometry.PrincipalPressure; {projMods.size} project modules in the closure; EnergyDictionary, EnergyControlData, EnergyControls, ClassicalHP and HalfLineHP not imported"

#sg15_import_control
