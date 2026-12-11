import SingularityLab.Geometry.PlaneWaveAverage

/-!
# SG-07 single-module import control

Importing **only** `SingularityLab.Geometry.PlaneWaveAverage` must expose the two averaged
conditions of the actual `controlP` plane wave, declared in that module, with
`PlaneWaveControls` (where the pointwise NCC/TCC failures and the strictness root live) outside the
import closure.
Run: `lake env lean -DautoImplicit=false audit/SG07ImportControl.lean`.
-/

open Lean Elab Command

#check @SingularityLab.Geometry.PlaneWave.controlP_timelikePlateauAverage
#check @SingularityLab.Geometry.PlaneWave.controlP_nullHalfLinePlateauAverage

elab "#sg07_import_control" : command => do
  let env ← getEnv
  for n in [``SingularityLab.Geometry.PlaneWave.controlP_timelikePlateauAverage,
      ``SingularityLab.Geometry.PlaneWave.controlP_nullHalfLinePlateauAverage] do
    let some idx := env.getModuleIdxFor? n | throwError "SG-IMPORT FAIL: {n} not imported"
    let mod := env.header.moduleNames[idx.toNat]!
    unless mod == `SingularityLab.Geometry.PlaneWaveAverage do
      throwError "SG-IMPORT FAIL: {n} is declared in {mod}"
  if env.header.moduleNames.contains `SingularityLab.Geometry.PlaneWaveControls then
    throwError "SG-IMPORT FAIL: PlaneWaveControls is in the import closure"
  if (env.find? `SingularityLab.Geometry.PlaneWave.controlP_not_nullRicciConvergence).isSome then
    throwError "SG-IMPORT FAIL: the pointwise-failure theorem is visible"
  let projMods := env.header.moduleNames.filter fun m => (`SingularityLab).isPrefixOf m
  logInfo m!"SG-IMPORT PASS: both averaged conditions are declared in SingularityLab.Geometry.PlaneWaveAverage; {projMods.size} project modules in the closure; PlaneWaveControls not imported"

#sg07_import_control
