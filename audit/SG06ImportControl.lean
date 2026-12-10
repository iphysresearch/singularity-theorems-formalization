import SingularityLab.MatrixODE.TidalVanish

/-!
# SG-06 single-module import control (SG-05 review §5.1)

Importing **only** `SingularityLab.MatrixODE.TidalVanish` must expose the SG-04 theorem
`tidal_eq_zero_of_index_nonneg` again (its SG-04 proof is restored in that module), with the
SG-04 type, declared in `TidalVanish` itself, and without `MatrixODE.PlateauAverage` (where the
SG-05 averaged generalisation lives) in the import closure.
Run: `lake env lean -DautoImplicit=false audit/SG06ImportControl.lean`.
-/

open Lean Elab Command

#check @SingularityLab.MatrixODE.tidal_eq_zero_of_index_nonneg

elab "#sg06_import_control" : command => do
  let env ← getEnv
  let n := ``SingularityLab.MatrixODE.tidal_eq_zero_of_index_nonneg
  let some idx := env.getModuleIdxFor? n | throwError "SG-IMPORT FAIL: {n} not imported"
  let mod := env.header.moduleNames[idx.toNat]!
  unless mod == `SingularityLab.MatrixODE.TidalVanish do
    throwError "SG-IMPORT FAIL: {n} is declared in {mod}"
  if env.header.moduleNames.contains `SingularityLab.MatrixODE.PlateauAverage then
    throwError "SG-IMPORT FAIL: PlateauAverage is in the import closure"
  if (env.find? `SingularityLab.MatrixODE.tidal_eq_zero_of_index_avg).isSome then
    throwError "SG-IMPORT FAIL: the averaged theorem is visible"
  let projMods := env.header.moduleNames.filter fun m => (`SingularityLab).isPrefixOf m
  logInfo m!"SG-IMPORT PASS: {n} is declared in {mod}; project modules in the closure: {projMods.toList}; PlateauAverage not imported"

#sg06_import_control
