import SingularityLab.MatrixODE.AverageIntegralLimit

/-!
# SG-16 single-module import control

Importing **only** `SingularityLab.MatrixODE.AverageIntegralLimit` must expose the real-parameter
limits (`tendsto_plateauQ`, `tendsto_halfQ`, `tendsto_halfQ_refl`), the exact classification
(`twoSidedHalfPlateauAverage_iff_past_le_total`), the zero-total rigidity and the transparent
integral objects (`AverageIntegral`), but must **not** bring any space-time module into the
closure (no `SingularityLab.Geometry.*` module at all: in particular not `AverageIntegralDomain`,
`AverageIntegralBridge`, `PlaneWaveIntegral`) nor the scalar controls `PulseControls`: the scalar
classification is model-free and space-time-free.

Run: `lake env lean -DautoImplicit=false audit/SG16ImportControl.lean`.
-/

open Lean Elab Command

#check @SingularityLab.MatrixODE.tendsto_plateauQ
#check @SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_iff_past_le_total

elab "#sg16_import_control" : command => do
  let env ← getEnv
  let expect : List (Name × Name) := [
    (``SingularityLab.MatrixODE.tendsto_plateauQ, `SingularityLab.MatrixODE.AverageIntegralLimit),
    (``SingularityLab.MatrixODE.tendsto_halfQ_refl, `SingularityLab.MatrixODE.AverageIntegralLimit),
    (``SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_iff_past_le_total,
      `SingularityLab.MatrixODE.AverageIntegralLimit),
    (``SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_iff_eq_zero_of_total_eq_zero,
      `SingularityLab.MatrixODE.AverageIntegralLimit),
    (``SingularityLab.MatrixODE.total, `SingularityLab.MatrixODE.AverageIntegral),
    (``SingularityLab.MatrixODE.pastPart, `SingularityLab.MatrixODE.AverageIntegral)]
  for (n, m) in expect do
    let some idx := env.getModuleIdxFor? n | throwError "SG-IMPORT FAIL: {n} not imported"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "SG-IMPORT FAIL: {n} is declared in {env.header.moduleNames[idx.toNat]!}, expected {m}"
  let geo := env.header.moduleNames.filter fun m => (`SingularityLab.Geometry).isPrefixOf m
  unless geo.isEmpty do
    throwError "SG-IMPORT FAIL: space-time modules in the import closure: {geo}"
  if env.header.moduleNames.contains `SingularityLab.MatrixODE.PulseControls then
    throwError "SG-IMPORT FAIL: PulseControls is in the import closure"
  if (env.find? `SingularityLab.Geometry.LorentzSpacetime.new_iff_ricci_integrals).isSome then
    throwError "SG-IMPORT FAIL: the space-time New dictionary is visible without AverageIntegralBridge"
  let projMods := env.header.moduleNames.filter fun m => (`SingularityLab).isPrefixOf m
  logInfo m!"SG-IMPORT PASS: the limits, the classification and the zero-total rigidity are declared in SingularityLab.MatrixODE.AverageIntegralLimit; {projMods.size} project modules in the closure; no SingularityLab.Geometry module and no PulseControls imported"

#sg16_import_control
