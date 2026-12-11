import SingularityLab.Geometry.PointConeTrigger

/-!
# SG-12 single-module import control

Importing **only** `SingularityLab.Geometry.PointConeTrigger` must expose the main bridge
`areaReconvergingDir_iff`, the cone iffs and the area HP root (declared there), the area/expansion
theory (`PointConeArea`) and the definitions (`PointConeVariation`), but must **not** expose the
controls (`ConeAreaControls`).
Run: `lake env lean -DautoImplicit=false audit/SG12ImportControl.lean`.
-/

open Lean Elab Command

#check @SingularityLab.Geometry.LorentzSpacetime.areaReconvergingDir_iff
#check @SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_area

elab "#sg12_import_control" : command => do
  let env ← getEnv
  let expect : List (Name × Name) := [
    (``SingularityLab.Geometry.LorentzSpacetime.areaReconvergingDir_iff,
      `SingularityLab.Geometry.PointConeTrigger),
    (``SingularityLab.Geometry.LorentzSpacetime.isPastAreaReconvergingCone_iff,
      `SingularityLab.Geometry.PointConeTrigger),
    (``SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_area_witness,
      `SingularityLab.Geometry.PointConeTrigger),
    (``SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneArea_eq_abs_det,
      `SingularityLab.Geometry.PointConeArea),
    (``SingularityLab.Geometry.LorentzSpacetime.AreaReconvergingDir,
      `SingularityLab.Geometry.PointConeVariation)]
  for (n, m) in expect do
    let some idx := env.getModuleIdxFor? n | throwError "SG-IMPORT FAIL: {n} not imported"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "SG-IMPORT FAIL: {n} is declared in {env.header.moduleNames[idx.toNat]!}, expected {m}"
  if env.header.moduleNames.contains `SingularityLab.Geometry.ConeAreaControls then
    throwError "SG-IMPORT FAIL: ConeAreaControls is in the import closure"
  if (env.find? `SingularityLab.Geometry.PlaneWave.pw_isReconvergingDir_via_area).isSome then
    throwError "SG-IMPORT FAIL: the plane-wave control is visible without ConeAreaControls"
  let projMods := env.header.moduleNames.filter fun m => (`SingularityLab).isPrefixOf m
  logInfo m!"SG-IMPORT PASS: the bridge, the cone iffs and the area HP root are declared in SingularityLab.Geometry.PointConeTrigger; {projMods.size} project modules in the closure; ConeAreaControls not imported"

#sg12_import_control
