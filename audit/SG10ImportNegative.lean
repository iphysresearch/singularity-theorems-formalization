import SingularityLab.Geometry.StressTensor

/-!
# SG-10 single-module import negative control (expected to FAIL at its only `#check`)

With only `Geometry.StressTensor` imported, the matter averaged conditions declared in
`Geometry.MatterConvergence` must not be visible.
-/

-- expected error: unknown identifier
#check @SingularityLab.Geometry.LorentzSpacetime.NullMatterPlateauAverage
