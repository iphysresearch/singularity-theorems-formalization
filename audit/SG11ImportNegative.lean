import SingularityLab.Geometry.ScalarStress

/-!
# SG-11 single-module import negative control (expected to FAIL at its only `#check`)

With only `Geometry.ScalarStress` imported, the scalar HP root declared in `Geometry.ScalarHP`
must not be visible.
-/

-- expected error: unknown identifier
#check @SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar
