import SingularityLab.Geometry.ScalarPotential

/-!
# SG-11R single-module import negative control (expected to FAIL at its only `#check`)

With only `Geometry.ScalarPotential` imported, the point-source conjugate result declared in
`Geometry.ScalarPointControls` must not be visible.
-/

-- expected error: unknown identifier
#check @SingularityLab.Geometry.phiU_scalarStress_conjugate
