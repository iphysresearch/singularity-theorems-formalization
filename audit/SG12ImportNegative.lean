import SingularityLab.Geometry.PointConeTrigger

/-!
# SG-12 single-module import negative control (expected to FAIL at its only `#check`)

With only `Geometry.PointConeTrigger` imported, the plane-wave control declared in
`Geometry.ConeAreaControls` must not be visible.  This is a **compile** control; the mathematical
negative control is `Minkowski.mink_not_isReconvergingDir` (a proved Lean statement).
-/

-- expected error: unknown identifier
#check @SingularityLab.Geometry.PlaneWave.pw_isReconvergingDir_via_area
