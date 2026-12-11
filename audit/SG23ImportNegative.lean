import SingularityLab.Geometry.C2RadialTime

/-!
# SG-23 import negative control (expected to FAIL at its only `#check`)

With only the general SG-23 core imported, the plane-wave negative-index application declared in
`Geometry.C2RadialCtlPW` must not be visible.  This is a **compile** control; the mathematical
negative controls are `negative_endpointDrift` and `negative_tangential`.
-/

-- expected error: unknown identifier
#check @SingularityLab.Geometry.control_planeWave
