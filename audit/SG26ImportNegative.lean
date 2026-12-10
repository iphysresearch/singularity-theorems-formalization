import SingularityLab.Geometry.C2ExpRadial

/-!
# SG-26 import negative control (expected to FAIL at its only `#check`)

With only the general SG-26 core imported, the plane-wave conjugate-kernel application declared in
`Geometry.C2ExpCtlPW` must not be visible.  This is a **compile** control; the mathematical
negative controls are `negativeHalfExpDomain` and the kernel in `controlPWExpKernel`.
-/

-- expected error: unknown identifier
#check @SingularityLab.Geometry.PlaneWave.controlPWExpKernel
