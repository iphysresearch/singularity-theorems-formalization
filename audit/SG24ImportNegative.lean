import SingularityLab.Geometry.C2ConjMain

/-!
# SG-24 import negative control (expected to FAIL at its only `#check`)

With only the general SG-24 core imported, the plane-wave conjugacy application declared in
`Geometry.C2ConjCtlPW` must not be visible.  This is a **compile** control; the mathematical
negative controls are `negativeEndConjugate` and `negativeFlatNoConjugate`.
-/

-- expected error: unknown identifier
#check @SingularityLab.Geometry.controlPWConjugate
