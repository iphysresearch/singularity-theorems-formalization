import SingularityLab.Geometry.C2NullMain

/-!
# SG-25 import negative control (expected to FAIL at its only `#check`)

With only the general SG-25 core imported, the plane-wave null-conjugacy application declared in
`Geometry.C2NullCtlPW` must not be visible.  This is a **compile** control; the mathematical
negative controls are `negativeUncorrectedPW` and `negativeFlatNullNoConnection`.
-/

-- expected error: unknown identifier
#check @SingularityLab.Geometry.controlPWNullConjugate
