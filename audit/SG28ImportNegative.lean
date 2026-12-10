import SingularityLab.Geometry.SG28Root

/-!
# SG-28 import negative control (expected to FAIL at its only `#check`)

With only the general SG-28 core imported, the SH null corner control declared in
`Geometry.SG28CtlSpec` (together with its proof module `SG28CtlHalf`) must not be visible.  This is
a **compile** control; the mathematical negative controls are the proportional-equality statements
of `ControlSHProportionalEquality`.
-/

-- expected error: unknown identifier
#check @SingularityLab.Geometry.SG28Spec.ControlSHNullCorner
