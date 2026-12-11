import SingularityLab.Geometry.C2CausalMain

/-!
# SG-27 import negative control (expected to FAIL at its only `#check`)

With only the general SG-27 core imported, the half-space corner-competitor control declared in
`Geometry.C2CausalCtlHalf` must not be visible.  This is a **compile** control; the mathematical
negative controls are the null/spacelike/past boundary statements of `controlHalfBoundary`.
-/

-- expected error: unknown identifier
#check @SingularityLab.Geometry.HalfSpace.controlHalfCorner
