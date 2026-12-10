import SingularityLab.Geometry.FlrwCausal

/-!
# SG-13 single-module import negative control (expected to FAIL at its only `#check`)

With only `Geometry.FlrwCausal` imported, the trapped-surface result declared in
`Geometry.FlrwTrapped` must not be visible.  This is a **compile** control; the mathematical
negative control is `Flrw.not_isClosedTrappedSurface_quarter` (a proved Lean statement).
-/

-- expected error: unknown identifier
#check @SingularityLab.Geometry.Flrw.hpTrappingCondition
