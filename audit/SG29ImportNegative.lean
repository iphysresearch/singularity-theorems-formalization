import SingularityLab.Geometry.SG29MainRoot

/-!
# SG-29 import negative control (expected to FAIL at its only `#check`)

With only the general SG-29 core imported, the same-direction time-axis control declared in
`Geometry.SG29CtlSpec` (together with its proof module `SG29CtlTL`) must not be visible.  This is a
**compile** control; the mathematical negative controls are the §7.1 true-null-corner refutation and
the §7.2 nonlinear-parameter refutation of any affine geodesic domain.
-/

-- expected error: unknown identifier
#check @SingularityLab.Geometry.SG29Spec.ControlSHTLSplice
