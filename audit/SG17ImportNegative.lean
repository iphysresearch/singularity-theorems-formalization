import SingularityLab.Geometry.C2Curvature
import SingularityLab.Geometry.C2Geodesic

/-!
# SG-17 import negative control (expected to FAIL at its only `#check`)

With only the core `C²` modules imported, the one-way bridge declared in `Geometry.C2Bridge`
(which needs the frozen smooth `Curve`/`Curvature`) must not be visible.  This is a **compile**
control; the mathematical negative controls are the proved statements of `C2Example`.
-/

-- expected error: unknown identifier
#check @SingularityLab.Geometry.LorentzMetric.isGeodesic_toC2_iff
