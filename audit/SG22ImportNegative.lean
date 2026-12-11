import SingularityLab.Geometry.C2CompactJacobi

/-!
# SG-22 import negative control (expected to FAIL at its only `#check`)

With only the general SG-22 core imported, the two-chart compact-segment control declared in
`Geometry.C2CompactCtl` must not be visible.  This is a **compile** control; the mathematical
negative controls are `TwoChart.negative_chartBoundary` and `HalfSpace.negative_halfspace`.
-/

-- expected error: unknown identifier
#check @SingularityLab.Geometry.TwoChart.control_compactT
