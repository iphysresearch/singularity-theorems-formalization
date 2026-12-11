import SingularityLab.Geometry.C2PhaseMain

/-!
# SG-21 import negative control (expected to FAIL at its only `#check`)

With only the general SG-21 core imported, the two-chart velocity control declared in
`Geometry.C2TwoChartFlowVel` must not be visible.  This is a **compile** control; the mathematical
negative controls are `TwoChart.negative_spray` and `TwoChart.negative_linear`.
-/

-- expected error: unknown identifier
#check @SingularityLab.Geometry.TwoChart.control_velocity
