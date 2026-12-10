import SingularityLab.Geometry.C2AlongMain

/-!
# SG-20 import negative control (expected to FAIL at its only `#check`)

With only the general SG-20 core imported, the one-way smooth bridge declared in
`Geometry.C2AlongBridge` must not be visible.  This is a **compile** control; the mathematical
negative controls are `TwoChart.negative_trace` and `TwoChart.negative_velocity`.
-/

-- expected error: unknown identifier
#check @SingularityLab.Geometry.LorentzSpacetime.toC2_alongBridge
