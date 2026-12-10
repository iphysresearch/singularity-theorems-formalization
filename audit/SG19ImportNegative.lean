import SingularityLab.Geometry.C2Spacetime

/-!
# SG-19 import negative control (expected to FAIL at its only `#check`)

With only the general SG-19 core imported, the one-way smooth bridge declared in
`Geometry.C2SpacetimeBridgeDefs` must not be visible.  This is a **compile** control; the
mathematical negative control is `TwoChart.control_chartBoundary`.
-/

-- expected error: unknown identifier
#check @SingularityLab.Geometry.LorentzSpacetime.toC2
