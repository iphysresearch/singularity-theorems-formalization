import SingularityLab.Geometry.C2Chart

/-!
# SG-18 import negative control (expected to FAIL at its only `#check`)

With only the core covariance layer imported, the one-way smooth bridge declared in
`Geometry.C2ChartBridge` (which needs the frozen smooth `ChartChange`) must not be visible.
This is a **compile** control; the mathematical negative controls are the proved statements of
`C3ShearFlat` / `C3ShearStrict`.
-/

-- expected error: unknown identifier
#check @SingularityLab.Geometry.LorentzMetric.ChartMap.toC3
