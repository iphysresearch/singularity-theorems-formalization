import SingularityLab.MatrixODE.AverageIntegralLimit

/-!
# SG-16 single-module import negative control (expected to FAIL at its only `#check`)

With only `MatrixODE.AverageIntegralLimit` imported, the space-time `New` dictionary declared in
`Geometry.AverageIntegralBridge` must not be visible.  This is a **compile** control; the
mathematical negative controls are the proved statements of `PlaneWaveIntegral`.
-/

-- expected error: unknown identifier
#check @SingularityLab.Geometry.LorentzSpacetime.new_iff_ricci_integrals
