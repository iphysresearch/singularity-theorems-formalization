import SingularityLab.Geometry.PrincipalPressure

/-!
# SG-15 single-module import negative control (expected to FAIL at its only `#check`)

With only `Geometry.PrincipalPressure` imported, the Hawking–Penrose application declared in
`Geometry.EnergyDictionary` must not be visible.  This is a **compile** control; the mathematical
negative controls are the proved statements of `EnergyControls`.
-/

-- expected error: unknown identifier
#check @SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterSEC
