import SingularityLab.Geometry.CosmicFlrwRigidity

/-!
# SG-14 single-module import negative control (expected to FAIL at its only `#check`)

With only `Geometry.CosmicFlrwRigidity` imported, the `a = exp` control declared in
`Geometry.CosmicFlrwControls` must not be visible.  This is a **compile** control; the
mathematical negative control is `CosmicFlrw.exp_not_TPA` (a proved Lean statement).
-/

-- expected error: unknown identifier
#check @SingularityLab.Geometry.CosmicFlrw.exp_not_TPA
