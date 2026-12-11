import SingularityLab.MatrixODE.PlateauBudget

/-!
# SG-08 single-module import negative control (expected to FAIL at line 11)

With only `MatrixODE.PlateauBudget` imported, the geometry-level surface budget must not be
visible.
-/

-- expected error: unknown identifier
#check @SingularityLab.Geometry.LorentzSpacetime.TrappedSurfaceFiniteBudget
