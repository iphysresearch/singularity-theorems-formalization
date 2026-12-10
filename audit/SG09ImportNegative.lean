import SingularityLab.Geometry.PointSourceBudgetAlong

/-!
# SG-09 single-module import negative control (expected to FAIL at line 9)

With only `Geometry.PointSourceBudgetAlong` imported, the unified three-branch trapping predicate
must not be visible.
-/

-- expected error: unknown identifier
#check @SingularityLab.Geometry.LorentzSpacetime.HPFiniteBudgetTrappingCondition
