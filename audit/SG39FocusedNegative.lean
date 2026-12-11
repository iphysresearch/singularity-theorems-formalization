import SingularityLab.Geometry.SG39Main

set_option autoImplicit false

namespace SingularityLab.Geometry

open SG32Spec SG39Spec Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

-- Omit the correction's derivative hypothesis in the first G33 branch.
-- The coefficient theorem must not manufacture the missing correction datum.
example (S : LorentzSpacetimeC2 E X) : CorrectionCoefficient S := by
  constructor
  · intro c c' γ I t e he N ν L μ hgeo ht hbase hsource hdiff hc cvel hN hNvel hN0 hν hL hderiv
    exact (correctionCoefficient S).1 c c' γ I t e he N ν L μ hgeo ht hbase hsource hdiff hc cvel hN hNvel hN0 hν hL
  · exact (correctionCoefficient S).2

end SingularityLab.Geometry
