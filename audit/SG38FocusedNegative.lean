import SingularityLab.Geometry.SG38Main

set_option autoImplicit false

namespace SingularityLab.Geometry

open SG32Spec SG38Spec Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

-- Omit the fixed-endpoint equality at `b` from G30.  The production
-- criterion must not invent the missing endpoint compatibility premise.
example (S : LorentzSpacetimeC2 E X) : NormalFamilyCriterion S := by
  intro d σ ell u₀ w b c hb hσ hfuture hdom hbase hstart hend hchart hfirst hsecond
  exact normalFamilyCriterion S d σ ell u₀ w b c hb hσ hfuture hdom hbase hstart hchart hfirst hsecond

end SingularityLab.Geometry
