import SingularityLab.Geometry.SG37Main

set_option autoImplicit false

namespace SingularityLab.Geometry

open SG32Spec SG37Spec Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

-- Omit the final negative start-time-pairing premise from G26.  The
-- production theorem must not synthesize this missing orientation input.
example (S : LorentzSpacetimeC2 E X) : ChordUniformCriterion S := by
  intro d σ ell u₀ w b hb hσ hend hbase hnull hfirst hsecond hfut
  exact chordUniformCriterion S d σ ell u₀ w b hb hσ hend hbase hnull hfirst hsecond

end SingularityLab.Geometry
