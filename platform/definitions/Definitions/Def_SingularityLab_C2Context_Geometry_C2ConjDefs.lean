import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_C2RadialDefs




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]







namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- **Point-point conjugacy along an actual `C²` geodesic** (same content as the smooth
`LorentzSpacetime.IsConjugateAlong`). -/
def IsConjugateAlong (γ : ℝ → X) (I : Set ℝ) (a b : ℝ) : Prop :=
  S.IsSpacetimeGeodesic γ I ∧ a ∈ I ∧ b ∈ I ∧ a < b ∧
    ∃ J : ℝ → E, S.IsJacobiAlong γ J I ∧ J a = 0 ∧ S.covDA γ J a ≠ 0 ∧ J b = 0



end LorentzSpacetimeC2

end SingularityLab.Geometry
