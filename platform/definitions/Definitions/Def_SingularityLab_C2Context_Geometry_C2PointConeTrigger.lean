import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_C2PointConeArea
import Definitions.Def_SingularityLab_C2Context_Geometry_C2HP1970Statement



set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open ContinuousLinearMap Filter Topology Set MatrixODE SG31Spec
open scoped Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable (S : LorentzSpacetimeC2 E X)

/-- Actual area changes from diverging to reconverging BEFORE its first caustic.
Every term is read from the actual cone's angular initial-value family. -/
def C2PointConeAreaReconvergingWith (p : X) (k l₀ : E) (f₀ : Fin 2 → E) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a < b ∧ b ∈ S.maxDom p k 0 ∧
    (∀ s : ℝ, 0 < s → s ≤ b → s ∈ S.maxDom p k 0 ∧ 0 < S.c2PointConeArea p k l₀ f₀ s) ∧
    0 < S.c2PointConeTheta p k l₀ f₀ a ∧ S.c2PointConeTheta p k l₀ f₀ b < 0





variable {S} [Fact (Module.finrank ℝ E = 4)]
variable {p : X} {k l₀ : E} {f₀ : Fin 2 → E}


























end LorentzSpacetimeC2
end SingularityLab.Geometry
