import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_C2HPDefs



set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable (S : LorentzSpacetimeC2 E X)

/-- GENUINE C-infinity regularity at EVERY closed-segment point, including both
endpoints, and EVERYWHERE strictly timelike future velocity. No zero-speed
reparameterization can satisfy the strict actual norm condition. -/
def C2SmoothTLPiece (σ : ℝ → X) (a b : ℝ) : Prop :=
  a < b ∧ ∀ t ∈ Icc a b, ContinuousAt σ t ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (fun r => chartAt E (σ t) (σ r)) t ∧
    S.gA σ (vel σ) (vel σ) t < 0 ∧ S.IsFutureVecC2 (σ t) (vel σ t)





/-- Primary HP p533 footnote, with endpoint neighborhoods (equivalently open
endpoint neighborhoods) and an open set containing the WHOLE subcurve image.
This stores only actual smooth timelike approximants, no endpoint-causal field. -/
def C2HPTimelikeApproxOn (c : ℝ → X) (I : Set ℝ) : Prop :=
  ∀ u v : ℝ, u < v → Icc u v ⊆ I → ∀ A B G : Set X,
    A ∈ 𝓝 (c u) → B ∈ 𝓝 (c v) → IsOpen G →
    (∀ t ∈ Icc u v, c t ∈ G) →
    ∃ (σ : ℝ → X) (a b : ℝ), S.C2SmoothTLPiece σ a b ∧
      σ a ∈ A ∧ σ b ∈ B ∧ ∀ t ∈ Icc a b, σ t ∈ G

/-- Actual primary-paper neighborhood version on a connected closed parameter
portion. Degenerate singleton portions are allowed; their endpoint relation
will be reflexive. Infinite closed portions are tested on EVERY compact subinterval. -/
def C2HPCausalCurveOn (c : ℝ → X) (I : Set ℝ) : Prop :=
  IsClosed I ∧ IsPreconnected I ∧ I.Nonempty ∧ ContinuousOn c I ∧
    S.C2HPTimelikeApproxOn c I

variable {S}



variable (S)



variable {S}













end LorentzSpacetimeC2
end SingularityLab.Geometry
