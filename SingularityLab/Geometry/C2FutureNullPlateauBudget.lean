import SingularityLab.Geometry.C2WholeLineScalarBridge
import SingularityLab.MatrixODE.PlateauBudget

/-! Actual future-null finite curvature budget, all complete test lines and every start; implied by the frozen scalar baseline. -/

set_option autoImplicit false
namespace SingularityLab.Geometry
open Set MatrixODE P07PlusSpec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E = 4)]

namespace LorentzSpacetimeC2
/-- ALL actual complete future NL, ALL starts and ALL strictly negative contractions.
Only actual finite curvature integrals occur; no Jacobi/focal/core/endpoint field. -/
def C2FutureNullPlateauBudget (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ γ : ℝ → X, S.IsSpacetimeGeodesic γ univ →
    (∀ t, S.C2ConeAt (γ t) (vel γ t)) →
    (∀ t, S.gA γ (vel γ) (vel γ) t = 0) →
    ∀ a θ₀ : ℝ, θ₀ < 0 → PlateauFocusingBudget 2 (S.ricA γ) a θ₀

theorem c2_futureNullPlateauBudget_of_halfAverage (S : LorentzSpacetimeC2 E X)
    (h : S.C2NullHalfLinePlateauAverage) : S.C2FutureNullPlateauBudget :=
  fun γ hG hC hnull a _ hθ => (h γ hG hC hnull).1.plateauFocusingBudget (d := 2) a hθ
end LorentzSpacetimeC2

namespace LorentzSpacetime
variable (S : LorentzSpacetime E X)
theorem newFixed_toC2_futureNullPlateauBudget (h : NewFixed S) :
    S.toC2.C2FutureNullPlateauBudget :=
  S.toC2.c2_futureNullPlateauBudget_of_halfAverage (S.newFixed_toC2_scalarAverageInputs h).2

theorem oldFixed_toC2_futureNullPlateauBudget (h : OldFixed S) :
    S.toC2.C2FutureNullPlateauBudget :=
  S.newFixed_toC2_futureNullPlateauBudget (p07Plus_old_to_new S h)
end LorentzSpacetime
end SingularityLab.Geometry
