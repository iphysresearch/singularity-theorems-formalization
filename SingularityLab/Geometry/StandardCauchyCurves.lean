-- Promoted D2 production candidate; actual validation is recorded in scoped receipts.
import SingularityLab.Geometry.FutureTrappedCurve

set_option autoImplicit false
namespace SingularityLab.Geometry.LorentzSpacetime
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E=4)]

/-- Actual finite piecewise C¹ curves on EVERY compact subinterval of D,
with no past or future endpoint in X. The actual open interval D is retained;
it may be bounded. atTop/atBot are on the ordered SUBTYPE D. -/
def IsInextendiblePWCurveOn (K : X → E → Prop) (γ : ℝ → X) (D : Set ℝ) : Prop :=
  IsOpen D ∧ IsPreconnected D ∧ D.Nonempty ∧
    (∀ a∈D,∀ b∈D,a<b → PW (IsPiece K) γ a b) ∧
    (¬ ∃ x : X,Tendsto (fun t : D => γ (t:ℝ)) atBot (𝓝 x)) ∧
    (¬ ∃ x : X,Tendsto (fun t : D => γ (t:ℝ)) atTop (𝓝 x))

def CauchyForInextendibleTimelike (S : LorentzSpacetime E X) (Sigma : Set X) : Prop :=
  ∀ (γ : ℝ → X) (D : Set ℝ),IsInextendiblePWCurveOn S.TCone γ D →
    ∃! t : ℝ,t∈D ∧ γ t∈Sigma

/-- The stronger all-causal exactly-once convention also implies the timelike
condition used in the compact-section argument. No equivalence is asserted. -/
def CauchyForInextendibleCausal (S : LorentzSpacetime E X) (Sigma : Set X) : Prop :=
  ∀ (γ : ℝ → X) (D : Set ℝ),IsInextendiblePWCurveOn S.CCone γ D →
    ∃! t : ℝ,t∈D ∧ γ t∈Sigma

theorem cauchyForInextendibleCausal_timelike (S : LorentzSpacetime E X) {Sigma : Set X}
    (h : S.CauchyForInextendibleCausal Sigma) : S.CauchyForInextendibleTimelike Sigma := by
  intro γ D hγ
  apply h γ D
  refine ⟨hγ.1,hγ.2.1,hγ.2.2.1,?_,hγ.2.2.2.2⟩
  intro a ha b hb hab
  exact PW.mono (fun σ l r hσ => hσ.mono (fun x v hv => hv.cCone S))
    (hγ.2.2.2.1 a ha b hb hab)

end SingularityLab.Geometry.LorentzSpacetime
