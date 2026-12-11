import SingularityLab.Geometry.C2NullRadialRigidity
import SingularityLab.Geometry.C2PastGenerator

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set SG27Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- Construct the actual local data, then use boundary achronality to apply the
-- new rigidity theorem to original C¹ causal pieces in the boundary.
example (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) {p : X} (hp : p ∈ e.source)
    (A : Set X) :
    ∃ (ρ κ ro ri : ℝ) (Φ : E → E → E), LocalComparisonAt S e he p ρ κ ro ri Φ ∧
      ∀ (c : ℝ → X) (a b : ℝ), S.CCPiece c a b →
        (∀ s ∈ Icc a b, c s ∈ chartBallSet e (e p) ro) →
        c a ∈ chartBallSet e (e p) ri → c b ∈ chartBallSet e (e p) ri →
        c a ∈ frontier (S.C2IFut A) → c b ∈ frontier (S.C2IFut A) →
        ∀ t ∈ Ioo a b, S.gA c (vel c) (vel c) t = 0 ∧
          ∃ k : ℝ, 0 < k ∧
            HasDerivAt (fun s => logVec e Φ (c a) (c s))
              (k • logVec e Φ (c a) (c t)) t ∧
            deriv (fun s => e (c s)) t = k •
              fderiv ℝ (S.expRead e (e (c a))) (logVec e Φ (c a) (c t))
                (logVec e Φ (c a) (c t)) := by
  obtain ⟨ρ, κ, ro, ri, Φ, hcmp, hrig⟩ :=
    LorentzSpacetimeC2.exists_c2_null_radial_rigidity S e he hp
  exact ⟨ρ, κ, ro, ri, Φ, hcmp, fun c a b hc hcR haU hbU hfa hfb t ht =>
    hrig c a b hc hcR haU hbU
      (LorentzSpacetimeC2.not_c2Chron_of_mem_frontier hfa hfb) t ht⟩

-- The full original PW segment, including every intermediate point and corner,
-- has null log when its endpoints belong to the actual future boundary.
example {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {p : X}
    {ρ κ ro ri : ℝ} {Φ : E → E → E}
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {c : ℝ → X} {a b : ℝ} (hc : S.IsPWFutureCausalC2 c a b)
    (hcR : ∀ t ∈ Icc a b, c t ∈ chartBallSet e (e p) ro)
    (haU : c a ∈ chartBallSet e (e p) ri) (hbU : c b ∈ chartBallSet e (e p) ri)
    {A : Set X} (hfa : c a ∈ frontier (S.C2IFut A))
    (hfb : c b ∈ frontier (S.C2IFut A)) :
    ∀ t ∈ Icc a b, S.logQ e he Φ (c a) (c t) = 0 :=
  LorentzSpacetimeC2.logQ_eq_zero_of_c2_nonchron hcmp hc hcR haU hbU
    (LorentzSpacetimeC2.not_c2Chron_of_mem_frontier hfa hfb)

#print axioms LorentzSpacetimeC2.logQ_eq_zero_of_c2_nonchron
#print axioms LorentzSpacetimeC2.c2_piece_null_radial_rigidity
#print axioms LorentzSpacetimeC2.exists_c2_null_radial_rigidity
end SingularityLab.Geometry
