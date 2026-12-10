import SingularityLab.Geometry.C2NullRadialImage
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

-- Obtain the actual local data internally, use frontier achronality, and
-- consume the exact original-curve image plus the actual null-geodesic result.
example (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) {p : X} (hp : p ∈ e.source)
    (A : Set X) :
    ∃ (ρ κ ro ri : ℝ) (Φ : E → E → E), LocalComparisonAt S e he p ρ κ ro ri Φ ∧
      ∀ (c : ℝ → X) (a b : ℝ), S.CCPiece c a b →
        (∀ s ∈ Icc a b, c s ∈ chartBallSet e (e p) ro) →
        c a ∈ chartBallSet e (e p) ri → c b ∈ chartBallSet e (e p) ri →
        c a ∈ frontier (S.C2IFut A) → c b ∈ frontier (S.C2IFut A) →
        c '' Icc a b = S.radialC e Φ (c a) (c b) '' Icc (0 : ℝ) 1 ∧
          S.IsSpacetimeGeodesic (S.radialC e Φ (c a) (c b)) (Ioo (-κ) (1 + κ)) ∧
          S.CCPiece (S.radialC e Φ (c a) (c b)) 0 1 ∧
          (∀ s ∈ Icc (0 : ℝ) 1, S.gA (S.radialC e Φ (c a) (c b))
            (vel (S.radialC e Φ (c a) (c b))) (vel (S.radialC e Φ (c a) (c b))) s = 0) := by
  obtain ⟨ρ, κ, ro, ri, Φ, hcmp⟩ := LorentzSpacetimeC2.localComparisonAt_exists S e he hp
  refine ⟨ρ, κ, ro, ri, Φ, hcmp, ?_⟩
  intro c a b hc hcR haU hbU hfa hfb
  have hnot := LorentzSpacetimeC2.not_c2Chron_of_mem_frontier hfa hfb
  obtain ⟨θ, hcont, hstrict, h0, h1, hgraph, hgeo, hcc, hnull⟩ :=
    LorentzSpacetimeC2.c2_piece_null_radial_param hcmp hc hcR haU hbU hnot
  exact ⟨LorentzSpacetimeC2.c2_piece_null_radial_image hcmp hc hcR haU hbU hnot,
    hgeo, hcc, hnull⟩

#print axioms LorentzSpacetimeC2.c2_piece_null_radial_param
#print axioms LorentzSpacetimeC2.c2_piece_null_radial_image
end SingularityLab.Geometry
