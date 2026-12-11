import SingularityLab.Geometry.C2FutureChainDevelopment
import SingularityLab.Geometry.C2CausalCoreHelpers

/-!
The actual SG30 competitor excludes a two-sided vertex maximum on a genuine
maximal causal geodesic. The vertices need only be coinitial/cofinal in the
actual maximal affine domain. No affine completeness is assumed.
-/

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
variable {S : LorentzSpacetimeC2 E X}

/-- All-causal conjugacy is incompatible with actual coinitial/cofinal vertices
having no strictly longer original PW timelike competitor. This intermediate
consumer's vertex condition is supplied by the constructed near-maximal chains. -/
theorem C2AllCausalGeodesicsConjugate.no_twoSided_vertex_maximum
    (hconj : S.C2AllCausalGeodesicsConjugate) {G : ℝ → X} {D : Set ℝ}
    (hG : S.IsMaximalSpacetimeGeodesic G D)
    (hC : ∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t))
    (sP sF : ℕ → ℝ) (hP : ∀ i, sP i ∈ D) (hF : ∀ j, sF j ∈ D)
    (hcoin : ∀ τ ∈ D, ∃ i, sP i < τ) (hcof : ∀ τ ∈ D, ∃ j, τ < sF j)
    (hno : ∀ i j, ¬ S.C2TL (G (sP i)) (G (sF j))
      (S.properTimeC2 G (sP i) (sF j))) : False := by
  obtain ⟨t₀, ht₀, t₁, ht₁, ht01, hcj⟩ := hconj G D hG hC
  obtain ⟨i, hi⟩ := hcoin t₀ ht₀
  obtain ⟨j, hj⟩ := hcof t₁ ht₁
  have hij : sP i < sF j := hi.trans (ht01.trans hj)
  have hsub : Icc (sP i) (sF j) ⊆ D := hG.1.2.1.Icc_subset (hP i) (hF j)
  have hcc := c2_ccPiece_geodesic hG.1 hij hsub
    (fun t ht => hC t (hsub ht))
  obtain ⟨d, hd, _, hda, hdb, _, hlen⟩ :=
    causalConjugateLongerIn S univ isOpen_univ G D (sP i) (sF j) t₀ t₁
      hG.1 hsub hcc hi.le hj hcj (fun _ _ => mem_univ _)
  exact hno i j ⟨d, sP i, sF j, hd, hda, hdb, hlen⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
