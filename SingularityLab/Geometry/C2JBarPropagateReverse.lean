import SingularityLab.Geometry.C2TimeReverse
import SingularityLab.Geometry.C2JBarPropagate

/-! Actual backward propagation of JBar in the SAME spacetime,
derived from the constructed reversed time orientation and actual reversed maximal geodesic.
No reverse/continuation provider is accepted. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG40Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

theorem c2_jbar_propagate_null_back (hchr : S.C2IsChronological)
    {G : ℝ → X} {D : Set ℝ} (hG : S.IsMaximalSpacetimeGeodesic G D)
    (hC : ∀ r ∈ D, S.C2ConeAt (G r) (vel G r))
    (hnull : ∀ r ∈ D, S.gA G (vel G) (vel G) r = 0)
    {s t : ℝ} (hs : s ∈ D) (ht : t ∈ D) (hst : s < t)
    (hJ : (G t, G s) ∈ S.C2JBar) :
    ∃ δ > 0, s - δ ∈ D ∧ ∀ s' ∈ Icc (s - δ) s, (G t, G s') ∈ S.C2JBar := by
  have hrevC : ∀ r ∈ (fun u : ℝ => -u) ⁻¹' D,
      (revC2 S).C2ConeAt ((fun u => G (-u)) r) (vel (fun u => G (-u)) r) :=
    fun r hr => revC2_cone_vel (hC (-r) hr)
  have hrevN : ∀ r ∈ (fun u : ℝ => -u) ⁻¹' D,
      (revC2 S).gA (fun u => G (-u)) (vel (fun u => G (-u)))
        (vel (fun u => G (-u))) r = 0 := fun r hr => revC2_null_vel (hnull (-r) hr)
  have htR : -t ∈ (fun u : ℝ => -u) ⁻¹' D := by simpa only [mem_preimage, neg_neg] using ht
  have hsR : -s ∈ (fun u : ℝ => -u) ⁻¹' D := by simpa only [mem_preimage, neg_neg] using hs
  have hJR : ((fun u => G (-u)) (-s), (fun u => G (-u)) (-t)) ∈ (revC2 S).C2JBar := by
    simp only [neg_neg]
    exact revC2_jbar.mpr hJ
  obtain ⟨δ, hδ, hδD, hprop⟩ := c2_jbar_propagate_null (revC2_isChronological.mpr hchr)
    hG.reverse_c2 hrevC hrevN htR hsR (by linarith) hJR
  refine ⟨δ, hδ, ?_, ?_⟩
  · change -(-s + δ) ∈ D at hδD
    simpa only [neg_add_rev, neg_neg, sub_eq_add_neg, add_comm] using hδD
  · intro s' hs'
    have hh := hprop (-s') ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
    have hh' : (G s', G t) ∈ (revC2 S).C2JBar := by simpa only [neg_neg] using hh
    exact revC2_jbar.mp hh'

end LorentzSpacetimeC2
end SingularityLab.Geometry
