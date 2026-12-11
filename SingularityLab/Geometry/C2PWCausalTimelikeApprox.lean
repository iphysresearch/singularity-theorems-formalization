import SingularityLab.Geometry.C2PushUpIn

/-!
Every original finite-PW causal curve has a true
finite-PW TIMELIKE approximant in ANY open neighborhood of its WHOLE image,
with endpoints in ANY prescribed endpoint neighborhoods. One endpoint is
perturbed to its real local past; the actual relative push-up theorem then
keeps the WHOLE connector in G. No stronger curve-class input is assumed.
The later C-infinity smoother must still be actually applied to this witness;
this module alone does NOT identify PW trajectories with HP smooth curves.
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

/-- Arbitrary whole-image open G, not merely one preselected normal chart. -/
theorem IsPWFutureCausalC2.exists_pwTimelike_approx_in {c : ℝ → X} {a b : ℝ}
    (hc : S.IsPWFutureCausalC2 c a b) {A B G : Set X}
    (hA : A ∈ 𝓝 (c a)) (hB : B ∈ 𝓝 (c b)) (hG : IsOpen G)
    (him : ∀ t ∈ Icc a b, c t ∈ G) :
    ∃ (σ : ℝ → X) (u v : ℝ), S.IsPWFutureTimelikeC2 σ u v ∧
      σ u ∈ A ∧ σ v ∈ B ∧ ∀ t ∈ Icc u v, σ t ∈ G := by
  have hab : a < b := hc.lt (fun _ _ _ h => h.1)
  have haG : c a ∈ G := him a ⟨le_rfl, hab.le⟩
  obtain ⟨x, hxA, hxc⟩ := c2_exists_past_chronIn_near (S := S) hG haG hA
  have hcaus : S.CausIn G (c a) (c b) := Or.inr ⟨c, a, b, hc, rfl, rfl, him⟩
  obtain ⟨σ, u, v, hσ, hσu, hσv, himσ⟩ := hxc.trans_causIn_open hG hcaus
  refine ⟨σ, u, v, hσ, ?_, ?_, himσ⟩
  · rw [hσu]
    exact hxA
  · rw [hσv]
    exact mem_of_mem_nhds hB

/-- Every compact subsegment, still in the ORIGINAL curve's actual parameter,
gets the primary footnote's desired approximation after the true smoother is
applied. This theorem supplies the entire raw PW timelike witness now. -/
theorem IsPWFutureCausalC2.subsegment_pwTimelike_approx {c : ℝ → X} {a b : ℝ}
    (hc : S.IsPWFutureCausalC2 c a b) {u v : ℝ}
    (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b) {A B G : Set X}
    (hA : A ∈ 𝓝 (c u)) (hB : B ∈ 𝓝 (c v)) (hG : IsOpen G)
    (him : ∀ t ∈ Icc u v, c t ∈ G) :
    ∃ (σ : ℝ → X) (r s : ℝ), S.IsPWFutureTimelikeC2 σ r s ∧
      σ r ∈ A ∧ σ s ∈ B ∧ ∀ t ∈ Icc r s, σ t ∈ G :=
  (hc.restrict hau huv hvb).exists_pwTimelike_approx_in hA hB hG him

end LorentzSpacetimeC2
end SingularityLab.Geometry
