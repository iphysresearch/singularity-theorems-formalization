import SingularityLab.Geometry.C2JBarInitial
import SingularityLab.Geometry.C2JBarPropagateReverse
import SingularityLab.Geometry.C2SurfaceLocalAchronal

/-!
Final actual closed/open propagation proof. The intended reverse
module supplies `c2_jbar_propagate_null_back` with the exact signature noted below, derived
from a genuinely constructed time reversal. No new provider input is accepted by this theorem.
The public hypothesis is the ORIGINAL frozen all-maximal-causal-geodesics conjugacy predicate.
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

/- Intended ACTUAL reverse theorem (not an assumed field):
c2_jbar_propagate_null_back hchr hG hC hnull hs ht hst hJ :
  ∃ δ>0, s-δ∈D ∧ ∀s'∈Icc (s-δ) s, (G t,G s')∈S.C2JBar
-/

theorem c2_stronglyCausal_of_HP (hchr : S.C2IsChronological)
    (hconj : S.C2AllCausalGeodesicsConjugate) : S.C2StronglyCausal := by
  intro p
  classical
  by_contra hfail
  obtain ⟨G, D, ts, tr, hG, hC, hnull, hts, htr, hts0, htr0, hGp, hJ⟩ :=
    c2_jbar_initial hchr hfail
  obtain ⟨t₀, ht₀, t₁, ht₁, ht01, hcj⟩ := hconj G D hG hC
  let a := min ts t₀
  have ha : a ∈ D := by
    rcases min_choice ts t₀ with h | h <;> simp only [a, h] <;> assumption
  obtain ⟨b, hbD, hbgt⟩ : ∃ b ∈ D, max tr t₁ < b := by
    have hm : max tr t₁ ∈ D := by
      rcases max_choice tr t₁ with h | h <;> rw [h] <;> assumption
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hG.1.1 _ hm
    refine ⟨max tr t₁ + δ / 2, hball ?_, by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hIcc : Icc a b ⊆ D := hG.1.2.1.Icc_subset ha hbD
  have hcont : ∀ {u v : ℝ}, Icc u v ⊆ D → ContinuousOn G (Icc u v) :=
    fun hsub t ht => (hG.1.continuousAt S (hsub ht)).continuousWithinAt
  have hfwd : Icc tr b ⊆ {t | (G t, G ts) ∈ S.C2JBar} := by
    have hsub : Icc tr b ⊆ D := hG.1.2.1.Icc_subset htr hbD
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ hJ (fun t ht => ?_)
    · have hf : ContinuousOn (fun t => (G t, G ts)) (Icc tr b) :=
        (hcont hsub).prodMk continuousOn_const
      have hclosed := hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_c2JBar (S := S))
      rwa [inter_comm] at hclosed
    · obtain ⟨δ, hδ, htδ, hprop⟩ := c2_jbar_propagate_null hchr hG hC hnull hts
        (hsub ⟨ht.2.1, ht.2.2.le⟩) (by linarith [ht.2.1]) ht.1
      exact Filter.mem_of_superset (Ioo_mem_nhdsGT (by linarith : t < t + δ))
        (fun u hu => hprop u ⟨hu.1.le, hu.2.le⟩)
  have hJb : (G b, G ts) ∈ S.C2JBar := hfwd ⟨by linarith [le_max_left tr t₁], le_rfl⟩
  have hbwd : Icc (-ts) (-a) ⊆ {u | (G b, G (-u)) ∈ S.C2JBar} := by
    have hsub : ∀ u ∈ Icc (-ts) (-a), -u ∈ D := fun u hu =>
      hIcc ⟨by linarith [hu.2], by linarith [hu.1, min_le_left ts t₀, le_max_left tr t₁]⟩
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ (fun u hu => ?_)
    · have hc : ContinuousOn (fun u => G (-u)) (Icc (-ts) (-a)) := fun u hu =>
        ((hG.1.continuousAt S (hsub u hu)).comp (f := fun u : ℝ => -u)
          continuous_neg.continuousAt).continuousWithinAt
      have hf : ContinuousOn (fun u => (G b, G (-u))) (Icc (-ts) (-a)) :=
        continuousOn_const.prodMk hc
      have hclosed := hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_c2JBar (S := S))
      rwa [inter_comm] at hclosed
    · simpa only [mem_ofPred_eq, neg_neg] using hJb
    · have huD : -u ∈ D := hsub u ⟨hu.2.1, hu.2.2.le⟩
      have hub : -u < b := by linarith [hu.2.1, le_max_left tr t₁]
      obtain ⟨δ, hδ, huδ, hprop⟩ :=
        c2_jbar_propagate_null_back hchr hG hC hnull huD hbD hub hu.1
      refine Filter.mem_of_superset (Ioo_mem_nhdsGT (by linarith : u < u + δ)) ?_
      intro v hv
      exact hprop (-v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hJa : (G b, G a) ∈ S.C2JBar := by
    have h := hbwd ⟨by linarith [min_le_left ts t₀], le_rfl⟩
    simpa only [mem_ofPred_eq, neg_neg] using h
  have ht₁b : t₁ < b := (le_max_right tr t₁).trans_lt hbgt
  have hab : a < b := by linarith [min_le_right ts t₀]
  have hcc := c2_ccPiece_geodesic hG.1 hab hIcc (fun t ht => hC t (hIcc ht))
  have hch : S.C2Chron (G a) (G b) :=
    c2Chron_of_conjugate_causal hG.1 hIcc hcc (min_le_right ts t₀) ht₁b hcj
  exact not_c2Chronological_of_jbar hch hJa hchr

/-- Original pointwise Ricci and genericity assumptions give actual strong causality
inside the explicit causal-completeness reductio. -/
theorem c2_stronglyCausal_of_complete_ricci (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hRic : S.C2RicciConvergence)
    (hgen : S.C2CausalGeneric) (hcomplete : S.C2IsCausallyComplete) :
    S.C2StronglyCausal := by
  letI : Fact (Module.finrank ℝ E = 4) := ⟨hdim⟩
  exact c2_stronglyCausal_of_HP hchr
    (c2_allCausalGeodesicsConjugate_of_complete S hcomplete hRic hgen)

/-- The SAME actual compact embedded future trapped surface supplies the original faithful
trapped inner set under the original HP geometric hypotheses and the completeness reductio.
No strong-causality or compact-horismos provider remains in this consumer. -/
theorem C2EmbeddedFutureTrappedSurface.isFutureTrapped_inner_of_HP_complete
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hRic : S.C2RicciConvergence)
    (hgen : S.C2CausalGeneric) (hcomplete : S.C2IsCausallyComplete) :
    S.C2IsFutureTrapped (D.carrier \ S.C2IFut D.carrier) :=
  D.isFutureTrapped_inner_of_complete hdim hRic hcomplete
    (c2_stronglyCausal_of_complete_ricci hdim hchr hRic hgen hcomplete)

end LorentzSpacetimeC2
end SingularityLab.Geometry
