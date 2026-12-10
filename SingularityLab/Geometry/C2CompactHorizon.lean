import SingularityLab.Geometry.C2HorizonRelations
import SingularityLab.Geometry.C2HorismosInnerRelations
import SingularityLab.Geometry.C2JBarInitial

/-!
A compact actual C² future horizon is empty.
The proof uses only actual strong causality, closed achronal Z, the original PW
classes and the proved/drafted actual past-ray construction. It does not use
GH, Cauchy data, completeness, a supplied disconnection or a smooth geometry.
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
variable {S : LorentzSpacetimeC2 E X} {Z : Set X}

/-- Compactness of the actual future horizon contradicts actual strong causality
unless the horizon is empty. -/
theorem c2HPlus_eq_empty_of_isCompact (hsc : S.C2StronglyCausal) (hZc : IsClosed Z)
    (hZa : S.C2IsAchronal Z) (hH : IsCompact (S.C2HPlus (S.C2EFut Z))) :
    S.C2HPlus (S.C2EFut Z) = ∅ := by
  classical
  let A := S.C2EFut Z
  let D := S.C2DPlusT A
  let H := S.C2HPlus A
  by_contra hne
  obtain ⟨h₀, hh₀⟩ := nonempty_iff_ne_empty.2 hne
  have hU : ∀ x : X, ∃ U V : Set X,
      IsOpen U ∧ IsCompact (closure U) ∧ x ∈ U ∧ V ∈ 𝓝 x ∧ V ⊆ U ∧
      ∀ (c : ℝ → X) (a b : ℝ), S.IsPWFutureCausalC2 c a b →
        c a ∈ V → c b ∈ V → ∀ t ∈ Icc a b, c t ∈ U := by
    intro x
    obtain ⟨L⟩ := S.exists_c2LocalChart x
    have hr : 0 < L.ri / 2 := half_pos L.ri_pos
    have hrri : L.ri / 2 < L.ri := half_lt_self L.ri_pos
    obtain ⟨V, hV, hVU, hVc⟩ := hsc x _ (L.OB_mem_nhds hr)
    have hCB : IsCompact (L.CB (L.ri / 2)) :=
      C2ChartBall.isCompact_CB L.hcmp hrri
    refine ⟨L.OB (L.ri / 2), V, L.isOpen_OB _,
      hCB.of_isClosed_subset isClosed_closure
        (closure_minimal (C2ChartBall.OB_sub_CB _ _ _) hCB.isClosed),
      mem_of_mem_nhds (L.OB_mem_nhds hr), hV, hVU, ?_⟩
    intro c a b hc hca hcb
    exact hVc c a b ⟨(hc.lt (fun _ _ _ h => h.1)).le, hc⟩ hca hcb
  choose U V hUo hUc hxU hV hVU hVc using hU
  obtain ⟨F, hFH, hcov⟩ := hH.elim_nhds_subcover (fun x => interior (V x))
    (fun x _ => interior_mem_nhds.2 (hV x))
  let Good : X → X → Prop := fun q i =>
    i ∈ F ∧ q ∈ interior (V i) ∧ q ∈ S.C2IFut Z ∧ q ∉ D
  have hstep : ∀ q i, ∃ q' qn inx : X, Good q i →
      S.C2Chron q' q ∧ q' ∉ U i ∧ S.C2Chron qn q' ∧ Good qn inx := by
    intro q i
    by_cases hG : Good q i
    swap
    · exact ⟨q, q, i, fun h => absurd h hG⟩
    obtain ⟨hiF, hqV, hqI, hqD⟩ := hG
    obtain ⟨γ, hγ, hγ0, hγI⟩ := exists_c2_good_ray hsc hZc hqI hqD
    obtain ⟨t, ht, htU⟩ := hγ.1.causal.exists_not_mem hγ.2 hsc (hUc i) 0
    have htU' : γ t ∉ U i := fun h => htU (subset_closure h)
    have ht0 : t < 0 := lt_of_le_of_ne ht fun h => htU' (by
      rw [h, hγ0]
      exact hVU i (interior_subset hqV))
    have hq'D := not_mem_closure_c2DPlusT hγ hγI ht
    obtain ⟨z₀, hz₀, μ, α, β, hμ, hμα, hμβ, hμR⟩ := hγI t ht
    have hαβ : α < β := hμ.lt (fun _ _ _ h => h.1)
    have hμc := hμ.continuousOn
    let P : Set ℝ := {u | u ∈ Icc α β ∧ μ u ∈ closure D}
    have hPc : IsClosed P := by
      have hc := hμc.preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_closure (s := D))
      have hPeq : P = Icc α β ∩ μ ⁻¹' closure D := by ext u; simp [P]
      rw [hPeq]
      exact hc
    have hαP : α ∈ P := ⟨⟨le_rfl, hαβ.le⟩,
      subset_closure (subset_c2DPlusT _
        (by rw [hμα]; exact hZa.subset_c2EFut hz₀))⟩
    have hPb : BddAbove P := ⟨β, fun u hu => hu.1.2⟩
    let τ : ℝ := sSup P
    have hτP : τ ∈ P := hPc.csSup_mem ⟨α, hαP⟩ hPb
    have hτβ : τ < β := lt_of_le_of_ne hτP.1.2 fun h => hq'D (by
      rw [← hμβ, ← h]
      exact hτP.2)
    have hafter : ∀ u ∈ Ioc τ β, μ u ∉ closure D := by
      intro u hu hmem
      exact absurd (le_csSup hPb ⟨⟨hτP.1.1.trans hu.1.le, hu.2⟩, hmem⟩)
        (not_le.2 hu.1)
    have hμI : ∀ u ∈ Ioc α β, μ u ∈ S.C2IFut Z := by
      intro u hu
      exact ⟨z₀, hz₀, by
        rw [← hμα]
        exact ⟨μ, α, u, hμ.restrict le_rfl hu.1 hu.2,
          rfl, rfl, fun _ _ => mem_univ _⟩⟩
    have hτH : μ τ ∈ H := by
      refine ⟨hτP.2, ?_⟩
      rintro ⟨d, hdD, hτd⟩
      obtain ⟨u, hu, huW⟩ := c2_exists_near_right hμc hτP.1 hτβ
        ((S.isOpen_c2ChronPast d).mem_nhds hτd)
      exact hafter u ⟨hu.1, hu.2.le⟩ (subset_closure
        (mem_c2DPlusT_of_chron
          (hμI u ⟨lt_of_le_of_lt hτP.1.1 hu.1, hu.2.le⟩) hdD huW))
    obtain ⟨i', hi'F, hi'⟩ : ∃ i' ∈ F, μ τ ∈ interior (V i') := by
      have hc := hcov hτH
      simp only [mem_iUnion] at hc
      obtain ⟨i', hi', h⟩ := hc
      exact ⟨i', hi', h⟩
    obtain ⟨u, hu, huV⟩ := c2_exists_near_right hμc hτP.1 hτβ
      (isOpen_interior.mem_nhds hi')
    refine ⟨γ t, μ u, i', fun _ => ⟨?_, htU', ?_, hi'F, huV,
      hμI u ⟨lt_of_le_of_lt hτP.1.1 hu.1, hu.2.le⟩,
      fun h => hafter u ⟨hu.1, hu.2.le⟩ (subset_closure h)⟩⟩
    · rw [← hγ0]
      exact hγ.1.chron ht0 le_rfl
    · exact ⟨μ, u, β, hμ.restrict (hτP.1.1.trans hu.1.le) hu.2 le_rfl,
        rfl, hμβ, fun _ _ => mem_univ _⟩
  choose nq' nq ni hnq using hstep
  obtain ⟨i₀, hi₀F, hi₀⟩ : ∃ i ∈ F, h₀ ∈ interior (V i) := by
    have hc := hcov hh₀
    simp only [mem_iUnion] at hc
    obtain ⟨i, hi, h⟩ := hc
    exact ⟨i, hi, h⟩
  obtain ⟨q₁, hq₁V, hq₁⟩ := S.exists_c2Chron_near_future h₀ _
    (isOpen_interior.mem_nhds hi₀)
  have hG₁ : Good q₁ i₀ := ⟨hi₀F, hq₁V,
    S.mem_c2IFut_of_closure_c2JFut_chron (closure_c2DPlusT_subset Z hh₀.1) hq₁,
    fun hD => hh₀.2 ⟨q₁, hD, hq₁⟩⟩
  let sq : ℕ → X × X := fun k => Nat.rec (motive := fun _ => X × X) (q₁, i₀)
    (fun _ st => (nq st.1 st.2, ni st.1 st.2)) k
  have hgood : ∀ k, Good (sq k).1 (sq k).2 := by
    intro k
    induction k with
    | zero => exact hG₁
    | succ k ih => exact (hnq _ _ ih).2.2.2
  have hR : ∀ k,
      S.C2Chron (nq' (sq k).1 (sq k).2) (sq k).1 ∧
      nq' (sq k).1 (sq k).2 ∉ U (sq k).2 ∧
      S.C2Chron (sq (k + 1)).1 (nq' (sq k).1 (sq k).2) :=
    fun k => ⟨(hnq _ _ (hgood k)).1, (hnq _ _ (hgood k)).2.1,
      (hnq _ _ (hgood k)).2.2.1⟩
  have hchain : ∀ j d,
      S.C2Chron (sq (j + d + 1)).1 (nq' (sq j).1 (sq j).2) := by
    intro j d
    induction d with
    | zero => exact (hR j).2.2
    | succ d ih =>
      have h1 : S.C2Chron (sq (j + d + 1 + 1)).1 (sq (j + d + 1)).1 :=
        (hR (j + d + 1)).2.2.trans (hR (j + d + 1)).1
      rw [show j + (d + 1) + 1 = j + d + 1 + 1 by ring]
      exact h1.trans ih
  obtain ⟨j, hj, k, hk, hjk, hijk⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (F.card + 1)) (t := F) (f := fun k => (sq k).2)
      (by simp) (fun k _ => (hgood k).1)
  have key : ∀ j k, j < k → (sq j).2 = (sq k).2 → False := by
    intro j k hjk hijk
    obtain ⟨d, rfl⟩ : ∃ d, k = j + d + 1 := ⟨k - j - 1, by omega⟩
    have hVk : (sq (j + d + 1)).1 ∈ V (sq j).2 := by
      rw [hijk]
      exact interior_subset (hgood (j + d + 1)).2.1
    have hVj : (sq j).1 ∈ V (sq j).2 := interior_subset (hgood j).2.1
    have hxne : (sq (j + d + 1)).1 ≠ nq' (sq j).1 (sq j).2 := by
      intro heq
      apply (hR j).2.1
      rw [← heq]
      exact hVU _ hVk
    have hyne : nq' (sq j).1 (sq j).2 ≠ (sq j).1 := by
      intro heq
      apply (hR j).2.1
      rw [heq]
      exact hVU _ hVj
    obtain ⟨c, a, m, b, ham, hmb, hc, hca, hcm, hcb⟩ :=
      c2_caus_caus_exists_midpoint (hchain j d).caus (hR j).1.caus hxne hyne
    have hmid := hVc (sq j).2 c a b hc (by rw [hca]; exact hVk)
      (by rw [hcb]; exact hVj) m ⟨ham.le, hmb.le⟩
    rw [hcm] at hmid
    exact (hR j).2.1 hmid
  rcases lt_or_gt_of_ne hjk with h | h
  · exact key j k h hijk
  · exact key k j h hijk.symm

end LorentzSpacetimeC2
end SingularityLab.Geometry
