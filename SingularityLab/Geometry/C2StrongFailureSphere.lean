import SingularityLab.Geometry.C2StrongCausalBase
import SingularityLab.Geometry.C2HorismosCausalWitness

/-!
Failure of ACTUAL C² strong causality produces actual returning
PW curves, actual first/last sphere exits, and compact limit points s,r with s→p→r and
(r,s) in the closure of the ORIGINAL actual causal relation. No limit-curve or null-line
provider is assumed. Only finite endpoint limits and proved local causal closedness are used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

theorem c2_strongFailure_bad_neighborhood {p : X} (hfail : ¬ S.C2StronglyCausalAt p) :
    ∃ U : Set X, U ∈ 𝓝 p ∧ ∀ V : Set X, V ∈ 𝓝 p → V ⊆ U →
      ∃ (c : ℝ → X) (a b t : ℝ), S.C2CausalCurveOn c a b ∧
        c a ∈ V ∧ c b ∈ V ∧ t ∈ Icc a b ∧ c t ∉ U := by
  classical
  by_contra hno
  apply hfail
  intro U hU
  by_contra hV
  apply hno
  refine ⟨U, hU, ?_⟩
  intro V hVn hVU
  have hnot : ¬ ∀ (c : ℝ → X) (a b : ℝ), S.C2CausalCurveOn c a b →
      c a ∈ V → c b ∈ V → ∀ t ∈ Icc a b, c t ∈ U := by
    intro hgood
    exact hV ⟨V, hVn, hVU, hgood⟩
  push_neg at hnot
  obtain ⟨c, a, b, hc, ha, hb, t, ht, hout⟩ := hnot
  exact ⟨c, a, b, t, hc, ha, hb, ht, hout⟩

theorem c2_strongFailure_sphere_return {p : X} (hfail : ¬ S.C2StronglyCausalAt p) :
    ∃ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X)
      (ρ κ ro ri : ℝ) (Φ : E → E → E),
      LocalComparisonAt S e he p ρ κ ro ri Φ ∧ ∃ r : ℝ, 0 < r ∧ r < ri ∧
      ∃ x y : X, x ∈ C2ChartBall.SB e p r ∧ y ∈ C2ChartBall.SB e p r ∧
        S.CausIn (chartBallSet e (e p) ro) p x ∧
        S.CausIn (chartBallSet e (e p) ro) y p ∧
        (x, y) ∈ S.C2JBar ∧ x ≠ p ∧ y ≠ p := by
  classical
  obtain ⟨U, hU, hbad⟩ := c2_strongFailure_bad_neighborhood hfail
  let e := chartAt E p
  have he : e ∈ atlas E X := chart_mem_atlas E p
  obtain ⟨ρ, κ, ro, ri, Φ, hcmp⟩ := localComparisonAt_exists S e he (mem_chart_source E p)
  obtain ⟨r, hr0, hrri, hCBU⟩ := C2ChartBall.exists_CB_subset_nhds hcmp hU
  have hOBU : C2ChartBall.OB e p r ⊆ U := (C2ChartBall.OB_sub_CB e p r).trans hCBU
  have hsmall : ∀ n : ℕ, C2ChartBall.OB e p (r / ((n : ℝ) + 2)) ⊆
      C2ChartBall.OB e p r := by
    intro n x hx
    exact ⟨hx.1, Metric.ball_subset_ball
      (div_le_self hr0.le (by linarith [n.cast_nonneg (α := ℝ)])) hx.2⟩
  have hcurves : ∀ n : ℕ, ∃ (c : ℝ → X) (a b t : ℝ),
      S.IsPWFutureCausalC2 c a b ∧
      c a ∈ C2ChartBall.OB e p (r / ((n : ℝ) + 2)) ∧
      c b ∈ C2ChartBall.OB e p (r / ((n : ℝ) + 2)) ∧
      t ∈ Icc a b ∧ c t ∉ C2ChartBall.OB e p r := by
    intro n
    obtain ⟨c, a, b, t, hc, ha, hb, ht, hout⟩ := hbad
      (C2ChartBall.OB e p (r / ((n : ℝ) + 2)))
      (C2ChartBall.OB_mem_nhds hcmp (by positivity)) ((hsmall n).trans hOBU)
    exact ⟨c, a, b, t, hc.2, ha, hb, ht, fun h => hout (hOBU h)⟩
  choose c a b t hc ha hb ht hout using hcurves
  have hex : ∀ n, ∃ te tl, te ∈ Ioc (a n) (t n) ∧ tl ∈ Ico (t n) (b n) ∧
      c n te ∈ C2ChartBall.SB e p r ∧ c n tl ∈ C2ChartBall.SB e p r ∧
      (∀ u ∈ Icc (a n) te, c n u ∈ C2ChartBall.CB e p r) ∧
      ∀ u ∈ Icc tl (b n), c n u ∈ C2ChartBall.CB e p r := by
    intro n
    have hcont := (hc n).continuousOn
    obtain ⟨te, hte, hteS, hteC⟩ := C2ChartBall.first_exit hcmp hrri (ht n).1
      (hcont.mono (Icc_subset_Icc le_rfl (ht n).2)) (hsmall n (ha n)) (hout n)
    obtain ⟨tl, htl, htlS, htlC⟩ := C2ChartBall.last_entry hcmp hrri (ht n).2
      (hcont.mono (Icc_subset_Icc (ht n).1 le_rfl)) (hout n) (hsmall n (hb n))
    exact ⟨te, tl, hte, htl, hteS, htlS, hteC, htlC⟩
  choose te tl hte htl hteS htlS hteC htlC using hex
  have hlim : ∀ {x : ℕ → X},
      (∀ n : ℕ, x n ∈ C2ChartBall.OB e p (r / ((n : ℝ) + 2))) →
      Tendsto x atTop (𝓝 p) := by
    intro x hx
    have hec : Tendsto (fun n => e (x n)) atTop (𝓝 (e p)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (r / ε)
      refine ⟨N, fun n hn => ?_⟩
      have h1 := Metric.mem_ball.1 (hx n).2
      have h2 : r / ((n : ℝ) + 2) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h4 : r < ε * N := by rwa [div_lt_iff₀ hε, mul_comm] at hN
        have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
        have h5 : ε * N ≤ ε * n := mul_le_mul_of_nonneg_left hn' hε.le
        have h6 : ε * (n : ℝ) < ε * (n + 2) :=
          mul_lt_mul_of_pos_left (by linarith) hε
        linarith
      exact h1.trans h2
    have h := (e.continuousAt_symm (e.map_source (mem_chart_source E p))).tendsto.comp hec
    rw [e.left_inv (mem_chart_source E p)] at h
    exact h.congr (fun n => e.left_inv (hx n).1)
  have hxlim := hlim ha
  have hylim := hlim hb
  obtain ⟨xy, hxyS, hxy⟩ :=
    ((C2ChartBall.isCompact_SB hcmp hrri).prod (C2ChartBall.isCompact_SB hcmp hrri)).exists_mapClusterPt
      (f := atTop) (u := fun n => (c n (te n), c n (tl n))) (by
        rw [le_principal_iff, mem_map]
        exact Filter.Eventually.of_forall (fun n => ⟨hteS n, htlS n⟩))
  have hfirst : ∀ n, S.CausIn (chartBallSet e (e p) ro) (c n (a n)) (c n (te n)) := by
    intro n
    exact Or.inr ⟨c n, a n, te n,
      (hc n).restrict le_rfl (hte n).1 ((hte n).2.trans (ht n).2), rfl, rfl,
      fun u hu => C2ChartBall.CB_sub_outer hcmp hrri (hteC n u hu)⟩
  have hlast : ∀ n, S.CausIn (chartBallSet e (e p) ro) (c n (tl n)) (c n (b n)) := by
    intro n
    exact Or.inr ⟨c n, tl n, b n,
      (hc n).restrict ((ht n).1.trans (htl n).1) (htl n).2 le_rfl, rfl, rfl,
      fun u hu => C2ChartBall.CB_sub_outer hcmp hrri (htlC n u hu)⟩
  have hclosed := C2ChartBall.isClosed_causIn_CB hcmp hrri
  have hpx : S.CausIn (chartBallSet e (e p) ro) p xy.1 :=
    (c2_mem_of_mapClusterPt hclosed (c2_mapClusterPt_prod_left hxlim (c2_mapClusterPt_fst hxy))
      (fun n => ⟨C2ChartBall.OB_sub_CB e p r (hsmall n (ha n)),
        hteC n _ ⟨(hte n).1.le, le_rfl⟩, hfirst n⟩)).2.2
  have hyp : S.CausIn (chartBallSet e (e p) ro) xy.2 p :=
    (c2_mem_of_mapClusterPt hclosed (c2_mapClusterPt_prod_right hylim (c2_mapClusterPt_snd hxy))
      (fun n => ⟨htlC n _ ⟨le_rfl, (htl n).2.le⟩,
        C2ChartBall.OB_sub_CB e p r (hsmall n (hb n)), hlast n⟩)).2.2
  have hJ : (xy.1, xy.2) ∈ S.C2JBar := by
    apply c2_mem_of_mapClusterPt isClosed_c2JBar hxy
    intro n
    apply c2Caus_mem_jbar
    exact (hc n).caus_between
      ⟨(hte n).1.le, (hte n).2.trans (ht n).2⟩
      ⟨(ht n).1.trans (htl n).1, (htl n).2.le⟩ ((hte n).2.trans (htl n).1)
  exact ⟨e, he, ρ, κ, ro, ri, Φ, hcmp, r, hr0, hrri, xy.1, xy.2, hxyS.1,
    hxyS.2, hpx, hyp, hJ, C2ChartBall.SB_center_ne hcmp hr0 hrri hxyS.1,
    C2ChartBall.SB_center_ne hcmp hr0 hrri hxyS.2⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
