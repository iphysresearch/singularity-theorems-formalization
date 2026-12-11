import SingularityLab.Geometry.C2NullRadialRigidity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# An actual C² achronal causal piece follows one null radial geodesic

The original curve on the whole closed interval is an increasing continuous
reparametrization of the actual radial geodesic between its endpoints. This
integrates the log derivative from C2NullRadialRigidity. It does not remove
corners of an arbitrary PW curve or assert an affine original parameter.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem normalized_log_hasDerivAt_zero (L : E →L[ℝ] ℝ)
    {w : ℝ → E} {k t : ℝ} (hw : HasDerivAt w (k • w t) t) (hL : L (w t) ≠ 0) :
    HasDerivAt (fun s => (L (w s))⁻¹ • w s) 0 t := by
  have hd := ((L.hasFDerivAt.comp_hasDerivAt t hw).inv hL).smul hw
  refine hd.congr_deriv ?_
  rw [smul_smul, ← add_smul]
  have hz : (L (w t))⁻¹ * k + -L (k • w t) / L (w t) ^ 2 = 0 := by
    simp only [map_smul, smul_eq_mul]
    field_simp [hL]
    <;> ring
  change ((L (w t))⁻¹ * k + -L (k • w t) / L (w t) ^ 2) • w t = 0
  rw [hz, zero_smul]

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E}
  {he : e ∈ atlas E X} {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}

/-- A single original C¹ causal piece with nonchronological endpoints runs exactly
along one actual future null radial geodesic, with a continuous strictly increasing
parameter from 0 to 1. No non-return or geodesic premise about the original piece is added. -/
theorem c2_piece_null_radial_param
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {c : ℝ → X} {a b : ℝ} (hc : S.CCPiece c a b)
    (hcR : ∀ t ∈ Icc a b, c t ∈ chartBallSet e (e p) ro)
    (haU : c a ∈ chartBallSet e (e p) ri) (hbU : c b ∈ chartBallSet e (e p) ri)
    (hnot : ¬ S.C2Chron (c a) (c b)) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc a b) ∧ StrictMonoOn θ (Icc a b) ∧
      θ a = 0 ∧ θ b = 1 ∧
      (∀ t ∈ Icc a b, θ t ∈ Icc (0 : ℝ) 1 ∧ c t = S.radialC e Φ (c a) (c b) (θ t)) ∧
      S.IsSpacetimeGeodesic (S.radialC e Φ (c a) (c b)) (Ioo (-κ) (1 + κ)) ∧
      S.CCPiece (S.radialC e Φ (c a) (c b)) 0 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, S.gA (S.radialC e Φ (c a) (c b))
        (vel (S.radialC e Φ (c a) (c b))) (vel (S.radialC e Φ (c a) (c b))) s = 0) := by
  have hrig := fun t (ht : t ∈ Ioo a b) =>
    c2_piece_null_radial_rigidity hcmp hc hcR haU hbU hnot ht
  have hpw : S.IsPWFutureCausalC2 c a b := PWC2.piece c hc (fun _ _ => rfl)
  have hzero := logQ_eq_zero_of_c2_nonchron hcmp hpw hcR haU hbU hnot
  rcases hcmp with ⟨hdata, hv, hq, hspc, hspt, hpwc, hpwt, hconn, hrmax⟩
  rcases hdata with ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG,
    hRO, hUO, hpU, hUR, hT, hlegal⟩
  have ha : a ∈ Icc a b := ⟨le_rfl, hc.1.le⟩
  have hb : b ∈ Icc a b := ⟨hc.1.le, le_rfl⟩
  have hx := hUR haU
  let w : ℝ → E := fun t => logVec e Φ (c a) (c t)
  let L : E →L[ℝ] ℝ := -((S.metric e he).g (e (c a)) (S.timeField e he (e (c a))))
  let f : ℝ → ℝ := fun t => L (w t)
  let n : ℝ → E := fun t => (f t)⁻¹ • w t
  have hwder : ∀ t ∈ Icc a b, ∃ v : E, HasDerivAt w v t := by
    intro t ht
    have hct := hc.2 t ht
    have hd : DifferentiableAt ℝ (fun s => e (c s)) t :=
      (contDiffAt_chart_of_pref hct.1 hct.2.1 he (hcR t ht).1).differentiableAt (by norm_num)
    obtain ⟨v, hdv, -⟩ := hasDerivAt_log hL hx.2 (hcR t ht).2 hd
    exact ⟨v, hdv⟩
  have hwcont : ContinuousOn w (Icc a b) := by
    intro t ht
    obtain ⟨v, hv⟩ := hwder t ht
    exact hv.continuousAt.continuousWithinAt
  have hfcont : ContinuousOn f (Icc a b) := L.continuous.comp_continuousOn hwcont
  obtain ⟨hrelall, -, -, -⟩ := hpwc (c a) hx c a b hpw hcR (logRel0_self hL hx)
  have hwne : ∀ t ∈ Ioo a b, w t ≠ 0 := by
    intro t ht hw
    obtain ⟨k, hk, hwd, hparallel⟩ := (hrig t ht).2
    have hct := hc.2 t (Ioo_subset_Icc_self ht)
    have hdict := piece_chart_cone he (hcR t (Ioo_subset_Icc_self ht)).1 hct.1 hct.2.1
      hct.2.2.1 hct.2.2.2.1 hct.2.2.2.2
    change logVec e Φ (c a) (c t) = 0 at hw
    rw [hw, map_zero, smul_zero] at hparallel
    exact hdict.1.1 hparallel
  have hfpos : ∀ t ∈ Ioo a b, 0 < f t := by
    intro t ht
    exact neg_pos.mpr (coneC_time_neg (hD.1 (ball_r_sub hL hx.2))
      (coneC_of_c0 (hrelall t (Ioo_subset_Icc_self ht)) (hwne t ht)))
  have hfder : ∀ t ∈ Ioo a b, ∃ k : ℝ, 0 < k ∧ HasDerivAt f (k * f t) t := by
    intro t ht
    obtain ⟨k, hk, hwd, -⟩ := (hrig t ht).2
    refine ⟨k, hk, ?_⟩
    have hd : HasDerivAt f (L (k • w t)) t := L.hasFDerivAt.comp_hasDerivAt t hwd
    refine hd.congr_deriv ?_
    change L (k • w t) = k * L (w t)
    simp only [map_smul, smul_eq_mul]
  have hfstrict : StrictMonoOn f (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hfcont
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨k, hk, hd⟩ := hfder t ht
    rw [hd.deriv]
    exact mul_pos hk (hfpos t ht)
  have hwa : w a = 0 := log_self hL hx.2
  have hfa : f a = 0 := by change L (w a) = 0; rw [hwa, map_zero]
  have hfb : 0 < f b := by
    simpa only [hfa] using hfstrict ha hb hc.1
  have hfpos' : ∀ t ∈ Ioc a b, 0 < f t := by
    intro t ht
    simpa only [hfa] using hfstrict ha ⟨ht.1.le, ht.2⟩ ht.1
  have hnder : ∀ t ∈ Ioo a b, HasDerivAt n 0 t := by
    intro t ht
    obtain ⟨k, hk, hwd, -⟩ := (hrig t ht).2
    exact normalized_log_hasDerivAt_zero L hwd (hfpos t ht).ne'
  have hncont : ContinuousOn n (Ioc a b) :=
    ((hfcont.mono Ioc_subset_Icc_self).inv₀ (fun t ht => (hfpos' t ht).ne')).smul
      (hwcont.mono Ioc_subset_Icc_self)
  let m : ℝ := (a + b) / 2
  have hm : m ∈ Ioo a b := by dsimp only [m]; constructor <;> linarith [hc.1]
  have hnconst : EqOn n (fun _ => n m) (Ioo a b) := by
    intro t ht
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hnder s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hnder s hs).deriv) ht hm
  have hnconst' : EqOn n (fun _ => n m) (Ioc a b) :=
    hnconst.of_subset_closure hncont continuousOn_const Ioo_subset_Ioc_self
      (by rw [closure_Ioo hc.1.ne]; exact Ioc_subset_Icc_self)
  have hwrel : ∀ t ∈ Icc a b, w t = (f t / f b) • w b := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t; rw [hfa, zero_div, zero_smul]; exact hwa
    · have hn := (hnconst' ⟨h, ht.2⟩).trans (hnconst' ⟨hc.1, le_rfl⟩).symm
      change (f t)⁻¹ • w t = (f b)⁻¹ • w b at hn
      have hv := congrArg (fun v : E => f t • v) hn
      simpa only [smul_smul, mul_inv_cancel₀ (hfpos' t ⟨h, ht.2⟩).ne', one_smul,
        div_eq_mul_inv] using hv
  let θ : ℝ → ℝ := fun t => f t / f b
  have hθcont : ContinuousOn θ (Icc a b) := hfcont.div_const _
  have hθstrict : StrictMonoOn θ (Icc a b) := by
    intro s hs t ht hst
    exact (div_lt_div_iff_of_pos_right hfb).2 (hfstrict hs ht hst)
  have hθa : θ a = 0 := by simp only [θ, hfa, zero_div]
  have hθb : θ b = 1 := by simp only [θ, div_self hfb.ne']
  have hθrange : ∀ t ∈ Icc a b, θ t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    rw [← hθa, ← hθb]
    exact ⟨hθstrict.monotoneOn ha ht ht.1, hθstrict.monotoneOn ht hb ht.2⟩
  have hgraph : ∀ t ∈ Icc a b, c t = S.radialC e Φ (c a) (c b) (θ t) := by
    intro t ht
    have hrad := radial_basic hD hκ hL hR hx (hUR hbU) (hθrange t ht)
    apply e.injOn (hcR t ht).1 hrad.1
    rw [hrad.2.2.2.1]
    change e (c t) = S.expRead e (e (c a)) ((f t / f b) • w b)
    rw [← hwrel t ht]
    exact (log_exp hL hx.2 (hcR t ht).2).symm
  have hwb : w b ≠ 0 := by
    intro hw
    have hz : f b = 0 := by change L (w b) = 0; rw [hw, map_zero]
    linarith
  refine ⟨θ, hθcont, hθstrict, hθa, hθb, fun t ht => ⟨hθrange t ht, hgraph t ht⟩,
    ?_, radial_ccPiece hD hκ hL hR hG hx (hUR hbU) ⟨hwb, hrelall b hb⟩, ?_⟩
  · exact (hD.2.1 (e (c a)) (ball_r_sub hL hx.2) (w b) (log_mem hL hx.2 (hUR hbU).2)).2.1
  · intro s hs
    rw [radial_gA hD hκ hL hR hG hx (hUR hbU) hs]
    exact hzero b hb

/-- The increasing parameter covers the whole radial segment; the two closed-interval
images are exactly equal, including both endpoints. -/
theorem c2_piece_null_radial_image
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {c : ℝ → X} {a b : ℝ} (hc : S.CCPiece c a b)
    (hcR : ∀ t ∈ Icc a b, c t ∈ chartBallSet e (e p) ro)
    (haU : c a ∈ chartBallSet e (e p) ri) (hbU : c b ∈ chartBallSet e (e p) ri)
    (hnot : ¬ S.C2Chron (c a) (c b)) :
    c '' Icc a b = S.radialC e Φ (c a) (c b) '' Icc (0 : ℝ) 1 := by
  obtain ⟨θ, hθcont, hθstrict, hθa, hθb, hgraph, hgeo, hcc, hnull⟩ :=
    c2_piece_null_radial_param hcmp hc hcR haU hbU hnot
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨θ t, (hgraph t ht).1, (hgraph t ht).2.symm⟩
  · rintro _ ⟨s, hs, rfl⟩
    have hs' : s ∈ Icc (θ a) (θ b) := by simpa only [hθa, hθb] using hs
    obtain ⟨t, ht, hθt⟩ := intermediate_value_Icc hc.1.le hθcont hs'
    exact ⟨t, ht, (hgraph t ht).2.trans (congrArg (S.radialC e Φ (c a) (c b)) hθt)⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
