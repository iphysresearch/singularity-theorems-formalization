import Mathlib

/-!
# SG-02 closeout 4c: analysis lemmas for variations

* `hasDerivAt_integral_param`: differentiation under the integral sign for a `C¹` integrand on a
  neighbourhood of `[−δ, δ] × [a,b]` (Mathlib's dominated-convergence theorem, with the bound from
  compactness);
* `lt_of_deriv2_pos`: `L'(0) = 0`, `L''(0) > 0` ⇒ `L(s) > L(0)` for small `s ≠ 0`;
* `neg_of_deriv2_neg`: `φ(0) = φ'(0) = 0` and `φ'' < 0` on `[−δ,δ]` ⇒ `φ(s) < 0` for
  `0 < |s| ≤ δ`.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Analysis

open Set Filter Topology MeasureTheory intervalIntegral

/-- **Differentiation under the integral sign** (a `C¹` two-parameter integrand). -/
theorem hasDerivAt_integral_param {f : ℝ × ℝ → ℝ} {a b δ : ℝ} (hab : a ≤ b)
    (hf : ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 f (s, t)) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo (-δ) δ) :
    HasDerivAt (fun s => ∫ t in a..b, f (s, t)) (∫ t in a..b, fderiv ℝ f (s₀, t) (1, 0)) s₀ := by
  have hK : IsCompact (Icc (-δ) δ ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn f (Icc (-δ) δ ×ˢ Icc a b) := fun q hq =>
    (hf q.1 hq.1 q.2 hq.2).continuousAt.continuousWithinAt
  have hcont' : ContinuousOn (fun q => fderiv ℝ f q (1, 0)) (Icc (-δ) δ ×ˢ Icc a b) := fun q hq =>
    (((hf q.1 hq.1 q.2 hq.2).continuousAt_fderiv (by norm_num)).clm_apply
      continuousAt_const).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont'
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, Metric.ball s₀ ε ⊆ Ioo (-δ) δ :=
    Metric.isOpen_iff.1 isOpen_Ioo s₀ hs₀
  have hsub : ∀ x ∈ Metric.ball s₀ ε, x ∈ Icc (-δ) δ := fun x hx => Ioo_subset_Icc_self (hball hx)
  have huIoc : uIoc a b ⊆ Icc a b := by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  have hslice : ∀ x ∈ Icc (-δ) δ, ContinuousOn (fun t => f (x, t)) (Icc a b) := fun x hx =>
    hcont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hx, ht⟩
  have hslice' : ∀ x ∈ Icc (-δ) δ, ContinuousOn (fun t => fderiv ℝ f (x, t) (1, 0)) (Icc a b) :=
    fun x hx => hcont'.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hx, ht⟩
  have hs₀' := Ioo_subset_Icc_self hs₀
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := fun x t => f (x, t))
    (F' := fun x t => fderiv ℝ f (x, t) (1, 0)) (bound := fun _ => C)
    (Metric.ball_mem_nhds s₀ hε) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [Metric.ball_mem_nhds s₀ hε] with x hx
    exact ((hslice x (hsub x hx)).mono huIoc).aestronglyMeasurable measurableSet_uIoc
  · exact ((hslice s₀ hs₀').mono (by rw [uIcc_of_le hab])).intervalIntegrable
  · exact ((hslice' s₀ hs₀').mono huIoc).aestronglyMeasurable measurableSet_uIoc
  · exact Filter.Eventually.of_forall fun t ht x hx => hC _ ⟨hsub x hx, huIoc ht⟩
  · refine Filter.Eventually.of_forall fun t ht x hx => ?_
    have hd := (hf x (hsub x hx) t (huIoc ht)).differentiableAt (by norm_num)
    have hl : HasDerivAt (fun σ : ℝ => (σ, t)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    exact hd.hasFDerivAt.comp_hasDerivAt x hl

/-- **Strict second-derivative test.** -/
theorem lt_of_deriv2_pos {L L₁ : ℝ → ℝ} {δ c : ℝ} (hδ : 0 < δ)
    (hL : ∀ s ∈ Ioo (-δ) δ, HasDerivAt L (L₁ s) s) (h0 : L₁ 0 = 0) (hc : 0 < c)
    (hL₁ : HasDerivAt L₁ c 0) : ∃ ε > 0, ∀ s, s ≠ 0 → |s| < ε → L 0 < L s := by
  -- the slope of `L₁` at `0` tends to `c > 0`
  have hslope := hL₁.tendsto_slope_zero
  have hev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), 0 < h⁻¹ • (L₁ (0 + h) - L₁ 0) :=
    hslope.eventually (lt_mem_nhds hc)
  obtain ⟨ε₁, hε₁, hb⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set ε := min ε₁ δ
  have hε : 0 < ε := lt_min hε₁ hδ
  have hsign : ∀ s, s ≠ 0 → |s| < ε → 0 < s⁻¹ * L₁ s := fun s hs hsε => by
    have hsb : s ∈ Metric.ball (0 : ℝ) ε₁ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact hsε.trans_le (min_le_left _ _)
    have : 0 < s⁻¹ • (L₁ (0 + s) - L₁ 0) := hb ⟨hsb, hs⟩
    simpa [h0] using this
  have hcont : ∀ s ∈ Ioo (-δ) δ, ContinuousAt L s := fun s hs => (hL s hs).continuousAt
  refine ⟨ε, hε, fun s hs hsε => ?_⟩
  have hεδ : ε ≤ δ := min_le_right _ _
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · -- `L` strictly decreasing on `[s, 0]`
    have hmono : StrictAntiOn L (Icc s 0) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc s 0) (fun x hx => (hcont x ?_).continuousWithinAt)
        fun x hx => ?_
      · rw [abs_lt] at hsε; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · rw [interior_Icc] at hx
        have hxI : x ∈ Ioo (-δ) δ := by rw [abs_lt] at hsε; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [(hL x hxI).deriv]
        have h1 := hsign x hx.2.ne (by rw [abs_lt] at hsε ⊢; constructor <;> linarith [hx.1, hx.2])
        have hxneg : x⁻¹ < 0 := inv_lt_zero.2 hx.2
        nlinarith [mul_pos_iff.1 h1]
    exact hmono ⟨le_rfl, hneg.le⟩ ⟨hneg.le, le_rfl⟩ hneg
  · have hmono : StrictMonoOn L (Icc 0 s) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 s) (fun x hx => (hcont x ?_).continuousWithinAt)
        fun x hx => ?_
      · rw [abs_lt] at hsε; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · rw [interior_Icc] at hx
        have hxI : x ∈ Ioo (-δ) δ := by rw [abs_lt] at hsε; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [(hL x hxI).deriv]
        have h1 := hsign x hx.1.ne' (by rw [abs_lt] at hsε ⊢; constructor <;> linarith [hx.1, hx.2])
        have hxpos : 0 < x⁻¹ := inv_pos.2 hx.1
        rcases mul_pos_iff.1 h1 with h | h
        · exact h.2
        · linarith [h.1]
    exact hmono ⟨le_rfl, hpos.le⟩ ⟨hpos.le, le_rfl⟩ hpos

/-- **Strict negativity from a negative second derivative.** -/
theorem neg_of_deriv2_neg {φ φ₁ φ₂ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφ : ∀ s ∈ Icc (-δ) δ, HasDerivAt φ (φ₁ s) s) (hφ₁ : ∀ s ∈ Icc (-δ) δ, HasDerivAt φ₁ (φ₂ s) s)
    (h0 : φ 0 = 0) (h1 : φ₁ 0 = 0) (hneg : ∀ s ∈ Icc (-δ) δ, φ₂ s < 0) :
    ∀ s ∈ Icc (-δ) δ, s ≠ 0 → φ s < 0 := by
  have hφ₁anti : StrictAntiOn φ₁ (Icc (-δ) δ) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun x hx => (hφ₁ x hx).continuousAt.continuousWithinAt) fun x hx => by
        rw [interior_Icc] at hx
        rw [(hφ₁ x (Ioo_subset_Icc_self hx)).deriv]; exact hneg x (Ioo_subset_Icc_self hx)
  have h0I : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
  intro s hs hs0
  rcases lt_or_gt_of_ne hs0 with hlt | hgt
  · have hmono : StrictMonoOn φ (Icc s 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc s 0)
        (fun x hx => (hφ x ⟨by linarith [hs.1, hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
        fun x hx => ?_
      rw [interior_Icc] at hx
      have hxI : x ∈ Icc (-δ) δ := ⟨by linarith [hs.1, hx.1], by linarith [hx.2]⟩
      rw [(hφ x hxI).deriv, ← h1]
      exact hφ₁anti hxI h0I hx.2
    have := hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    linarith
  · have hanti : StrictAntiOn φ (Icc 0 s) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 s)
        (fun x hx => (hφ x ⟨by linarith [hx.1], by linarith [hs.2, hx.2]⟩).continuousAt.continuousWithinAt)
        fun x hx => ?_
      rw [interior_Icc] at hx
      have hxI : x ∈ Icc (-δ) δ := ⟨by linarith [hx.1], by linarith [hs.2, hx.2]⟩
      rw [(hφ x hxI).deriv, ← h1]
      exact hφ₁anti h0I hxI hx.1
    have := hanti ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
    linarith

end SingularityLab.Analysis
