import Mathlib

/-!
# SG-23 metric-independent parametric integral derivative using only `s`-derivatives

`hasDerivAt_integral_of_sDeriv`: if `f` has the actual `s`-derivative `f₁` at every point of
`Ioo (-δ) δ × [a,b]` and `f`, `f₁` are jointly continuous on the compact rectangle
`Icc (-δ) δ ×ˢ Icc a b`, then `s ↦ ∫_a^b f(s,t) dt` has derivative `∫_a^b f₁(s₀,t) dt` at every
`s₀ ∈ Ioo (-δ) δ` (uniform bound by compactness, dominated differentiation).  No `t`-regularity
and no joint `C¹` are assumed; the frozen `Analysis.hasDerivAt_integral_param` (joint `C¹`) is not
used.  New file; frozen modules untouched.
-/

namespace SingularityLab.Analysis

open Set Filter Topology MeasureTheory intervalIntegral

theorem hasDerivAt_integral_of_sDeriv {f f₁ : ℝ × ℝ → ℝ} {a b δ : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc (-δ) δ ×ˢ Icc a b))
    (hcont₁ : ContinuousOn f₁ (Icc (-δ) δ ×ˢ Icc a b))
    (hderiv : ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Icc a b, HasDerivAt (fun σ => f (σ, t)) (f₁ (s, t)) s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (-δ) δ) :
    HasDerivAt (fun s => ∫ t in a..b, f (s, t)) (∫ t in a..b, f₁ (s₀, t)) s₀ := by
  have hK : IsCompact (Icc (-δ) δ ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont₁
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, Metric.ball s₀ ε ⊆ Ioo (-δ) δ :=
    Metric.isOpen_iff.1 isOpen_Ioo s₀ hs₀
  have hsub : ∀ x ∈ Metric.ball s₀ ε, x ∈ Icc (-δ) δ := fun x hx => Ioo_subset_Icc_self (hball hx)
  have huIoc : uIoc a b ⊆ Icc a b := by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  have hslice : ∀ x ∈ Icc (-δ) δ, ContinuousOn (fun t => f (x, t)) (Icc a b) := fun x hx =>
    hcont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hx, ht⟩
  have hslice' : ∀ x ∈ Icc (-δ) δ, ContinuousOn (fun t => f₁ (x, t)) (Icc a b) := fun x hx =>
    hcont₁.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hx, ht⟩
  have hs₀' := Ioo_subset_Icc_self hs₀
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := fun x t => f (x, t))
    (F' := fun x t => f₁ (x, t)) (bound := fun _ => C)
    (Metric.ball_mem_nhds s₀ hε) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [Metric.ball_mem_nhds s₀ hε] with x hx
    exact ((hslice x (hsub x hx)).mono huIoc).aestronglyMeasurable measurableSet_uIoc
  · exact ((hslice s₀ hs₀').mono (by rw [uIcc_of_le hab])).intervalIntegrable
  · exact ((hslice' s₀ hs₀').mono huIoc).aestronglyMeasurable measurableSet_uIoc
  · exact Filter.Eventually.of_forall fun t ht x hx => hC _ ⟨hsub x hx, huIoc ht⟩
  · exact Filter.Eventually.of_forall fun t ht x hx => hderiv x (hball hx) t (huIoc ht)

end SingularityLab.Analysis
