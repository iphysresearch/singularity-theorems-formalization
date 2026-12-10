import SingularityLab.Geometry.C2Chart
import SingularityLab.Geometry.C2Bridge
import SingularityLab.Geometry.C2Example
import SingularityLab.Geometry.C3ShearDefs

/-!
# SG-18 control (strict `C²` target): the same `C³` shear, genuine non-smooth curvature

Target: the SG-17 strict control metric `StrictC2.metric` (`g = −dt² + a(t)²dx² + dy² + dz²`,
`a = 1 + |t|³`), whose field is exactly `C²` and not `C³`.  Coordinates: the same strict `C³`
shear `Φ` of `C3ShearDefs`.  All statements are derived from the general theorems of `C2Chart`:

* `pullback_e1e1`: `g'(t e₀)(e₁,e₁) = (1+|t|³)²`; `not_contDiffAt_three_pullback` : the actual
  pulled-back field is not `C³` at the origin (both inputs are strictly non-smooth).
* `c_isGeodesic`: the same curve `c(s) = (s,−h(s),0,0)` is a unit timelike affine geodesic of the
  actual pulled-back metric on `(−1,1) ∋ 0`, obtained from the geodesic transfer of the general
  theorem (its image is `StrictC2.gam`).
* `ricci_curve`: the actual Ricci contraction along `c` and its true velocity is
  `−6|s| / (1+|s|³)`; `continuous_ricci_curve` and `not_differentiableAt_ricci_curve` transport the
  SG-17 negative control through the actual Ricci covariance law.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

namespace ShearStrict

abbrev E4 := StrictC2.E4

/-- The strict `C²` target metric. -/
noncomputable abbrev target : LorentzMetricC2 E4 := StrictC2.metric

/-- The same shear as a `C³` chart map for the strict `C²` target. -/
noncomputable abbrev chart : target.ChartMapC3 where
  V := univ
  isOpen_V := isOpen_univ
  φ := Shear.Phi
  c3 := Shear.contDiff_Phi.contDiffOn
  maps := fun _ _ => mem_univ _
  invertible := fun y _ => Shear.phi_invertible y

theorem fderiv_Phi_zero (y u : E4) : (fderiv ℝ Shear.Phi y u) 0 = u 0 := by
  rw [Shear.fderiv_Phi, Shear.L_apply]
  simp [Shear.ev, StrictC2.ev]

theorem fderiv_Phi_one (y u : E4) :
    (fderiv ℝ Shear.Phi y u) 1 = u 1 + Shear.dh (y 0) * u 0 := by
  rw [Shear.fderiv_Phi, Shear.L_apply]
  simp [Shear.ev, StrictC2.ev]

theorem fderiv_Phi_two (y u : E4) : (fderiv ℝ Shear.Phi y u) 2 = u 2 := by
  rw [Shear.fderiv_Phi, Shear.L_apply]
  simp [Shear.ev, StrictC2.ev]

theorem fderiv_Phi_three (y u : E4) : (fderiv ℝ Shear.Phi y u) 3 = u 3 := by
  rw [Shear.fderiv_Phi, Shear.L_apply]
  simp [Shear.ev, StrictC2.ev]

/-- The complete bilinear formula of the actual pulled-back field. -/
theorem pullback_g_apply (y u v : E4) :
    chart.pullback.g y u v =
      -(u 0 * v 0) + StrictC2.a (y 0) ^ 2 * ((u 1 + Shear.dh (y 0) * u 0) *
        (v 1 + Shear.dh (y 0) * v 0)) + u 2 * v 2 + u 3 * v 3 := by
  rw [LorentzMetricC2.ChartMapC3.pullback_g]
  simp only [target, StrictC2.metric_g.1, StrictC2.g_apply]
  have h0 : (Shear.Phi y) 0 = y 0 := by
    show (y + (Shear.h (y 0)) • Shear.ev 1) 0 = y 0
    simp [Shear.ev, StrictC2.ev]
  simp only [h0, Shear.fderiv_Phi, Shear.L_apply]
  simp [Shear.ev, StrictC2.ev]

/-- **The `e₁e₁` reading is `(1+|t|³)²`**, which is `C²` but not `C³` at the origin. -/
theorem pullback_e1e1 (t : ℝ) :
    chart.pullback.g (t • (Shear.ev 0 : E4)) (Shear.ev 1) (Shear.ev 1) =
      (1 + |t| ^ 3) ^ 2 := by
  rw [pullback_g_apply]
  simp [Shear.ev, StrictC2.ev, StrictC2.a, Shear.dh, mul_comm, mul_left_comm]

/-- The actual pulled-back field is **not** `C³` at the origin. -/
theorem not_contDiffAt_three_pullback : ¬ ContDiffAt ℝ 3 chart.pullback.g 0 := by
  intro h
  have hline : ContDiff ℝ 3 (fun t : ℝ => t • (Shear.ev 0 : E4)) :=
    contDiff_id.smul_const (Shear.ev 0)
  have h0 : ContDiffAt ℝ 3 chart.pullback.g ((fun t : ℝ => t • (Shear.ev 0 : E4)) 0) := by
    simpa using h
  have hcomp : ContDiffAt ℝ 3 (fun t : ℝ => chart.pullback.g (t • (Shear.ev 0 : E4))) 0 := by
    have := h0.comp 0 hline.contDiffAt
    simpa [Function.comp_def] using this
  have h1 : ContDiffAt ℝ 3
      (fun t : ℝ => chart.pullback.g (t • (Shear.ev 0 : E4)) (Shear.ev 1) (Shear.ev 1)) 0 :=
    (hcomp.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have heq : (fun t : ℝ => chart.pullback.g (t • (Shear.ev 0 : E4)) (Shear.ev 1) (Shear.ev 1))
      = fun t : ℝ => 1 + 2 * |t| ^ 3 + t ^ 6 := by
    funext t
    rw [pullback_e1e1]
    have habs : |t| ^ 6 = t ^ 6 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_abs, ← pow_mul]
    rw [show (1 + |t| ^ 3) ^ 2 = 1 + 2 * |t| ^ 3 + |t| ^ 6 by ring, habs]
  rw [heq] at h1
  -- `1 + 2|t|³ + t⁶` is not `C³` at `0` (else `|t|³` would be).
  have h2 : ContDiffAt ℝ 3 (fun t : ℝ => 2 * |t| ^ 3 + t ^ 6) 0 := by
    have := h1.sub (contDiffAt_const (c := (1 : ℝ)))
    convert this using 1
    ext t
    ring
  have h3 : ContDiffAt ℝ 3 (fun t : ℝ => t ^ 6) 0 :=
    (contDiffAt_id.pow 6)
  have h4 : ContDiffAt ℝ 3 (fun t : ℝ => 2 * |t| ^ 3) 0 := by
    have := h2.sub h3
    simpa using this
  have h5 : ContDiffAt ℝ 3 (fun t : ℝ => |t| ^ 3) 0 := by
    have := h4.const_smul (1 / 2 : ℝ)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only [smul_eq_mul]; ring
  exact StrictC2.not_contDiffAt_absCube h5

/-! ### The control curve -/

theorem Phi_c_gam (s : ℝ) : chart.φ (Shear.c s) = StrictC2.gam s := by
  show Shear.Phi (Shear.c s) = StrictC2.gam s
  rw [Shear.Phi_c]
  simp [StrictC2.gam, Shear.ev, StrictC2.ev]

theorem gam_geodesic_Ioo : target.IsGeodesic StrictC2.gam (Ioo (-1) 1) := by
  have h := StrictC2.gam_isGeodesic_univ
  refine ⟨isOpen_Ioo, isPreconnected_Ioo, ⟨(0 : ℝ), by norm_num, by norm_num⟩,
    fun _ _ => mem_univ _, fun t _ => h.hasDerivAt t (mem_univ t),
    fun t _ => h.hasDerivAt_deriv t (mem_univ t)⟩

/-- **The same curve is an affine geodesic of the actual pulled-back strict-`C²` metric.** -/
theorem c_isGeodesic : chart.pullback.IsGeodesic Shear.c (Ioo (-1) 1) := by
  have hc2 : ContDiffOn ℝ 2 Shear.c (Ioo (-1 : ℝ) 1) :=
    (Shear.contDiff_c.of_le (by norm_num)).contDiffOn
  refine (chart.isGeodesic_iff isOpen_Ioo isPreconnected_Ioo
    ⟨(0 : ℝ), by norm_num, by norm_num⟩ (fun _ _ => mem_univ _) hc2).2 ?_
  have heq : (fun s => chart.φ (Shear.c s)) = StrictC2.gam := funext Phi_c_gam
  rw [heq]
  exact gam_geodesic_Ioo

/-- **The actual Ricci contraction along `c`** with the true velocity: `−6|s|/(1+|s|³)`. -/
theorem ricci_curve (s : ℝ) :
    chart.pullback.ricci (Shear.c s) (deriv Shear.c s) (deriv Shear.c s) =
      -(6 * |s|) / (1 + |s| ^ 3) := by
  have hy : Shear.c s ∈ chart.V := mem_univ _
  rw [LorentzMetricC2.ChartMapC3.ricci_pullback chart hy]
  have h1 : fderiv ℝ chart.φ (Shear.c s) (deriv Shear.c s) = StrictC2.ev 0 := by
    show fderiv ℝ Shear.Phi (Shear.c s) (deriv Shear.c s) = StrictC2.ev 0
    rw [Shear.deriv_Phi_at_c]
    simp [Shear.ev, StrictC2.ev]
  have h2 : chart.φ (Shear.c s) = StrictC2.gam s := Phi_c_gam s
  rw [h1, h2]
  have hg : StrictC2.gam s = s • (StrictC2.ev 0 : E4) := rfl
  rw [hg, StrictC2.ricci_line]

theorem continuous_ricci_curve :
    Continuous fun s : ℝ => chart.pullback.ricci (Shear.c s) (deriv Shear.c s) (deriv Shear.c s) := by
  have heq : (fun s : ℝ => chart.pullback.ricci (Shear.c s) (deriv Shear.c s) (deriv Shear.c s))
      = fun s => -(6 * |s|) / (1 + |s| ^ 3) := funext ricci_curve
  rw [heq]
  exact ((continuous_const.mul continuous_abs).neg).div
    (continuous_const.add (continuous_abs.pow 3)) fun t => (StrictC2.a_pos t).ne'

/-- The actual Ricci contraction is **not differentiable at `0`** (transport of the SG-17
negative control through the actual covariance law). -/
theorem not_differentiableAt_ricci_curve :
    ¬ DifferentiableAt ℝ
      (fun s : ℝ => chart.pullback.ricci (Shear.c s) (deriv Shear.c s) (deriv Shear.c s)) 0 := by
  intro h
  have heq : (fun s : ℝ => chart.pullback.ricci (Shear.c s) (deriv Shear.c s) (deriv Shear.c s))
      = fun s => StrictC2.metric.ricci (s • (StrictC2.ev 0 : E4)) (StrictC2.ev 0) (StrictC2.ev 0)
      := by
    funext s
    rw [ricci_curve, StrictC2.ricci_line]
  rw [heq] at h
  exact StrictC2.not_differentiableAt_ricci_line h

end ShearStrict

end SingularityLab.Geometry
