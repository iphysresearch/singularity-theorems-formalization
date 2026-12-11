import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
A real constructive smoothing engine: continuous
velocity is approximated by genuine C-infinity velocity with EXACTLY THE SAME
integral over the finite interval. Integrating it produces a C-infinity curve
with exact endpoints. No endpoint-smoothing existence provider is an input.
This block alone does NOT assert timelikeness or smooth all manifold corners;
those require the actual open timelike phase-tube and finite gluing proofs.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology MeasureTheory intervalIntegral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- GENUINE C-infinity approximation with preserved mean displacement. The
constant correction is small by an actual integral norm estimate, rather than
assuming the target endpoint is attained. -/
theorem c2_exists_smooth_velocity_same_integral {v : ℝ → E}
    (hv : Continuous v) {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    ∃ w : ℝ → E, ContDiff ℝ (⊤ : ℕ∞) w ∧
      (∫ t in a..b, w t) = ∫ t in a..b, v t ∧
      ∀ t : ℝ, ‖w t - v t‖ < ε := by
  let η : ℝ := ε / 3
  have hη : 0 < η := div_pos hε (by norm_num)
  obtain ⟨w₀, hw₀, happ, hsupp⟩ := hv.exists_contDiff_approx (⊤ : ℕ∞)
    (continuous_const : Continuous fun _ : ℝ => η) (fun _ => hη)
  let q : E := (b - a)⁻¹ • ∫ t in a..b, (v t - w₀ t)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hnormI : ‖∫ t in a..b, (v t - w₀ t)‖ ≤ η * (b - a) := by
    have hbound : ∀ t ∈ Set.uIoc a b, ‖v t - w₀ t‖ ≤ η := by
      intro t ht
      simpa only [dist_eq_norm, norm_sub_rev] using (happ t).le
    simpa only [abs_of_pos hba] using norm_integral_le_of_norm_le_const hbound
  have hq : ‖q‖ ≤ η := by
    dsimp only [q]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hba)]
    calc
      (b - a)⁻¹ * ‖∫ t in a..b, (v t - w₀ t)‖ ≤
          (b - a)⁻¹ * (η * (b - a)) :=
        mul_le_mul_of_nonneg_left hnormI (inv_pos.mpr hba).le
      _ = η := by field_simp
  refine ⟨fun t => w₀ t + q, hw₀.add contDiff_const, ?_, fun t => ?_⟩
  · rw [integral_add (hw₀.continuous.intervalIntegrable a b)
      (intervalIntegrable_const), intervalIntegral.integral_const]
    have hqI : (b - a) • q = ∫ t in a..b, (v t - w₀ t) := by
      dsimp only [q]
      rw [smul_smul, mul_inv_cancel₀ hba.ne', one_smul]
    rw [hqI, integral_sub (hv.intervalIntegrable a b) (hw₀.continuous.intervalIntegrable a b)]
    abel
  · have happrox : ‖w₀ t - v t‖ < η := by simpa only [dist_eq_norm] using happ t
    calc
      ‖(w₀ t + q) - v t‖ = ‖(w₀ t - v t) + q‖ := by congr 1; abel
      _ ≤ ‖w₀ t - v t‖ + ‖q‖ := norm_add_le _ _
      _ < η + η := add_lt_add_of_lt_of_le happrox hq
      _ < ε := by dsimp only [η]; linarith

/-- Explicit primitive, whose C-infinity regularity is proved below. -/
noncomputable def c2SmoothPrimitive (a : ℝ) (x₀ : E) (w : ℝ → E) (t : ℝ) : E :=
  x₀ + ∫ u in a..t, w u

theorem hasDerivAt_c2SmoothPrimitive {w : ℝ → E} (hw : Continuous w)
    (a : ℝ) (x₀ : E) (t : ℝ) :
    HasDerivAt (c2SmoothPrimitive a x₀ w) (w t) t := by
  exact (integral_hasDerivAt_right (hw.intervalIntegrable a t)
    (hw.continuousOn.stronglyMeasurableAtFilter isOpen_univ t (mem_univ _))
    hw.continuousAt).const_add x₀

theorem contDiff_c2SmoothPrimitive {w : ℝ → E} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (a : ℝ) (x₀ : E) : ContDiff ℝ (⊤ : ℕ∞) (c2SmoothPrimitive a x₀ w) := by
  apply contDiff_infty_iff_deriv.mpr
  have hd : deriv (c2SmoothPrimitive a x₀ w) = w :=
    funext fun t => (hasDerivAt_c2SmoothPrimitive hw.continuous a x₀ t).deriv
  exact ⟨fun t => (hasDerivAt_c2SmoothPrimitive hw.continuous a x₀ t).differentiableAt,
    by rw [hd]; exact hw⟩

@[simp] theorem c2SmoothPrimitive_left (a : ℝ) (x₀ : E) (w : ℝ → E) :
    c2SmoothPrimitive a x₀ w a = x₀ := by simp [c2SmoothPrimitive]

/-- Exact displacement transfer is an actual integral equality, not a field
requiring a nonexistent endpoint-preserving smoother. -/
theorem c2SmoothPrimitive_right_of_same_integral {a b : ℝ} {x₀ x₁ : E} {v w : ℝ → E}
    (hw : (∫ t in a..b, w t) = ∫ t in a..b, v t)
    (hv : (∫ t in a..b, v t) = x₁ - x₀) : c2SmoothPrimitive a x₀ w b = x₁ := by
  rw [c2SmoothPrimitive, hw, hv]
  abel

end SingularityLab.Geometry
