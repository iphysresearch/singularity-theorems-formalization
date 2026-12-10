-- Promoted FK analytic candidate; kernel acceptance is recorded separately.
import SingularityLab.Geometry.FK20BetaEndpointsNorms
import SingularityLab.MatrixODE.TidalBoundedCutoff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Production proof layer. Explicit C-infinity compact trial construction, root only.
The earlier Beta module import is an intended promotion name.
This file does not assume any of the desired integral limits.
-/
set_option autoImplicit false
noncomputable section
namespace SingularityLab.FK20Beta.Smooth
open Set Filter Topology MeasureTheory MatrixODE

noncomputable def epsilon (n : ℕ) : ℝ := (1 / 8 : ℝ) * (1 / ((n : ℝ) + 1))

theorem epsilon_pos (n : ℕ) : 0 < epsilon n := by unfold epsilon; positivity

theorem epsilon_le (n : ℕ) : epsilon n ≤ 1 / 8 := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(show 0≤(n:ℝ) from Nat.cast_nonneg n)]
  have h := one_div_le_one_div_of_le zero_lt_one hn
  unfold epsilon
  nlinarith

theorem epsilon_tendsto_zero : Tendsto epsilon atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (1/8:ℝ)*(1/((n:ℝ)+1))) atTop (𝓝 0)
  simpa only [mul_zero] using
    (tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))

noncomputable def density (m n : ℕ) (t : ℝ) : ℝ :=
  weight m t * tidalBoundedStep (t / epsilon n) *
    tidalBoundedStep ((1 - t) / epsilon n)

theorem density_contDiff (m n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (density m n) := by
  unfold density
  exact ((weight_contDiff m).mul (tidalBoundedStep_contDiff.comp (by fun_prop))).mul
    (tidalBoundedStep_contDiff.comp (by fun_prop))

theorem density_zero_left (m n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    density m n t = 0 := by
  unfold density
  rw [tidalBoundedStep_zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg ht (epsilon_pos n).le)]
  ring

theorem density_zero_right (m n : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    density m n t = 0 := by
  unfold density
  have hr : (1-t)/epsilon n ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (epsilon_pos n).le
  rw [show tidalBoundedStep ((1-t)/epsilon n)=0 from tidalBoundedStep_zero_of_nonpos hr]
  ring

theorem density_nonneg {m n : ℕ} {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 ≤ density m n t := by
  have hw : 0 ≤ weight m t :=
    mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg (sub_nonneg.mpr ht.2) _)
  exact mul_nonneg (mul_nonneg hw (tidalBoundedStep_bounds _).1)
    (tidalBoundedStep_bounds _).1

theorem density_le_weight {m n : ℕ} {t : ℝ} (ht : t ∈ Icc 0 1) :
    density m n t ≤ weight m t := by
  have hw : 0 ≤ weight m t :=
    mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg (sub_nonneg.mpr ht.2) _)
  have h1 := tidalBoundedStep_bounds (t / epsilon n)
  have h2 := tidalBoundedStep_bounds ((1 - t) / epsilon n)
  unfold density
  have h := mul_le_mul_of_nonneg_left h1.2 hw
  have h' := mul_le_mul_of_nonneg_left h2.2 (mul_nonneg hw h1.1)
  nlinarith

theorem density_center (m n : ℕ) {t : ℝ} (ht : t ∈ Icc (1 / 4) (3 / 4)) :
    density m n t = weight m t := by
  have hL : (1 : ℝ) ≤ t / epsilon n :=
    (le_div_iff₀ (epsilon_pos n)).2 (by linarith [epsilon_le n, ht.1])
  have hR : (1 : ℝ) ≤ (1 - t) / epsilon n :=
    (le_div_iff₀ (epsilon_pos n)).2 (by linarith [epsilon_le n, ht.2])
  simp [density, tidalBoundedStep_one_of_one_le hL,
    tidalBoundedStep_one_of_one_le hR]

noncomputable def centerMass (m : ℕ) : ℝ :=
  ∫ t in (1 / 4 : ℝ)..(3 / 4), weight m t
noncomputable def smoothMass (m n : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, density m n t

theorem centerMass_pos (m : ℕ) : 0 < centerMass m := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    ((weight_contDiff m).continuous.intervalIntegrable _ _)
  · intro t ht
    exact weight_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · norm_num

theorem smoothMass_lower (m n : ℕ) : centerMass m ≤ smoothMass m n := by
  have hc := (density_contDiff m n).continuous
  have hL : 0 ≤ ∫ t in (0 : ℝ)..(1 / 4), density m n t :=
    intervalIntegral.integral_nonneg (by norm_num)
      (fun t ht => density_nonneg ⟨ht.1, by linarith [ht.2]⟩)
  have hR : 0 ≤ ∫ t in (3 / 4 : ℝ)..1, density m n t :=
    intervalIntegral.integral_nonneg (by norm_num)
      (fun t ht => density_nonneg ⟨by linarith [ht.1], ht.2⟩)
  have hC : (∫ t in (1 / 4 : ℝ)..(3 / 4), density m n t) = centerMass m := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    exact density_center m n ht
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (1 / 4))
    (hc.intervalIntegrable (μ := volume) (1 / 4) (3 / 4))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (3 / 4))
    (hc.intervalIntegrable (μ := volume) (3 / 4) 1)
  unfold smoothMass
  linarith

theorem smoothMass_pos (m n : ℕ) : 0 < smoothMass m n :=
  (centerMass_pos m).trans_le (smoothMass_lower m n)

noncomputable def smoothProfile (m n : ℕ) (t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..t, density m n x) / smoothMass m n

theorem smoothProfile_hasDerivAt (m n : ℕ) (t : ℝ) :
    HasDerivAt (smoothProfile m n) (density m n t / smoothMass m n) t :=
  (((density_contDiff m n).continuous.integral_hasStrictDerivAt 0 t).hasDerivAt).div_const _

theorem smoothProfile_deriv (m n : ℕ) :
    deriv (smoothProfile m n) = fun t => density m n t / smoothMass m n :=
  funext fun t => (smoothProfile_hasDerivAt m n t).deriv

theorem smoothProfile_contDiff (m n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothProfile m n) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t => (smoothProfile_hasDerivAt m n t).differentiableAt, ?_⟩
  rw [smoothProfile_deriv]
  exact (density_contDiff m n).div_const _

theorem smoothProfile_zero_of_nonpos (m n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    smoothProfile m n t = 0 := by
  have h : (∫ x in (0 : ℝ)..t, density m n x) = 0 := by
    calc
      _ = ∫ _ : ℝ in (0 : ℝ)..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_ge ht] at hx
        exact density_zero_left m n hx.2
      _ = 0 := by simp
  simp [smoothProfile, h]

theorem smoothProfile_one_of_one_le (m n : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    smoothProfile m n t = 1 := by
  have hc := (density_contDiff m n).continuous
  have hzero : (∫ x in (1 : ℝ)..t, density m n x) = 0 := by
    calc
      _ = ∫ _ : ℝ in (1 : ℝ)..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le ht] at hx
        exact density_zero_right m n hx.1
      _ = 0 := by simp
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 1) (hc.intervalIntegrable (μ := volume) 1 t)
  have hmass : (∫ x in (0 : ℝ)..t, density m n x) = smoothMass m n := by
    rw [← hsplit, hzero, add_zero]
    rfl
  rw [smoothProfile, hmass, div_self (smoothMass_pos m n).ne']

theorem smoothProfile_zero (m n : ℕ) : smoothProfile m n 0 = 0 :=
  smoothProfile_zero_of_nonpos m n le_rfl
theorem smoothProfile_one (m n : ℕ) : smoothProfile m n 1 = 1 :=
  smoothProfile_one_of_one_le m n le_rfl

theorem smoothProfile_bounds (m n : ℕ) (t : ℝ) :
    0 ≤ smoothProfile m n t ∧ smoothProfile m n t ≤ 1 := by
  by_cases ht0 : t ≤ 0
  · rw [smoothProfile_zero_of_nonpos m n ht0]
    norm_num
  by_cases ht1 : 1 ≤ t
  · rw [smoothProfile_one_of_one_le m n ht1]
    norm_num
  have ht : t ∈ Icc 0 1 := ⟨(lt_of_not_ge ht0).le, (lt_of_not_ge ht1).le⟩
  have hc := (density_contDiff m n).continuous
  have hL : 0 ≤ ∫ x in (0 : ℝ)..t, density m n x :=
    intervalIntegral.integral_nonneg ht.1 fun x hx =>
      density_nonneg ⟨hx.1, hx.2.trans ht.2⟩
  have hR : 0 ≤ ∫ x in t..(1 : ℝ), density m n x :=
    intervalIntegral.integral_nonneg ht.2 fun x hx =>
      density_nonneg ⟨ht.1.trans hx.1, hx.2⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 t) (hc.intervalIntegrable (μ := volume) t 1)
  unfold smoothProfile
  refine ⟨div_nonneg hL (smoothMass_pos m n).le,
    (div_le_one (smoothMass_pos m n)).2 ?_⟩
  unfold smoothMass
  linarith

/-- The whole smooth trial is an actual product, so smoothness at zero
is automatic; it does not require differentiating a piecewise definition. -/
noncomputable def smoothTrial (m n : ℕ) (u v t : ℝ) : ℝ :=
  smoothProfile m n (1 + t / v) * smoothProfile m n (1 - t / u)

theorem smoothTrial_contDiff (m n : ℕ) (u v : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothTrial m n u v) := by
  unfold smoothTrial
  exact ((smoothProfile_contDiff m n).comp (by fun_prop)).mul
    ((smoothProfile_contDiff m n).comp (by fun_prop))

theorem smoothTrial_zero (m n : ℕ) (u v : ℝ) :
    smoothTrial m n u v 0 = 1 := by simp [smoothTrial, smoothProfile_one]

theorem smoothTrial_bounds (m n : ℕ) (u v t : ℝ) :
    0 ≤ smoothTrial m n u v t ∧ smoothTrial m n u v t ≤ 1 := by
  have hL := smoothProfile_bounds m n (1 + t / v)
  have hR := smoothProfile_bounds m n (1 - t / u)
  unfold smoothTrial
  exact ⟨mul_nonneg hL.1 hR.1, mul_le_one₀ hL.2 hR.1 hR.2⟩

theorem smoothTrial_zero_left (m n : ℕ) {u v t : ℝ} (hv : 0 < v) (ht : t ≤ -v) :
    smoothTrial m n u v t = 0 := by
  have harg : 1 + t / v ≤ 0 := by
    have hdiv : t / v ≤ -1 := (div_le_iff₀ hv).2 (by nlinarith)
    linarith
  simp [smoothTrial, smoothProfile_zero_of_nonpos m n harg]

theorem smoothTrial_zero_right (m n : ℕ) {u v t : ℝ} (hu : 0 < u) (ht : u ≤ t) :
    smoothTrial m n u v t = 0 := by
  have harg : 1 - t / u ≤ 0 := by
    have hdiv : 1 ≤ t / u := (le_div_iff₀ hu).2 (by simpa using ht)
    linarith
  simp [smoothTrial, smoothProfile_zero_of_nonpos m n harg]

theorem smoothTrial_tsupport (m n : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    tsupport (smoothTrial m n u v) ⊆ Icc (-v) u := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra hn
  simp only [mem_Icc, not_and_or, not_le] at hn
  rcases hn with hl | hr
  · exact ht (smoothTrial_zero_left m n hv hl.le)
  · exact ht (smoothTrial_zero_right m n hu hr.le)

theorem smoothTrial_hasCompactSupport (m n : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    HasCompactSupport (smoothTrial m n u v) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (smoothTrial_tsupport m n hu hv)

theorem smoothTrial_tsupport_interior (m n : ℕ) {u v tau tau0 : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hut : u < tau) (hvt : v < tau0) :
    tsupport (smoothTrial m n u v) ⊆ Ioo (-tau0) tau := by
  intro t ht
  have h := smoothTrial_tsupport m n hu hv ht
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

end SingularityLab.FK20Beta.Smooth
