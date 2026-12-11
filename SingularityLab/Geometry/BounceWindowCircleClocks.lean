import SingularityLab.Geometry.BounceWindowSpacetime
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Order.Hom.Set

/-!
# Explicit primitive clocks and their actual inverses

The two densities are the concrete already-defined bounce densities.
The inverse is an actual real-line homeomorphism inverse, with a proved derivative interface;
this alone does not yet construct any complete geodesic or complete-test witness.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry.BounceWindow

open Set Filter Topology

noncomputable def integralClock (ρ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, ρ u

theorem integralClock_hasDerivAt {ρ : ℝ → ℝ} (hρ : Continuous ρ) (t : ℝ) :
    HasDerivAt (integralClock ρ) (ρ t) t :=
  (hρ.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem integralClock_surjective {ρ : ℝ → ℝ} (hρ : Continuous ρ) {C : ℝ}
    (hC : 0 < C) (hbound : ∀ t : ℝ, 1 ≤ C * ρ t) :
    Function.Surjective (integralClock ρ) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun u => C * integralClock ρ u) (C * ρ t) t :=
    fun t => (integralClock_hasDerivAt hρ t).const_mul C
  have hsurj := clock_surjective_of_deriv_ge_one hd hbound
  intro y
  obtain ⟨t, ht⟩ := hsurj (C * y)
  exact ⟨t, mul_left_cancel₀ hC.ne' ht⟩

noncomputable def integralClockHomeo (ρ : ℝ → ℝ) (hρ : Continuous ρ)
    (hpos : ∀ t : ℝ, 0 < ρ t) (C : ℝ) (hC : 0 < C)
    (hbound : ∀ t : ℝ, 1 ≤ C * ρ t) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (integralClock ρ)
    (strictMono_of_hasDerivAt_pos (integralClock_hasDerivAt hρ) hpos)
    (integralClock_surjective hρ hC hbound)).toHomeomorph

theorem integralClockHomeo_apply (ρ : ℝ → ℝ) (hρ : Continuous ρ)
    (hpos : ∀ t : ℝ, 0 < ρ t) (C : ℝ) (hC : 0 < C)
    (hbound : ∀ t : ℝ, 1 ≤ C * ρ t) (t : ℝ) :
    integralClockHomeo ρ hρ hpos C hC hbound t = integralClock ρ t := rfl

theorem integralClockHomeo_symm_hasDerivAt (ρ : ℝ → ℝ) (hρ : Continuous ρ)
    (hpos : ∀ t : ℝ, 0 < ρ t) (C : ℝ) (hC : 0 < C)
    (hbound : ∀ t : ℝ, 1 ≤ C * ρ t) (s : ℝ) :
    HasDerivAt (integralClockHomeo ρ hρ hpos C hC hbound).symm
      (ρ ((integralClockHomeo ρ hρ hpos C hC hbound).symm s))⁻¹ s := by
  let H := integralClockHomeo ρ hρ hpos C hC hbound
  apply HasDerivAt.of_local_left_inverse H.symm.continuous.continuousAt
    (integralClock_hasDerivAt hρ (H.symm s)) (hpos (H.symm s)).ne'
  exact Filter.Eventually.of_forall fun y => H.apply_symm_apply y

theorem continuous_timelikeDensity16 : Continuous (timelikeAffineDensity 16) := by
  have hA : Continuous (fun t : ℝ => Real.sqrt (1 + t ^ 2)) := by fun_prop
  have hB : Continuous (fun t : ℝ => Real.sqrt (1 + t ^ 2 + 16 ^ 2)) := by fun_prop
  exact hA.div hB (fun _ => (Real.sqrt_pos.mpr (by positivity)).ne')

theorem timelikeDensity16_pos (t : ℝ) : 0 < timelikeAffineDensity 16 t := by
  unfold timelikeAffineDensity
  positivity

theorem timelikeDensity16_scaled_lower (t : ℝ) :
    1 ≤ Real.sqrt 257 * timelikeAffineDensity 16 t := by
  have hD : 0 < Real.sqrt (1 + t ^ 2 + 16 ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcomp : Real.sqrt (1 + t ^ 2 + 16 ^ 2) ≤
      Real.sqrt 257 * Real.sqrt (1 + t ^ 2) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 257),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg t]
  unfold timelikeAffineDensity
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hD).mpr
  simpa only [one_mul] using hcomp

theorem continuous_nullDensity1 : Continuous (nullAffineDensity 1) := by
  unfold nullAffineDensity
  fun_prop

theorem nullDensity1_lower (t : ℝ) : 1 ≤ nullAffineDensity 1 t := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 + t ^ 2 by positivity)
  have hn := Real.sqrt_nonneg (1 + t ^ 2)
  have h : 1 ≤ Real.sqrt (1 + t ^ 2) := by nlinarith [sq_nonneg t]
  simpa only [nullAffineDensity, div_one] using h

theorem nullDensity1_pos (t : ℝ) : 0 < nullAffineDensity 1 t :=
  lt_of_lt_of_le zero_lt_one (nullDensity1_lower t)

noncomputable def timelikeClock16Homeo : ℝ ≃ₜ ℝ :=
  integralClockHomeo (timelikeAffineDensity 16) continuous_timelikeDensity16
    timelikeDensity16_pos (Real.sqrt 257) (by positivity) timelikeDensity16_scaled_lower

noncomputable def nullClock1Homeo : ℝ ≃ₜ ℝ :=
  integralClockHomeo (nullAffineDensity 1) continuous_nullDensity1
    nullDensity1_pos 1 one_pos (by simpa using nullDensity1_lower)

end SingularityLab.Geometry.BounceWindow
