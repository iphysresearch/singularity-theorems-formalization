import SingularityLab.Geometry.BounceWindowAverageIntegral
import SingularityLab.Geometry.BounceWindowCompleteCircles
import SingularityLab.Geometry.BounceWindowHeight
import SingularityLab.MatrixODE.AverageIntegralLimit
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The frozen universal timelike average on the actual bounce-window spacetime

The actual coordinate time of each complete unit future timelike geodesic supplies the
whole-line Jacobian. The positive total is transferred from the proved integrable scalar
density. The existing unit reduction restores all future timelike affine scales, and the
existing integral classification gives the original all-start plateau-limit condition.
No complete test family or curvature formula is supplied as a provider.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry.BounceWindow

open Set Filter Topology MeasureTheory MatrixODE
open Minkowski (E4)

/-- Positive clock velocity and the proved unit momentum identity fix the actual Jacobian. -/
theorem density_mul_positive_clock_velocity {p t v : ℝ}
    (hv : 0 < v) (hp : (1 + t ^ 2) * (v ^ 2 - 1) = p ^ 2) :
    timelikeAffineDensity p t * v = 1 := by
  have hA : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hD : 0 < Real.sqrt (1 + t ^ 2 + p ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs : (Real.sqrt (1 + t ^ 2) * v) ^ 2 =
      (Real.sqrt (1 + t ^ 2 + p ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [hp]
  have hm : Real.sqrt (1 + t ^ 2) * v = Real.sqrt (1 + t ^ 2 + p ^ 2) :=
    (sq_eq_sq₀ (mul_pos hA hv).le hD.le).1 hs
  calc
    _ = (Real.sqrt (1 + t ^ 2) * v) / Real.sqrt (1 + t ^ 2 + p ^ 2) := by
      unfold timelikeAffineDensity
      ring
    _ = 1 := by rw [hm, div_self hD.ne']

/-- The ordinary one-dimensional Jacobian theorem transports both integrability and total.
The exposed scalar L1 hypothesis is discharged for the explicit density by the next theorem. -/
theorem clock_jacobian_integrable_total {p : ℝ} {τ τ' : ℝ → ℝ}
    (hderiv : ∀ s, HasDerivAt τ (τ' s) s) (hpos : ∀ s, 0 < τ' s)
    (hsurj : Function.Surjective τ)
    (hjac : ∀ s, timelikeAffineDensity p (τ s) * τ' s = 1)
    (hL1 : Integrable (unitRicciDensity p)) :
    Integrable (fun s => rTL p (τ s)) ∧
      (∫ s, rTL p (τ s)) = ∫ t, unitRicciDensity p t := by
  let F : ℝ → ℝ := unitRicciDensity p
  have hinj : InjOn τ univ := (strictMono_of_hasDerivAt_pos hderiv hpos).injective.injOn
  have himage : τ '' univ = univ := by
    rw [image_univ, Set.range_eq_univ.mpr hsurj]
  have hpull : (fun s => |τ' s| • F (τ s)) = fun s => rTL p (τ s) := by
    funext s
    simp only [smul_eq_mul, abs_of_pos (hpos s)]
    dsimp [F, unitRicciDensity]
    calc
      _ = rTL p (τ s) * (timelikeAffineDensity p (τ s) * τ' s) := by ring
      _ = _ := by rw [hjac s, mul_one]
  have hL1' :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun s _ => (hderiv s).hasDerivWithinAt) hinj F).1
      (by simpa only [himage, integrableOn_univ] using hL1)
  have htotal := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun s _ => (hderiv s).hasDerivWithinAt) hinj F
  rw [hpull] at hL1' htotal
  refine ⟨by simpa only [integrableOn_univ] using hL1', ?_⟩
  simpa only [himage, setIntegral_univ] using htotal.symm

/-- Actual Ricci on every actual complete future unit geodesic is L1 with strictly positive
total. The momentum threshold is proved from this same curve's actual window membership. -/
theorem complete_unit_ricci_integrable_and_total_pos {γ : ℝ → E4}
    (hγ : metric.IsGeodesic γ univ)
    (hunit : ∀ s, g (γ s) (deriv γ s) (deriv γ s) = -1)
    (hfuture : ∀ s, 0 < deriv γ s 0) :
    Integrable (fun s => metric.ricci (γ s) (deriv γ s) (deriv γ s)) ∧
      0 < ∫ s, metric.ricci (γ s) (deriv γ s) (deriv γ s) := by
  let p := Real.sqrt (momentumSquared γ 0)
  have hpsq : p ^ 2 = momentumSquared γ 0 :=
    Real.sq_sqrt (momentumSquared_nonneg (hunit 0))
  have hp : 16 < p ^ 2 := by
    rw [hpsq]
    exact complete_unit_momentumSquared_gt_sixteen hγ hunit hfuture
  have hmomentum (s : ℝ) : (1 + (γ s 0) ^ 2) * ((deriv γ s 0) ^ 2 - 1) = p ^ 2 := by
    calc
      _ = momentumSquared γ 0 :=
        momentumSquared_const hγ (fun s _ => hunit s) (mem_univ s) (mem_univ 0)
      _ = _ := hpsq.symm
  have hjac : ∀ s, timelikeAffineDensity p (γ s 0) * deriv γ s 0 = 1 :=
    fun s => density_mul_positive_clock_velocity (hfuture s) (hmomentum s)
  have hprofile := clock_jacobian_integrable_total
    (fun s => hasDerivAt_time_coordinate hγ (mem_univ s)) hfuture
    (time_surjective_of_unit_complete hγ hunit hfuture) hjac (integrable_unitRicciDensity p)
  have heq : (fun s => metric.ricci (γ s) (deriv γ s) (deriv γ s)) =
      fun s => rTL p (γ s 0) := by
    funext s
    exact ricci_along_unit_geodesic_eq_rTL hγ (fun s _ => hunit s)
      (mem_univ 0) (mem_univ s)
  rw [heq]
  refine ⟨hprofile.1, ?_⟩
  rw [hprofile.2]
  exact unitRicciDensity_integral_pos hp

theorem complete_unit_ricA_integrable_and_total_pos {G : ℝ → Window}
    (hG : spacetime.IsSpacetimeGeodesic G univ)
    (hT : ∀ s, spacetime.TCone (G s) (vel (E := E4) G s))
    (hunit : ∀ s, spacetime.gA G (vel G) (vel G) s = -1) :
    Integrable (spacetime.ricA G) ∧ 0 < ∫ s, spacetime.ricA G s := by
  let γ : ℝ → E4 := fun s => (G s : E4)
  have hγ : metric.IsGeodesic γ univ := spacetime_geodesic_iff.1 hG
  have hunit' : ∀ s, g (γ s) (deriv γ s) (deriv γ s) = -1 := by
    intro s
    exact hunit s
  have hfuture : ∀ s, 0 < deriv γ s 0 := by
    intro s
    simpa only [spacetime_vel] using
      (spacetime_isFutureVec_iff (G s) (vel (E := E4) G s)).1 (hT s).2
  exact complete_unit_ricci_integrable_and_total_pos hγ hunit' hfuture

/-- The original universal condition, including every complete future timelike affine scale
and every center in the frozen plateau-limit definition. -/
theorem spacetime_timelikePlateauAverage : spacetime.TimelikePlateauAverage := by
  apply spacetime.timelikePlateauAverage_iff_unit.2
  intro G hG hT hunit
  obtain ⟨hL1, hpos⟩ := complete_unit_ricA_integrable_and_total_pos hG hT hunit
  exact (plateauAverageNonneg_iff hL1).2 hpos.le

/-- The exact frozen New package on the one actual window spacetime. -/
theorem spacetime_newFixed : P07PlusSpec.NewFixed spacetime :=
  ⟨spacetime_timelikePlateauAverage, spacetime_nullHalfLinePlateauAverage⟩

/-- Actual negative Ricci and its frozen average compensation occur on the same explicit
complete timelike circle. Neither curve-existence nor compensation is spliced across models. -/
theorem completeTimelikeCircle_compensation : P07PlusSpec.P07PlusTimelikeCompensation spacetime := by
  refine ⟨completeCircle .timelike, completeTimelikeCircle_line, ?_, ?_⟩
  · exact ⟨0, by rw [completeTimelikeCircle_ricci_zero]; norm_num⟩
  · exact spacetime_timelikePlateauAverage _ completeTimelikeCircle_line.1
      completeTimelikeCircle_line.2

end SingularityLab.Geometry.BounceWindow
