import SingularityLab.Geometry.BounceWindowCircleClocks
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Actual inverse-clock time functions for the explicit two retained circle curves. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry.BounceWindow

open Set Filter Topology

inductive CircleKind where
  | timelike
  | null

def circleMomentum : CircleKind → ℝ | .timelike => 16 | .null => 1
def circleEnergy : CircleKind → ℝ | .timelike => 1 | .null => 0
noncomputable def circleDensity : CircleKind → ℝ → ℝ
  | .timelike => timelikeAffineDensity 16
  | .null => nullAffineDensity 1
noncomputable def circleClock : CircleKind → ℝ ≃ₜ ℝ
  | .timelike => timelikeClock16Homeo
  | .null => nullClock1Homeo
noncomputable def circleTime (k : CircleKind) : ℝ → ℝ := (circleClock k).symm
noncomputable def circleLapse (k : CircleKind) (t : ℝ) : ℝ := (circleDensity k t)⁻¹
noncomputable def circleTimeVelocity (k : CircleKind) (s : ℝ) : ℝ :=
  circleLapse k (circleTime k s)

theorem circleDensity_pos (k : CircleKind) (t : ℝ) : 0 < circleDensity k t := by
  cases k
  · exact timelikeDensity16_pos t
  · exact nullDensity1_pos t

theorem circleLapse_pos (k : CircleKind) (t : ℝ) : 0 < circleLapse k t :=
  inv_pos.mpr (circleDensity_pos k t)

theorem circleTime_hasDerivAt (k : CircleKind) (s : ℝ) :
    HasDerivAt (circleTime k) (circleTimeVelocity k s) s := by
  cases k
  · exact integralClockHomeo_symm_hasDerivAt _ continuous_timelikeDensity16
      timelikeDensity16_pos _ (by positivity) timelikeDensity16_scaled_lower s
  · exact integralClockHomeo_symm_hasDerivAt _ continuous_nullDensity1
      nullDensity1_pos _ one_pos (by simpa using nullDensity1_lower) s

theorem circleTime_zero (k : CircleKind) : circleTime k 0 = 0 := by
  have h : circleClock k 0 = 0 := by
    cases k <;> simp [circleClock, timelikeClock16Homeo, nullClock1Homeo,
      integralClockHomeo_apply, integralClock]
  have hi := (circleClock k).symm_apply_apply 0
  rwa [h] at hi

theorem circleLapse_sq (k : CircleKind) (t : ℝ) :
    circleLapse k t ^ 2 = circleEnergy k + circleMomentum k ^ 2 / (1 + t ^ 2) := by
  have hA0 : 1 + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
  cases k
  · change ((Real.sqrt (1 + t ^ 2) / Real.sqrt (1 + t ^ 2 + 16 ^ 2))⁻¹) ^ 2 =
      1 + 16 ^ 2 / (1 + t ^ 2)
    rw [inv_div, div_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + t ^ 2 + 16 ^ 2),
      Real.sq_sqrt (by positivity : 0 ≤ 1 + t ^ 2)]
    field_simp [hA0]
  · change ((Real.sqrt (1 + t ^ 2) / 1)⁻¹) ^ 2 = 0 + 1 ^ 2 / (1 + t ^ 2)
    simp only [div_one, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + t ^ 2),
      one_pow, zero_add, one_div]

theorem circleLapse_differentiableAt (k : CircleKind) (t : ℝ) :
    DifferentiableAt ℝ (circleLapse k) t := by
  cases k
  · change DifferentiableAt ℝ (fun u =>
      (Real.sqrt (1 + u ^ 2) / Real.sqrt (1 + u ^ 2 + 16 ^ 2))⁻¹) t
    fun_prop (disch := positivity)
  · change DifferentiableAt ℝ (fun u => (Real.sqrt (1 + u ^ 2) / 1)⁻¹) t
    fun_prop (disch := positivity)

theorem circleLapse_hasDerivAt (k : CircleKind) (t : ℝ) :
    HasDerivAt (circleLapse k)
      (-(circleMomentum k ^ 2 * t) / ((1 + t ^ 2) ^ 2 * circleLapse k t)) t := by
  have hA0 : 1 + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hF0 : circleLapse k t ≠ 0 := (circleLapse_pos k t).ne'
  have hF := (circleLapse_differentiableAt k t).hasDerivAt
  have hA := ((hasDerivAt_id t).pow 2).const_add 1
  have hE : HasDerivAt (fun u : ℝ => circleEnergy k + circleMomentum k ^ 2 / (1 + u ^ 2))
      (-(2 * circleMomentum k ^ 2 * t) / (1 + t ^ 2) ^ 2) t := by
    have h := ((hasDerivAt_const t (circleMomentum k ^ 2)).div hA hA0).const_add (circleEnergy k)
    convert h using 1 <;> first | rfl | (norm_num; ring)
  have heq : (fun u => circleLapse k u ^ 2) =
      (fun u => circleEnergy k + circleMomentum k ^ 2 / (1 + u ^ 2)) :=
    funext (circleLapse_sq k)
  have hleft : HasDerivAt (fun u => circleLapse k u ^ 2)
      (2 * circleLapse k t * deriv (circleLapse k) t) t := by
    convert hF.pow 2 using 1 <;> first | rfl | norm_num
  rw [heq] at hleft
  have he : 2 * circleLapse k t * deriv (circleLapse k) t =
      -(2 * circleMomentum k ^ 2 * t) / (1 + t ^ 2) ^ 2 := by
    simpa using hleft.unique hE
  refine hF.congr_deriv ?_
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero 2 hA0) hF0)).mpr
  field_simp [hA0] at he
  nlinarith [he]

theorem circleTimeVelocity_hasDerivAt (k : CircleKind) (s : ℝ) :
    HasDerivAt (circleTimeVelocity k)
      (-(circleMomentum k ^ 2 * circleTime k s) / (1 + circleTime k s ^ 2) ^ 2) s := by
  have h := (circleLapse_hasDerivAt k (circleTime k s)).comp s (circleTime_hasDerivAt k s)
  refine h.congr_deriv ?_
  dsimp [circleTimeVelocity]
  field_simp [(circleLapse_pos k (circleTime k s)).ne',
    (show 1 + circleTime k s ^ 2 ≠ 0 from ne_of_gt (by positivity))]

noncomputable def circleCosmicSpeed : CircleKind → ℝ → ℝ
  | .timelike => candidateSpeed 16
  | .null => fun t => (Real.sqrt (1 + t ^ 2))⁻¹
noncomputable def circleCosmicAngle (k : CircleKind) : ℝ → ℝ :=
  integralClock (circleCosmicSpeed k)
noncomputable def circleAngle (k : CircleKind) (s : ℝ) : ℝ :=
  circleCosmicAngle k (circleTime k s)
noncomputable def circleAngularVelocity (k : CircleKind) (s : ℝ) : ℝ :=
  circleMomentum k / (1 + circleTime k s ^ 2)

theorem continuous_circleCosmicSpeed (k : CircleKind) : Continuous (circleCosmicSpeed k) := by
  cases k
  · exact continuous_candidateSpeed 16
  · change Continuous (fun t : ℝ => (Real.sqrt (1 + t ^ 2))⁻¹)
    have h : Continuous (fun t : ℝ => Real.sqrt (1 + t ^ 2)) := by fun_prop
    exact h.inv₀ (fun _ => (Real.sqrt_pos.mpr (by positivity)).ne')

theorem circleCosmicSpeed_even (k : CircleKind) (t : ℝ) :
    circleCosmicSpeed k (-t) = circleCosmicSpeed k t := by
  cases k <;> simp [circleCosmicSpeed, candidateSpeed]

theorem circleCosmicAngle_hasDerivAt (k : CircleKind) (t : ℝ) :
    HasDerivAt (circleCosmicAngle k) (circleCosmicSpeed k t) t :=
  integralClock_hasDerivAt (continuous_circleCosmicSpeed k) t

theorem circleCosmicAngle_zero (k : CircleKind) : circleCosmicAngle k 0 = 0 := by
  simp [circleCosmicAngle, integralClock]

theorem circleCosmicAngle_neg (k : CircleKind) (t : ℝ) :
    circleCosmicAngle k (-t) = -circleCosmicAngle k t := by
  have hd (u : ℝ) : HasDerivAt (fun x => circleCosmicAngle k (-x) + circleCosmicAngle k x) 0 u := by
    have h := ((circleCosmicAngle_hasDerivAt k (-u)).comp u (hasDerivAt_neg u)).add
      (circleCosmicAngle_hasDerivAt k u)
    refine h.congr_deriv ?_
    rw [circleCosmicSpeed_even]
    ring
  have he := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t 0
  simp only [neg_zero, circleCosmicAngle_zero, zero_add] at he
  linarith

theorem circleCosmicSpeed_mul_lapse (k : CircleKind) (t : ℝ) :
    circleCosmicSpeed k t * circleLapse k t = circleMomentum k / (1 + t ^ 2) := by
  have hA : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hB : Real.sqrt (1 + t ^ 2 + 16 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hA0 : 1 + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hs := Real.sq_sqrt (show 0 ≤ 1 + t ^ 2 by positivity)
  cases k <;>
    dsimp [circleCosmicSpeed, circleLapse, circleDensity, circleMomentum,
      candidateSpeed, timelikeAffineDensity, nullAffineDensity] <;>
    field_simp [hA, hB, hA0] <;> nlinarith [hs]

theorem circleAngle_hasDerivAt (k : CircleKind) (s : ℝ) :
    HasDerivAt (circleAngle k) (circleAngularVelocity k s) s := by
  have h := (circleCosmicAngle_hasDerivAt k (circleTime k s)).comp s (circleTime_hasDerivAt k s)
  refine h.congr_deriv ?_
  exact circleCosmicSpeed_mul_lapse k (circleTime k s)

theorem circleAngularVelocity_hasDerivAt (k : CircleKind) (s : ℝ) :
    HasDerivAt (circleAngularVelocity k)
      (-(2 * circleMomentum k * circleTime k s * circleTimeVelocity k s) /
        (1 + circleTime k s ^ 2) ^ 2) s := by
  have hA := ((circleTime_hasDerivAt k s).pow 2).const_add 1
  have h := (hasDerivAt_const s (circleMomentum k)).div hA
    (show 1 + circleTime k s ^ 2 ≠ 0 from ne_of_gt (by positivity))
  refine h.congr_deriv ?_
  norm_num
  ring

theorem circleCosmicSpeed_lower16 (k : CircleKind) (t : ℝ) :
    candidateSpeed 16 t ≤ circleCosmicSpeed k t := by
  cases k
  · exact le_rfl
  · have hA : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hB : 0 < Real.sqrt (1 + t ^ 2 + 16 ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hlo : (16 : ℝ) ≤ Real.sqrt (1 + t ^ 2 + 16 ^ 2) := by
      apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 16) hB.le).mp
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg t]
    change 16 / (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2 + 16 ^ 2)) ≤
      (Real.sqrt (1 + t ^ 2))⁻¹
    apply (div_le_iff₀ (mul_pos hA hB)).mpr
    calc
      (16 : ℝ) ≤ Real.sqrt (1 + t ^ 2 + 16 ^ 2) := hlo
      _ = (Real.sqrt (1 + t ^ 2))⁻¹ *
          (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2 + 16 ^ 2)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul]

theorem circleCosmicSpeed_le_one (k : CircleKind) (t : ℝ) : circleCosmicSpeed k t ≤ 1 := by
  cases k
  · exact candidateSpeed_le_one (by norm_num) t
  · have h : 1 ≤ Real.sqrt (1 + t ^ 2) := by
      simpa only [nullAffineDensity, div_one] using nullDensity1_lower t
    change (Real.sqrt (1 + t ^ 2))⁻¹ ≤ 1
    exact inv_le_one_of_one_le₀ h

theorem circleCosmicAngle_bounds (k : CircleKind) :
    (62 : ℝ) / 625 ≤ circleCosmicAngle k windowTime ∧
      circleCosmicAngle k windowTime ≤ (1 : ℝ) / 10 := by
  have hT : (0 : ℝ) ≤ windowTime := by norm_num [windowTime]
  have hInt := (continuous_circleCosmicSpeed k).intervalIntegrable (μ := MeasureTheory.volume) 0 windowTime
  constructor
  · calc
      (62 : ℝ) / 625 = ∫ _u in (0 : ℝ)..windowTime, (124 : ℝ) / 125 := by norm_num [windowTime]
      _ ≤ circleCosmicAngle k windowTime := intervalIntegral.integral_mono_on hT
        intervalIntegrable_const hInt fun u hu =>
          (candidateSpeed16_lower hu.1 hu.2).trans (circleCosmicSpeed_lower16 k u)
  · calc
      circleCosmicAngle k windowTime ≤ ∫ _u in (0 : ℝ)..windowTime, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hT hInt intervalIntegrable_const
          (fun u _ => circleCosmicSpeed_le_one k u)
      _ = (1 : ℝ) / 10 := by norm_num [windowTime]

theorem circleCosmicAngle_positive_cap (k : CircleKind) :
    capHeight < Real.sin (circleCosmicAngle k windowTime) := by
  obtain ⟨hlo, hhi⟩ := circleCosmicAngle_bounds k
  have hzero : 0 ≤ circleCosmicAngle k windowTime := by linarith
  have hcube := pow_le_pow_left₀ hzero hhi 3
  have hsin := Real.sin_ge_sub_cube hzero
  norm_num [capHeight] at *
  linarith

end SingularityLab.Geometry.BounceWindow
