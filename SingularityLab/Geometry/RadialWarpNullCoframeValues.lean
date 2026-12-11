import SingularityLab.Geometry.RadialWarpNullCoframes

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set ContinuousLinearMap
open Minkowski (E4 ev)

theorem circleSquare_nullCirclePoint (t θ : ℝ) :
    circleSquare (nullCirclePoint t θ) = Real.exp t ^ 2 := by
  calc
    _ = radiusSquare (nullCirclePoint t θ) := by
      simp [circleSquare, radiusSquare, nullCirclePoint, nullUnitPoint,
        Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]
    _ = Real.exp t ^ 2 := nullCirclePoint_radiusSquare t θ

theorem nullCirclePoint_mem_angularDomain (t θ : ℝ) :
    nullCirclePoint t θ ∈ angularDomain := by
  change 0 < circleSquare (nullCirclePoint t θ)
  rw [circleSquare_nullCirclePoint]
  positivity

theorem angularEtaCoefficient_nullCirclePoint (a : ℝ → ℝ) (t θ : ℝ) :
    angularEtaCoefficient a (nullCirclePoint t θ) = a t / Real.exp t ^ 2 := by
  simp only [angularEtaCoefficient, nullCirclePoint_cosmicTime,
    nullCirclePoint_radiusSquare, circleSquare_nullCirclePoint,
    Real.sqrt_sq (Real.exp_pos t).le]
  ring

theorem circleForm_self (z : E4) : circleForm z z = 0 := by
  rw [circleForm_apply]
  ring

theorem circleForm_nullCircleTangent (t θ : ℝ) :
    circleForm (nullCirclePoint t θ) (nullCircleTangent t θ) = Real.exp t ^ 2 := by
  calc
    _ = Real.exp t ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
      simp [circleForm_apply, nullCirclePoint, nullCircleTangent,
        nullUnitPoint, nullUnitTangent, Pi.smul_apply, smul_eq_mul]
      linear_combination Real.exp t ^ 2 * Real.sin_sq_add_cos_sq θ
    _ = Real.exp t ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

theorem circleForm_nullPointScreen (a : ℝ → ℝ) (t θ : ℝ) (i : Fin 2) :
    circleForm (nullCirclePoint t θ) (nullPointScreen a t i) = 0 := by
  fin_cases i <;> simp [circleForm_apply, nullPointScreen, nullScreenAxis, ev,
    nullCirclePoint, nullUnitPoint, Pi.smul_apply, smul_eq_mul]

theorem angularEta_nullCirclePoint (a : ℝ → ℝ) (t θ : ℝ) :
    angularEta a (nullCirclePoint t θ) (nullCirclePoint t θ) = 0 := by
  simp [angularEta, circleForm_self]

theorem angularEta_nullCircleTangent (a : ℝ → ℝ) (t θ : ℝ) :
    angularEta a (nullCirclePoint t θ) (nullCircleTangent t θ) = a t := by
  simp only [angularEta, smul_apply, smul_eq_mul, angularEtaCoefficient_nullCirclePoint,
    circleForm_nullCircleTangent]
  exact div_mul_cancel₀ _ (pow_ne_zero 2 (Real.exp_ne_zero t))

theorem angularEta_nullPointScreen (a : ℝ → ℝ) (t θ : ℝ) (i : Fin 2) :
    angularEta a (nullCirclePoint t θ) (nullPointScreen a t i) = 0 := by
  simp [angularEta, circleForm_nullPointScreen]

theorem angularEta_nullCircleVector (a : ℝ → ℝ) (t θ α β : ℝ) :
    angularEta a (nullCirclePoint t θ) (nullCircleVector t θ α β) = a t * β := by
  simp [nullCircleVector, map_add, map_smul, angularEta_nullCirclePoint,
    angularEta_nullCircleTangent, smul_eq_mul, mul_comm]

theorem angularEta_nullPointL (a : ℝ → ℝ) (t θ : ℝ) :
    angularEta a (nullCirclePoint t θ) (nullPointL a t θ) = -(Real.sqrt 2)⁻¹ * a t := by
  simp [nullPointL, map_smul, map_sub, angularEta_nullCirclePoint,
    angularEta_nullCircleTangent, smul_eq_mul] <;> ring

/-- General P/F vector first: the affine normalization is not silently reset to 1. -/
theorem doubleNullPlus_nullCircleVector (a : ℝ → ℝ) (t θ α β : ℝ) :
    doubleNullPlus a (nullCirclePoint t θ) (nullCircleVector t θ α β) =
      (Real.sqrt 2)⁻¹ * (α + a t * β) := by
  simp [doubleNullPlus, radialUForm_apply, nullCircleVector_radialU,
    angularEta_nullCircleVector, smul_eq_mul] <;> ring

theorem doubleNullMinus_nullCircleVector (a : ℝ → ℝ) (t θ α β : ℝ) :
    doubleNullMinus a (nullCirclePoint t θ) (nullCircleVector t θ α β) =
      (Real.sqrt 2)⁻¹ * (α - a t * β) := by
  simp [doubleNullMinus, radialUForm_apply, nullCircleVector_radialU,
    angularEta_nullCircleVector, smul_eq_mul]

theorem doubleNullPlus_nullPointK (a : ℝ → ℝ) (t θ : ℝ) (hA : a t ≠ 0) :
    doubleNullPlus a (nullCirclePoint t θ) (nullPointK a t θ) = 1 / a t := by
  rw [nullPointK, doubleNullPlus_nullCircleVector]
  have hs : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hA, hs] <;> nlinarith [hs2]

theorem doubleNullMinus_nullPointK (a : ℝ → ℝ) (t θ : ℝ) (hA : a t ≠ 0) :
    doubleNullMinus a (nullCirclePoint t θ) (nullPointK a t θ) = 0 := by
  rw [nullPointK, doubleNullMinus_nullCircleVector]
  have hs : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hA, hs] <;> ring

theorem doubleNullPlus_nullPointScreen (a : ℝ → ℝ) (t θ : ℝ) (i : Fin 2) :
    doubleNullPlus a (nullCirclePoint t θ) (nullPointScreen a t i) = 0 := by
  simp [doubleNullPlus, radialUForm_apply, nullPointScreen_u, angularEta_nullPointScreen]

theorem doubleNullMinus_nullPointScreen (a : ℝ → ℝ) (t θ : ℝ) (i : Fin 2) :
    doubleNullMinus a (nullCirclePoint t θ) (nullPointScreen a t i) = 0 := by
  simp [doubleNullMinus, radialUForm_apply, nullPointScreen_u, angularEta_nullPointScreen]

theorem doubleNullPlus_nullPointL (a : ℝ → ℝ) (t θ : ℝ) :
    doubleNullPlus a (nullCirclePoint t θ) (nullPointL a t θ) = 0 := by
  simp [doubleNullPlus, radialUForm_apply, nullPointL_u, angularEta_nullPointL]

theorem doubleNullMinus_nullPointL (a : ℝ → ℝ) (t θ : ℝ) :
    doubleNullMinus a (nullCirclePoint t θ) (nullPointL a t θ) = a t := by
  simp only [doubleNullMinus, smul_apply, sub_apply, smul_eq_mul,
    radialUForm_apply, nullPointL_u, angularEta_nullPointL]
  have hs : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hs] <;> nlinarith [congrArg (fun r : ℝ => r * a t) hs2]

/-- Along the already constructed actual complete null: no new clock/frame input. -/
theorem doubleNullPlus_actualVelocity {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t) (s : ℝ) :
    doubleNullPlus a (nullCircleCoords a ha hlower s) (nullCircleVelocity a ha hlower s) =
      1 / a (nullTime a ha hlower s) :=
  doubleNullPlus_nullPointK a _ _ (nullWarpPositive hlower _).ne'

theorem doubleNullMinus_actualVelocity {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t) (s : ℝ) :
    doubleNullMinus a (nullCircleCoords a ha hlower s) (nullCircleVelocity a ha hlower s) = 0 :=
  doubleNullMinus_nullPointK a _ _ (nullWarpPositive hlower _).ne'

end SingularityLab.Geometry.RadialWarp
