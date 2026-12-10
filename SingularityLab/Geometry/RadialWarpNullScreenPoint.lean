import SingularityLab.Geometry.RadialWarpNullRicci

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set ContinuousLinearMap
open Minkowski (E4 ev)

/-- The two actual transverse coordinate axes, not an assumed screen. -/
def nullScreenAxis (i : Fin 2) : E4 := ev ⟨i.val + 2, by omega⟩
noncomputable def nullPointScreen (a : ℝ → ℝ) (t : ℝ) (i : Fin 2) : E4 :=
  (Real.exp t / a t) • nullScreenAxis i
noncomputable def nullPointK (a : ℝ → ℝ) (t θ : ℝ) : E4 :=
  nullCircleVector t θ (Real.sqrt 2 * a t)⁻¹ ((Real.sqrt 2 * a t)⁻¹ / a t)
noncomputable def nullPointL (a : ℝ → ℝ) (t θ : ℝ) : E4 :=
  (Real.sqrt 2)⁻¹ • (a t • nullCirclePoint t θ - nullCircleTangent t θ)
noncomputable def nullPointTidalScalar (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 + deriv a t ^ 2 - a t * deriv (deriv a) t) / (2 * a t ^ 4)

theorem nullPointScreen_u (a : ℝ → ℝ) (t θ : ℝ) (i : Fin 2) :
    radialU (nullCirclePoint t θ) (nullPointScreen a t i) = 0 := by
  fin_cases i <;> simp [radialU, edot, nullPointScreen, nullScreenAxis,
    nullCirclePoint, nullUnitPoint, ev, Fin.sum_univ_four, smul_eq_mul]

theorem nullPointScreen_q (a : ℝ → ℝ) (t θ : ℝ) (hA : a t ≠ 0) (i j : Fin 2) :
    angularQ (nullCirclePoint t θ) (nullPointScreen a t i) (nullPointScreen a t j) =
      (if i = j then 1 else 0) / a t ^ 2 := by
  have he : Real.exp t ≠ 0 := Real.exp_ne_zero t
  rw [angularQ, nullPointScreen_u, nullPointScreen_u, nullCirclePoint_radiusSquare]
  fin_cases i <;> fin_cases j <;>
    simp [edot, nullPointScreen, nullScreenAxis, ev, Fin.sum_univ_four, smul_eq_mul] <;>
    field_simp [hA, he] <;> ring

theorem nullPointScreen_q_tangent (a : ℝ → ℝ) (t θ : ℝ) (i : Fin 2) :
    angularQ (nullCirclePoint t θ) (nullPointScreen a t i) (nullCircleTangent t θ) = 0 := by
  rw [angularQ, nullPointScreen_u]
  fin_cases i <;> simp [edot, nullPointScreen, nullScreenAxis,
    nullCircleTangent, nullUnitTangent, ev, Fin.sum_univ_four, smul_eq_mul]

theorem nullPointScreen_g (a : ℝ → ℝ) (t θ : ℝ) (hA : a t ≠ 0) (i j : Fin 2) :
    g a (nullCirclePoint t θ) (nullPointScreen a t i) (nullPointScreen a t j) =
      if i = j then 1 else 0 := by
  rw [g_eq_radial_angular, nullPointScreen_q a t θ hA, nullPointScreen_u, nullPointScreen_u]
  simp only [warpValue, nullCirclePoint_cosmicTime]
  field_simp [hA] <;> simp

theorem nullPointScreen_q_k (a : ℝ → ℝ) (t θ : ℝ) (i : Fin 2) :
    angularQ (nullCirclePoint t θ) (nullPointScreen a t i) (nullPointK a t θ) = 0 := by
  rw [angularQ_symm, nullPointK, nullCircleVector_angular_left]
  rw [angularQ_radial (nullCirclePoint_mem_domain t θ)]
  rw [angularQ_symm _ (nullCircleTangent t θ), nullPointScreen_q_tangent]
  ring

theorem nullPointScreen_g_k (a : ℝ → ℝ) (t θ : ℝ) (i : Fin 2) :
    g a (nullCirclePoint t θ) (nullPointScreen a t i) (nullPointK a t θ) = 0 := by
  rw [g_eq_radial_angular, nullPointScreen_q_k, nullPointScreen_u]
  ring

theorem nullPointScreen_g_l (a : ℝ → ℝ) (t θ : ℝ) (i : Fin 2) :
    g a (nullCirclePoint t θ) (nullPointScreen a t i) (nullPointL a t θ) = 0 := by
  simp only [nullPointL, map_smul, map_sub, _root_.smul_apply, _root_.sub_apply, smul_eq_mul]
  rw [g_eq_radial_angular, g_eq_radial_angular, nullPointScreen_u,
    nullPointScreen_q_tangent]
  have hq : angularQ (nullCirclePoint t θ) (nullPointScreen a t i) (nullCirclePoint t θ) = 0 := by
    rw [angularQ_symm]
    exact angularQ_radial (nullCirclePoint_mem_domain t θ) _
  rw [hq]
  ring

/-- Basic P/F metric pairings for the companion calculation. -/
theorem nullCirclePoint_g_self (a : ℝ → ℝ) (t θ : ℝ) :
    g a (nullCirclePoint t θ) (nullCirclePoint t θ) (nullCirclePoint t θ) = -1 :=
  g_time_time a _ (nullCirclePoint_mem_domain t θ)
theorem nullCirclePoint_g_tangent (a : ℝ → ℝ) (t θ : ℝ) :
    g a (nullCirclePoint t θ) (nullCirclePoint t θ) (nullCircleTangent t θ) = 0 := by
  change g a (nullCirclePoint t θ) (timeVector (nullCirclePoint t θ)) (nullCircleTangent t θ) = 0
  rw [g_radial_left a _ (nullCirclePoint_mem_domain t θ)]
  change -radialU (nullCirclePoint t θ) (nullCircleTangent t θ) = 0
  rw [nullCircleTangent_radialU]
  ring
theorem nullCircleTangent_g_self (a : ℝ → ℝ) (t θ : ℝ) :
    g a (nullCirclePoint t θ) (nullCircleTangent t θ) (nullCircleTangent t θ) = a t ^ 2 := by
  rw [g_eq_radial_angular, nullCircleTangent_angularQ, nullCircleTangent_radialU]
  simp [warpValue, nullCirclePoint_cosmicTime]

theorem nullPointL_g_self (a : ℝ → ℝ) (t θ : ℝ) :
    g a (nullCirclePoint t θ) (nullPointL a t θ) (nullPointL a t θ) = 0 := by
  have hFP : g a (nullCirclePoint t θ) (nullCircleTangent t θ) (nullCirclePoint t θ) = 0 := by
    rw [g_symm a _]
    exact nullCirclePoint_g_tangent a t θ
  simp [nullPointL, map_smul, map_sub, _root_.smul_apply, _root_.sub_apply,
    nullCirclePoint_g_self, nullCirclePoint_g_tangent, nullCircleTangent_g_self, hFP, smul_eq_mul]
  ring

theorem nullPointK_g_l (a : ℝ → ℝ) (t θ : ℝ) (hA : a t ≠ 0) :
    g a (nullCirclePoint t θ) (nullPointK a t θ) (nullPointL a t θ) = -1 := by
  have hs : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hFP : g a (nullCirclePoint t θ) (nullCircleTangent t θ) (nullCirclePoint t θ) = 0 := by
    rw [g_symm a _]
    exact nullCirclePoint_g_tangent a t θ
  simp [nullPointK, nullCircleVector, nullPointL, map_smul, map_add, map_sub,
    _root_.smul_apply, _root_.add_apply, _root_.sub_apply, nullCirclePoint_g_self,
    nullCirclePoint_g_tangent, nullCircleTangent_g_self, hFP, smul_eq_mul]
  field_simp [hA, hs]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Actual constructed Riemann, not an assumed screen curvature field. -/
theorem nullPointScreen_riem (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) (t θ : ℝ) (i : Fin 2) :
    (metric a ha hpos).riem (nullCirclePoint t θ) (nullPointScreen a t i)
      (nullPointK a t θ) (nullPointK a t θ) =
        nullPointTidalScalar a t • nullPointScreen a t i := by
  have hA : a t ≠ 0 := (hpos t).ne'
  have hs : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hc : (1 + deriv a t ^ 2) * ((Real.sqrt 2 * a t)⁻¹ / a t) ^ 2 -
      (deriv (deriv a) t / a t) * (Real.sqrt 2 * a t)⁻¹ ^ 2 =
      nullPointTidalScalar a t := by
    simp only [div_pow, inv_pow, mul_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), nullPointTidalScalar]
    field_simp [hA] <;> ring
  rw [riem_eq ha hpos (nullCirclePoint_mem_domain t θ)]
  simp only [ambientRiem, nullPointScreen_u, nullPointScreen_q_k,
    zero_mul, mul_zero, sub_zero, zero_smul, add_zero]
  simp only [nullPointK, nullCircleVector_radialU, nullCircleVector_angularQ,
    warpValue, warpSecond, acceleration, warpPrime, nullCirclePoint_cosmicTime]
  apply congrArg (fun c : ℝ => c • nullPointScreen a t i)
  convert hc using 1 <;> ring

noncomputable def nullPointTidal (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) (t θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  g a (nullCirclePoint t θ) (nullPointScreen a t i)
    ((metric a ha hpos).riem (nullCirclePoint t θ) (nullPointScreen a t j)
      (nullPointK a t θ) (nullPointK a t θ))

theorem nullPointTidal_eq (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) (t θ : ℝ) :
    nullPointTidal a ha hpos t θ = nullPointTidalScalar a t • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  rw [nullPointTidal, nullPointScreen_riem a ha hpos]
  simp [nullPointScreen_g a t θ (hpos t).ne', smul_eq_mul, Matrix.one_apply]

end SingularityLab.Geometry.RadialWarp
