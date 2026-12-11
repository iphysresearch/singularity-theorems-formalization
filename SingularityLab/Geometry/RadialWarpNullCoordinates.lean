import SingularityLab.Geometry.RadialWarpNullClocks
import SingularityLab.Geometry.RadialWarpCurvature
import SingularityLab.Geometry.RadialWarpCurves

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set ContinuousLinearMap
open Minkowski (E4)

noncomputable def nullUnitPoint (θ : ℝ) : E4 := ![Real.cos θ, Real.sin θ, 0, 0]
noncomputable def nullUnitTangent (θ : ℝ) : E4 := ![-Real.sin θ, Real.cos θ, 0, 0]
noncomputable def nullCirclePoint (t θ : ℝ) : E4 := Real.exp t • nullUnitPoint θ
noncomputable def nullCircleTangent (t θ : ℝ) : E4 := Real.exp t • nullUnitTangent θ
noncomputable def nullCircleVector (t θ α β : ℝ) : E4 :=
  α • nullCirclePoint t θ + β • nullCircleTangent t θ

theorem radiusSquare_nullUnitPoint (θ : ℝ) : radiusSquare (nullUnitPoint θ) = 1 := by
  simpa [radiusSquare, nullUnitPoint, Fin.sum_univ_four, add_comm] using Real.sin_sq_add_cos_sq θ

theorem nullCirclePoint_radiusSquare (t θ : ℝ) :
    radiusSquare (nullCirclePoint t θ) = Real.exp t ^ 2 := by
  rw [nullCirclePoint, radiusSquare_smul, radiusSquare_nullUnitPoint]
  ring

theorem nullCirclePoint_mem_domain (t θ : ℝ) : nullCirclePoint t θ ∈ domain := by
  change 0 < radiusSquare (nullCirclePoint t θ)
  rw [nullCirclePoint_radiusSquare]
  positivity

theorem nullCirclePoint_cosmicTime (t θ : ℝ) : cosmicTime (nullCirclePoint t θ) = t := by
  rw [cosmicTime, nullCirclePoint_radiusSquare, pow_two, ← Real.exp_add, Real.log_exp]
  ring

theorem nullCirclePoint_edot_tangent (t θ : ℝ) :
    edot (nullCirclePoint t θ) (nullCircleTangent t θ) = 0 := by
  simp [edot, nullCirclePoint, nullCircleTangent, nullUnitPoint, nullUnitTangent,
    Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]
  ring

theorem nullCircleTangent_edot_self (t θ : ℝ) :
    edot (nullCircleTangent t θ) (nullCircleTangent t θ) = Real.exp t ^ 2 := by
  calc
    _ = Real.exp t ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
      simp [edot, nullCircleTangent, nullUnitTangent, Fin.sum_univ_four,
        Pi.smul_apply, smul_eq_mul]
      linear_combination Real.exp t ^ 2 * Real.sin_sq_add_cos_sq θ
    _ = Real.exp t ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

theorem nullCircleTangent_radialU (t θ : ℝ) :
    radialU (nullCirclePoint t θ) (nullCircleTangent t θ) = 0 := by
  simp [radialU, nullCirclePoint_edot_tangent]

theorem nullCircleTangent_angularQ (t θ : ℝ) :
    angularQ (nullCirclePoint t θ) (nullCircleTangent t θ) (nullCircleTangent t θ) = 1 := by
  have he : Real.exp t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.exp_ne_zero t)
  simp [angularQ, nullCircleTangent_radialU, nullCirclePoint_radiusSquare,
    nullCircleTangent_edot_self, he]

theorem nullCircleVector_radialU (t θ α β : ℝ) :
    radialU (nullCirclePoint t θ) (nullCircleVector t θ α β) = α := by
  rw [← radialUForm_apply]
  simp [nullCircleVector, map_add, map_smul, radialUForm_apply,
    radialU_self (nullCirclePoint_mem_domain t θ), nullCircleTangent_radialU]

theorem nullCircleVector_angular_left (t θ α β : ℝ) (W : E4) :
    angularQ (nullCirclePoint t θ) (nullCircleVector t θ α β) W =
      α * angularQ (nullCirclePoint t θ) (nullCirclePoint t θ) W +
      β * angularQ (nullCirclePoint t θ) (nullCircleTangent t θ) W := by
  rw [← angularRightForm_apply]
  simp [nullCircleVector, map_add, map_smul, angularRightForm_apply, smul_eq_mul]

theorem nullCircleVector_angularQ (t θ α β : ℝ) :
    angularQ (nullCirclePoint t θ) (nullCircleVector t θ α β)
      (nullCircleVector t θ α β) = β ^ 2 := by
  rw [nullCircleVector_angular_left]
  rw [angularQ_radial (nullCirclePoint_mem_domain t θ)]
  rw [angularQ_symm _ (nullCircleTangent t θ) (nullCircleVector t θ α β)]
  rw [nullCircleVector_angular_left]
  rw [angularQ_radial (nullCirclePoint_mem_domain t θ), nullCircleTangent_angularQ]
  ring

theorem nullCircleVector_g (a : ℝ → ℝ) (t θ α β : ℝ) :
    g a (nullCirclePoint t θ) (nullCircleVector t θ α β)
      (nullCircleVector t θ α β) = a t ^ 2 * β ^ 2 - α ^ 2 := by
  rw [g_eq_radial_angular, nullCircleVector_radialU, nullCircleVector_angularQ]
  simp [warpValue, nullCirclePoint_cosmicTime]
  ring

end SingularityLab.Geometry.RadialWarp
