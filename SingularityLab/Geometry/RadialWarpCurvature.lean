import SingularityLab.Geometry.RadialWarpConnectionDerivative
import Mathlib.LinearAlgebra.Trace

/-! Actual Riemann and its ordinary linear-operator Ricci trace. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set Filter Topology ContinuousLinearMap
open Minkowski (E4)

/-- Actual bounded linear forms, for the rank-one trace path. -/
noncomputable def radialUForm (z : E4) : E4 →L[ℝ] ℝ :=
  (radiusSquare z)⁻¹ • euclideanForm z
noncomputable def angularRightForm (z W : E4) : E4 →L[ℝ] ℝ :=
  (radiusSquare z)⁻¹ • euclideanForm W - radialU z W • radialUForm z

theorem radialUForm_apply (z V : E4) : radialUForm z V = radialU z V := by
  simp [radialUForm, euclideanForm_apply, radialU, div_eq_mul_inv, mul_comm]
theorem angularRightForm_apply (z W V : E4) :
    angularRightForm z W V = angularQ z V W := by
  simp [angularRightForm, radialUForm_apply, euclideanForm_apply, angularQ,
    edot_symm W V, div_eq_mul_inv] <;> ring

/-- Compact ambient formula for the actual R(V,W)Z in the frozen convention. -/
noncomputable def ambientRiem (a : ℝ → ℝ) (z V W Z : E4) : E4 :=
  ((1 + warpPrime a z ^ 2) * angularQ z W Z -
    acceleration a z * radialU z W * radialU z Z) • V -
  ((1 + warpPrime a z ^ 2) * angularQ z V Z -
    acceleration a z * radialU z V * radialU z Z) • W +
  ((warpValue a z * warpSecond a z - (1 + warpPrime a z ^ 2)) *
    (radialU z V * angularQ z W Z - radialU z W * angularQ z V Z)) • z

/-- Two useful contractions before expanding nested ΓΓ. -/
theorem radialU_Gam (a : ℝ → ℝ) {z : E4} (hz : z ∈ domain) (V W : E4) :
    radialU z (Gam a z V W) = -radialU z V * radialU z W +
      (1 + warpValue a z * warpPrime a z) * angularQ z V W := by
  rw [← radialUForm_apply, Gam]
  simp only [map_add, map_smul, smul_eq_mul, radialUForm_apply, radialU_self hz] <;> ring

theorem angularQ_Gam (a : ℝ → ℝ) {z : E4} (hz : z ∈ domain) (V W Z : E4) :
    angularQ z (Gam a z V W) Z = (hubble a z - 1) *
      (radialU z V * angularQ z W Z + radialU z W * angularQ z V Z) := by
  rw [← angularRightForm_apply z Z, Gam]
  simp only [map_add, map_smul, smul_eq_mul, angularRightForm_apply, angularQ_radial hz] <;> ring

/-- Expand only the outer connection, before eliminating its u/q contractions. -/
theorem Gam_nested (a : ℝ → ℝ) {z : E4} (hz : z ∈ domain) (V W Z : E4) :
    Gam a z V (Gam a z W Z) =
      (hubble a z - 1) • (radialU z V • Gam a z W Z +
        (-radialU z W * radialU z Z +
          (1 + warpValue a z * warpPrime a z) * angularQ z W Z) • V) +
      ((1 - 2 * hubble a z) * radialU z V *
          (-radialU z W * radialU z Z +
            (1 + warpValue a z * warpPrime a z) * angularQ z W Z) +
        (1 + warpValue a z * warpPrime a z) * (hubble a z - 1) *
          (radialU z W * angularQ z Z V + radialU z Z * angularQ z W V)) • z := by
  change (hubble a z - 1) •
    (radialU z V • Gam a z W Z + radialU z (Gam a z W Z) • V) +
      ((1 - 2 * hubble a z) * radialU z V * radialU z (Gam a z W Z) +
        (1 + warpValue a z * warpPrime a z) * angularQ z V (Gam a z W Z)) • z = _
  rw [radialU_Gam a hz, angularQ_symm z V (Gam a z W Z), angularQ_Gam a hz]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- Actual curvature, eliminating nested connection contractions before scalar normalization. -/
theorem riem_eq {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t)
    {z : E4} (hz : z ∈ domain) (V W Z : E4) :
    (metric a ha hpos).riem z V W Z = ambientRiem a z V W Z := by
  have ha0 : warpValue a z ≠ 0 := (hpos (cosmicTime z)).ne'
  simp only [LorentzMetric.riem, fderiv_Γ_apply ha hpos hz, Γ_eq ha hpos hz]
  rw [Gam_nested a hz, Gam_nested a hz]
  ext i
  simp only [ambientRiem, connectionDerivative, Gam, du, dq, hubbleDerivative,
    acceleration, hubble, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [angularQ_symm]
  field_simp [ha0] <;> ring

noncomputable def ricciOpFormula (a : ℝ → ℝ) (z W Z : E4) : E4 →ₗ[ℝ] E4 :=
  ((1 + warpPrime a z ^ 2) * angularQ z W Z -
    acceleration a z * radialU z W * radialU z Z) • LinearMap.id -
  (((1 + warpPrime a z ^ 2) • (angularRightForm z Z).toLinearMap -
    (acceleration a z * radialU z Z) • (radialUForm z).toLinearMap).smulRight W) +
  (warpValue a z * warpSecond a z - (1 + warpPrime a z ^ 2)) •
    ((angularQ z W Z • (radialUForm z).toLinearMap -
      radialU z W • (angularRightForm z Z).toLinearMap).smulRight z)

theorem riemOp_eq {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t)
    {z : E4} (hz : z ∈ domain) (W Z : E4) :
    (metric a ha hpos).riemOp z W Z = ricciOpFormula a z W Z := by
  ext V i
  simp [LorentzMetric.riemOp_apply, riem_eq ha hpos hz, ricciOpFormula,
    ambientRiem, radialUForm_apply, angularRightForm_apply, LinearMap.smulRight_apply] <;> ring

/-- Full actual Ricci contraction; no signature weights and no supplied Ricci. -/
theorem ricci_eq {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t)
    {z : E4} (hz : z ∈ domain) (W Z : E4) :
    (metric a ha hpos).ricci z W Z =
      (warpValue a z * warpSecond a z + 2 * (1 + warpPrime a z ^ 2)) * angularQ z W Z -
        3 * acceleration a z * radialU z W * radialU z Z := by
  rw [LorentzMetric.ricci, riemOp_eq ha hpos hz]
  simp [ricciOpFormula, map_add, map_sub, map_smul, LinearMap.trace_id,
    Minkowski.finrank_E4, LinearMap.trace_smulRight,
    radialUForm_apply, angularRightForm_apply, radialU_self hz, angularQ_radial hz] <;> ring

end SingularityLab.Geometry.RadialWarp
