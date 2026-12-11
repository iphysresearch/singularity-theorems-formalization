import SingularityLab.Geometry.RadialWarpMetric
import SingularityLab.Geometry.PlaneWaveCurvature

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set Filter Topology ContinuousLinearMap
open Minkowski (E4 ev)
open PlaneWave (cf cf_apply)

noncomputable def radialU (z V : E4) : ℝ := edot z V / radiusSquare z
noncomputable def angularQ (z V W : E4) : ℝ :=
  edot V W / radiusSquare z - radialU z V * radialU z W
noncomputable def warpValue (a : ℝ → ℝ) (z : E4) : ℝ := a (cosmicTime z)
noncomputable def warpPrime (a : ℝ → ℝ) (z : E4) : ℝ := deriv a (cosmicTime z)
noncomputable def hubble (a : ℝ → ℝ) (z : E4) : ℝ := warpPrime a z / warpValue a z

theorem angularQ_symm (z V W : E4) : angularQ z V W = angularQ z W V := by
  unfold angularQ
  rw [edot_symm V W]
  ring
theorem radialU_self {z : E4} (hz : z ∈ domain) : radialU z z = 1 := by
  have hR : radiusSquare z ≠ 0 := ne_of_gt hz
  simp [radialU, edot_self, hR]
theorem angularQ_radial {z : E4} (hz : z ∈ domain) (V : E4) : angularQ z z V = 0 := by
  rw [angularQ, radialU_self hz]
  simp [radialU]

/-- This algebraic equality is also valid at R=0 by the total field operations;
smoothness and the connection will only be used on the actual open domain. -/
theorem g_eq_radial_angular (a : ℝ → ℝ) (z V W : E4) :
    g a z V W = warpValue a z ^ 2 * angularQ z V W - radialU z V * radialU z W := by
  rw [g_apply]
  by_cases hR : radiusSquare z = 0
  · simp [radialU, angularQ, hR]
  · simp only [angularQ, radialU, warpValue]
    field_simp [hR]
    ring

theorem edot_line_left (z Z V : E4) (s : ℝ) :
    edot (z + s • Z) V = edot z V + s * edot Z V := by
  simp [edot, PlaneWave.line_apply, Fin.sum_univ_four]
  ring
theorem radiusSquare_line (z Z : E4) (s : ℝ) :
    radiusSquare (z + s • Z) = radiusSquare z + 2 * s * edot z Z + s ^ 2 * radiusSquare Z := by
  simp [radiusSquare, edot, PlaneWave.line_apply, Fin.sum_univ_four]
  ring
theorem edot_hasDerivAt_line (z Z V : E4) :
    HasDerivAt (fun s : ℝ => edot (z + s • Z) V) (edot Z V) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).mul_const (edot Z V)).const_add (edot z V)
  convert h using 1 <;> first | rfl | simp [edot_line_left]
theorem radiusSquare_hasDerivAt_line (z Z : E4) :
    HasDerivAt (fun s : ℝ => radiusSquare (z + s • Z)) (2 * edot z Z) 0 := by
  have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * edot z Z)).const_add (radiusSquare z)
  have h2 := ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (radiusSquare Z)
  convert h1.add h2 using 1 <;>
    first | rfl | (funext s; simp only [radiusSquare_line, Pi.add_apply, id_eq, Pi.pow_apply]; ring) | norm_num
theorem fderiv_radiusSquare (z Z : E4) :
    fderiv ℝ radiusSquare z Z = 2 * edot z Z :=
  PlaneWave.fderiv_eq_of_line
    (radiusSquare_contDiff.differentiable (by simp) z) (radiusSquare_hasDerivAt_line z Z)

theorem cosmicTime_hasDerivAt_line {z : E4} (hz : z ∈ domain) (Z : E4) :
    HasDerivAt (fun s : ℝ => cosmicTime (z + s • Z)) (radialU z Z) 0 := by
  have hR : radiusSquare z ≠ 0 := ne_of_gt hz
  have h := ((radiusSquare_hasDerivAt_line z Z).log (by simpa using hR)).div_const 2
  convert h using 1 <;>
    first | rfl | (simp [radialU]; ring)
theorem fderiv_cosmicTime {z : E4} (hz : z ∈ domain) (Z : E4) :
    fderiv ℝ cosmicTime z Z = radialU z Z := by
  have ht : DifferentiableAt ℝ cosmicTime z :=
    (cosmicTime_contDiffOn.contDiffAt (isOpen_domain.mem_nhds hz)).differentiableAt (by simp)
  exact PlaneWave.fderiv_eq_of_line ht (cosmicTime_hasDerivAt_line hz Z)

theorem warpValue_hasDerivAt_line {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) {z : E4} (hz : z ∈ domain) (Z : E4) :
    HasDerivAt (fun s : ℝ => warpValue a (z + s • Z))
      (warpPrime a z * radialU z Z) 0 := by
  have hA := ((ha.differentiable (by simp)) (cosmicTime (z + (0 : ℝ) • Z))).hasDerivAt
  unfold warpValue warpPrime
  convert hA.comp 0 (cosmicTime_hasDerivAt_line hz Z) using 1 <;> first | rfl | simp
theorem fderiv_warpValue {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) {z : E4} (hz : z ∈ domain) (Z : E4) :
    fderiv ℝ (warpValue a) z Z = warpPrime a z * radialU z Z := by
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) (warpValue a) domain :=
    ha.fun_comp_contDiffOn cosmicTime_contDiffOn
  have hd := (hA.contDiffAt (isOpen_domain.mem_nhds hz)).differentiableAt (by simp)
  exact PlaneWave.fderiv_eq_of_line hd (warpValue_hasDerivAt_line ha hz Z)

/-- Actual derivatives of the coordinate-CF tensor, independently useful
for the later curvature calculation. -/
noncomputable def radialFormDerivative (z Z : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, (Z i * z j + z i * Z j) • cf i j
theorem radialFormDerivative_apply (z Z V W : E4) :
    radialFormDerivative z Z V W = edot Z V * edot z W + edot z V * edot Z W := by
  simp [radialFormDerivative, edot, Fin.sum_univ_four, cf_apply]
  ring
theorem radialForm_hasDerivAt_line (z Z : E4) :
    HasDerivAt (fun s : ℝ => radialForm (z + s • Z)) (radialFormDerivative z Z) 0 := by
  have h := HasDerivAt.fun_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) =>
    HasDerivAt.fun_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) =>
      (((PlaneWave.hasDerivAt_affine (z i) (Z i)).mul
        (PlaneWave.hasDerivAt_affine (z j) (Z j))).smul_const (cf i j))))
  convert h using 1 <;>
    first | rfl | (funext s; simp only [radialForm, PlaneWave.line_apply]) |
      (simp [radialFormDerivative])
theorem fderiv_radialForm (z Z : E4) :
    fderiv ℝ radialForm z Z = radialFormDerivative z Z :=
  PlaneWave.fderiv_eq_of_line
    (radialForm_contDiff.differentiable (by simp) z) (radialForm_hasDerivAt_line z Z)

theorem radialU_hasDerivAt_line {z : E4} (hz : z ∈ domain) (Z V : E4) :
    HasDerivAt (fun s : ℝ => radialU (z + s • Z) V)
      (angularQ z Z V - radialU z Z * radialU z V) 0 := by
  have hR : radiusSquare z ≠ 0 := ne_of_gt hz
  have h := (edot_hasDerivAt_line z Z V).div (radiusSquare_hasDerivAt_line z Z)
    (by simpa using hR)
  convert h using 1 <;>
    first | rfl | (simp [radialU, angularQ]; field_simp [hR]; ring)
theorem angularQ_hasDerivAt_line {z : E4} (hz : z ∈ domain) (Z V W : E4) :
    HasDerivAt (fun s : ℝ => angularQ (z + s • Z) V W)
      (-2 * radialU z Z * angularQ z V W - radialU z V * angularQ z Z W -
        radialU z W * angularQ z Z V) 0 := by
  have hR : radiusSquare z ≠ 0 := ne_of_gt hz
  have hd := (hasDerivAt_const (0 : ℝ) (edot V W)).div
    (radiusSquare_hasDerivAt_line z Z) (by simpa using hR)
  have hp := (radialU_hasDerivAt_line hz Z V).mul (radialU_hasDerivAt_line hz Z W)
  convert hd.sub hp using 1 <;>
    first | rfl | (simp [radialU, angularQ]; field_simp [hR]; ring)

/-- A computed scalar expression, proved to be the derivative below. -/
noncomputable def metricDerivative (a : ℝ → ℝ) (z Z V W : E4) : ℝ :=
  2 * warpValue a z * (warpPrime a z - warpValue a z) * radialU z Z * angularQ z V W -
    (1 + warpValue a z ^ 2) *
      (radialU z V * angularQ z Z W + radialU z W * angularQ z Z V) +
    2 * radialU z Z * radialU z V * radialU z W
theorem g_apply_hasDerivAt_line {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) {z : E4} (hz : z ∈ domain) (Z V W : E4) :
    HasDerivAt (fun s : ℝ => g a (z + s • Z) V W) (metricDerivative a z Z V W) 0 := by
  have hA := warpValue_hasDerivAt_line ha hz Z
  have hq := angularQ_hasDerivAt_line hz Z V W
  have hU := (radialU_hasDerivAt_line hz Z V).mul (radialU_hasDerivAt_line hz Z W)
  have h := ((hA.pow 2).mul hq).sub hU
  convert h using 1 <;>
    first | rfl | (funext s; exact g_eq_radial_angular a _ V W) |
      (simp [metricDerivative]; ring)
theorem fderiv_g_apply {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) {z : E4} (hz : z ∈ domain) (Z V W : E4) :
    fderiv ℝ (g a) z Z V W = metricDerivative a z Z V W := by
  have hd : DifferentiableAt ℝ (g a) z :=
    ((g_contDiffOn ha).contDiffAt (isOpen_domain.mem_nhds hz)).differentiableAt (by simp)
  have hscalar : DifferentiableAt ℝ (fun y => g a y V W) z :=
    (hd.clm_apply (differentiableAt_const V)).clm_apply (differentiableAt_const W)
  rw [← fderiv_apply₂ hd V W Z]
  exact PlaneWave.fderiv_eq_of_line hscalar (g_apply_hasDerivAt_line ha hz Z V W)


end SingularityLab.Geometry.RadialWarp
