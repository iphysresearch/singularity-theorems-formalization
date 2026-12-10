import SingularityLab.Geometry.RadialWarpNullCoframeValues

/-! The actual angular unit vector behind the normalized coframe.
Its metric statements have explicit angular-domain and warp nonzero hypotheses. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set ContinuousLinearMap
open Minkowski (E4)

def circleVector (z : E4) : E4 := ![-z 1, z 0, 0, 0]
noncomputable def angularSpaceCoefficient (a : ℝ → ℝ) (z : E4) : ℝ :=
  Real.sqrt (radiusSquare z) / (a (cosmicTime z) * Real.sqrt (circleSquare z))
noncomputable def angularSpaceVector (a : ℝ → ℝ) (z : E4) : E4 :=
  angularSpaceCoefficient a z • circleVector z

theorem edot_circleVector_left (z V : E4) :
    edot (circleVector z) V = z 0 * V 1 - z 1 * V 0 := by
  simp [edot, circleVector, Fin.sum_univ_four]
  ring

theorem angularSpaceVector_edot (a : ℝ → ℝ) (z V : E4) :
    edot (angularSpaceVector a z) V = angularSpaceCoefficient a z * circleForm z V := by
  simp [edot, angularSpaceVector, circleVector, circleForm_apply, Fin.sum_univ_four]
  ring

theorem angularSpaceVector_u (a : ℝ → ℝ) (z : E4) :
    radialU z (angularSpaceVector a z) = 0 := by
  rw [radialU, edot_symm, angularSpaceVector_edot, circleForm_self]
  simp

theorem angularSpaceVector_perp_time (a : ℝ → ℝ) {z : E4} (hz : z ∈ domain) :
    g a z (timeVector z) (angularSpaceVector a z) = 0 := by
  rw [g_radial_left a z hz]
  change -radialU z (angularSpaceVector a z) = 0
  rw [angularSpaceVector_u, neg_zero]

theorem circleForm_circleVector (z : E4) : circleForm z (circleVector z) = circleSquare z := by
  simp [circleForm_apply, circleVector, circleSquare]
  ring

theorem circleVector_contDiff : ContDiff ℝ (⊤ : ℕ∞) circleVector := by
  apply contDiff_pi.2
  intro i
  fin_cases i
  · change ContDiff ℝ (⊤ : ℕ∞) (fun z : E4 => -z 1)
    exact (contDiff_apply ℝ ℝ 1).neg
  · change ContDiff ℝ (⊤ : ℕ∞) (fun z : E4 => z 0)
    exact contDiff_apply ℝ ℝ 0
  · change ContDiff ℝ (⊤ : ℕ∞) (fun _ : E4 => (0 : ℝ))
    exact contDiff_const
  · change ContDiff ℝ (⊤ : ℕ∞) (fun _ : E4 => (0 : ℝ))
    exact contDiff_const

theorem angularSpaceCoefficient_contDiffOn {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hp : ∀ t, 0 < a t) :
    ContDiffOn ℝ (⊤ : ℕ∞) (angularSpaceCoefficient a) angularDomain := by
  have hR : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Real.sqrt (radiusSquare z)) angularDomain :=
    radiusSquare_contDiff.contDiffOn.sqrt (fun z hz => ne_of_gt (angularDomain_subset_domain hz))
  have hC : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Real.sqrt (circleSquare z)) angularDomain :=
    circleSquare_contDiff.contDiffOn.sqrt (fun z hz => ne_of_gt hz)
  have hA := ha.fun_comp_contDiffOn (cosmicTime_contDiffOn.mono angularDomain_subset_domain)
  exact hR.div (hA.mul hC) fun z hz => mul_ne_zero (hp _).ne'
    (ne_of_gt (Real.sqrt_pos.mpr hz))

theorem angularSpaceVector_contDiffOn {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hp : ∀ t, 0 < a t) :
    ContDiffOn ℝ (⊤ : ℕ∞) (angularSpaceVector a) angularDomain :=
  (angularSpaceCoefficient_contDiffOn ha hp).smul circleVector_contDiff.contDiffOn

theorem angularSpaceVector_g (a : ℝ → ℝ) {z : E4} (hz : z ∈ angularDomain)
    (hA : a (cosmicTime z) ≠ 0) (V : E4) :
    g a z (angularSpaceVector a z) V = angularEta a z V := by
  have hR : 0 < radiusSquare z := angularDomain_subset_domain hz
  have hr : Real.sqrt (radiusSquare z) ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
  have hc : Real.sqrt (circleSquare z) ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  have hs : Real.sqrt (radiusSquare z) / radiusSquare z = 1 / Real.sqrt (radiusSquare z) := by
    apply (div_eq_div_iff hR.ne' hr).2
    nlinarith [Real.sq_sqrt hR.le]
  have hcoef : a (cosmicTime z) ^ 2 * angularSpaceCoefficient a z / radiusSquare z =
      angularEtaCoefficient a z := by
    unfold angularSpaceCoefficient angularEtaCoefficient
    calc
      _ = (a (cosmicTime z) / Real.sqrt (circleSquare z)) *
          (Real.sqrt (radiusSquare z) / radiusSquare z) := by
        field_simp [hA, hc, hR.ne'] <;> ring
      _ = _ := by rw [hs]; field_simp [hr, hc] <;> ring
  rw [g_eq_radial_angular, angularQ, angularSpaceVector_u, angularSpaceVector_edot]
  simp only [zero_mul, sub_zero, warpValue, angularEta, smul_apply, smul_eq_mul]
  calc
    _ = (a (cosmicTime z) ^ 2 * angularSpaceCoefficient a z / radiusSquare z) * circleForm z V := by ring
    _ = _ := by rw [hcoef]

theorem angularSpaceVector_unit (a : ℝ → ℝ) {z : E4} (hz : z ∈ angularDomain)
    (hA : a (cosmicTime z) ≠ 0) :
    g a z (angularSpaceVector a z) (angularSpaceVector a z) = 1 := by
  have hR : 0 < radiusSquare z := angularDomain_subset_domain hz
  have hr : Real.sqrt (radiusSquare z) ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
  have hc : Real.sqrt (circleSquare z) ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  rw [angularSpaceVector_g a hz hA]
  simp only [angularEta, smul_apply, smul_eq_mul, angularSpaceVector, map_smul,
    circleForm_circleVector]
  calc
    _ = circleSquare z / Real.sqrt (circleSquare z) ^ 2 := by
      unfold angularEtaCoefficient angularSpaceCoefficient
      field_simp [hA, hr, hc] <;> ring
    _ = 1 := by rw [Real.sq_sqrt (le_of_lt hz)]; exact div_self (ne_of_gt hz)

theorem angularSpaceVector_g_form (a : ℝ → ℝ) {z : E4} (hz : z ∈ angularDomain)
    (hA : a (cosmicTime z) ≠ 0) :
    g a z (angularSpaceVector a z) = angularEta a z := by
  ext V
  exact angularSpaceVector_g a hz hA V

end SingularityLab.Geometry.RadialWarp
