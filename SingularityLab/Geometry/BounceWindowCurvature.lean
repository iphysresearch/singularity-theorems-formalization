import SingularityLab.Geometry.BounceWindowMomentum

/-!
# Curvature of the actual bounce-window metric

The comparison functions below are explicit rational expressions. Their identification with
the actual library connection and its derivative is proved on the open metric domain.
No connection or curvature formula is assumed as a field.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry.BounceWindow

open Set Filter Topology ContinuousLinearMap
open Minkowski (E4 ev)
open Flrw (sdot)
open PlaneWave (line_apply hasDerivAt_affine fderiv_eq_of_line)

noncomputable def kCoef (z : E4) : ℝ := 4 * z 0 / (1 + spatialSquare z) ^ 2
noncomputable def cCoef (z : E4) : ℝ := z 0 / (1 + (z 0) ^ 2)
noncomputable def bCoef (z : E4) : ℝ := -2 / (1 + spatialSquare z)

noncomputable def dkCoef (z d : E4) : ℝ :=
  4 * d 0 / (1 + spatialSquare z) ^ 2 -
    16 * z 0 * sdot z d / (1 + spatialSquare z) ^ 3
noncomputable def dcCoef (z d : E4) : ℝ :=
  d 0 * (1 - (z 0) ^ 2) / (1 + (z 0) ^ 2) ^ 2
noncomputable def dbCoef (z d : E4) : ℝ :=
  4 * sdot z d / (1 + spatialSquare z) ^ 2

noncomputable def spatialShape (z u v : E4) (i : Fin 3) : ℝ :=
  sdot z u * v i.succ + sdot z v * u i.succ - sdot u v * z i.succ

noncomputable def Gam (z u v : E4) : E4 :=
  Fin.cases (kCoef z * sdot u v) (fun i =>
    cCoef z * (u 0 * v i.succ + v 0 * u i.succ) + bCoef z * spatialShape z u v i)

noncomputable def DGam (z d u v : E4) : E4 :=
  Fin.cases (dkCoef z d * sdot u v) (fun i =>
    dcCoef z d * (u 0 * v i.succ + v 0 * u i.succ) +
      dbCoef z d * spatialShape z u v i +
      bCoef z * (sdot d u * v i.succ + sdot d v * u i.succ - sdot u v * d i.succ))

theorem Γ_eq {z : E4} (hz : z ∈ windowDomain) (u v : E4) :
    metric.Γ z u v = Gam z u v := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Γ_apply_zero hz u v
  · rw [Γ_apply_succ hz u v j]
    dsimp [Gam, cCoef, bCoef, spatialShape]
    ring

theorem hasDerivAt_kCoef_line (z d : E4) :
    HasDerivAt (fun s : ℝ => kCoef (z + s • d)) (dkCoef z d) 0 := by
  have ht : HasDerivAt (fun s : ℝ => (z + s • d) 0) (d 0) 0 := by
    simpa only [line_apply] using hasDerivAt_affine (z 0) (d 0)
  have hB := (hasDerivAt_spatialSquare_line z d).const_add 1
  have hB0 : 1 + spatialSquare z ≠ 0 := (spatialDenominator_pos z).ne'
  have h := (ht.const_mul 4).div (hB.pow 2)
    (by simpa only [Pi.pow_apply, zero_smul, add_zero] using pow_ne_zero 2 hB0)
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one, zero_smul, add_zero] at h
  refine h.congr_deriv ?_
  dsimp [dkCoef]
  field_simp [hB0]
  ring

theorem hasDerivAt_cCoef_line (z d : E4) :
    HasDerivAt (fun s : ℝ => cCoef (z + s • d)) (dcCoef z d) 0 := by
  have ht : HasDerivAt (fun s : ℝ => (z + s • d) 0) (d 0) 0 := by
    simpa only [line_apply] using hasDerivAt_affine (z 0) (d 0)
  have hA0 : 1 + (z 0) ^ 2 ≠ 0 := (timeDenominator_pos z).ne'
  have h := ht.div ((ht.pow 2).const_add 1)
    (by simpa only [Pi.pow_apply, zero_smul, add_zero] using hA0)
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one, zero_smul, add_zero] at h
  refine h.congr_deriv ?_
  dsimp [dcCoef]
  field_simp [hA0]
  ring

theorem hasDerivAt_bCoef_line (z d : E4) :
    HasDerivAt (fun s : ℝ => bCoef (z + s • d)) (dbCoef z d) 0 := by
  have hB := (hasDerivAt_spatialSquare_line z d).const_add 1
  have hB0 : 1 + spatialSquare z ≠ 0 := (spatialDenominator_pos z).ne'
  have h := (hasDerivAt_const (0 : ℝ) (-2 : ℝ)).div hB
    (by simpa only [zero_smul, add_zero] using hB0)
  simp only [zero_smul, add_zero, zero_mul, zero_sub] at h
  refine h.congr_deriv ?_
  dsimp [dbCoef]
  field_simp [hB0]
  ring

theorem hasDerivAt_sdot_line (z d u : E4) :
    HasDerivAt (fun s : ℝ => sdot (z + s • d) u) (sdot d u) 0 := by
  have hc (i : Fin 4) : HasDerivAt (fun s : ℝ => (z + s • d) i) (d i) 0 := by
    simpa only [line_apply] using hasDerivAt_affine (z i) (d i)
  exact (((hc 1).mul_const (u 1)).add ((hc 2).mul_const (u 2))).add
    ((hc 3).mul_const (u 3))

theorem hasDerivAt_spatialShape_line (z d u v : E4) (i : Fin 3) :
    HasDerivAt (fun s : ℝ => spatialShape (z + s • d) u v i)
      (sdot d u * v i.succ + sdot d v * u i.succ - sdot u v * d i.succ) 0 := by
  have hc : HasDerivAt (fun s : ℝ => (z + s • d) i.succ) (d i.succ) 0 := by
    simpa only [line_apply] using hasDerivAt_affine (z i.succ) (d i.succ)
  exact (((hasDerivAt_sdot_line z d u).mul_const (v i.succ)).add
    ((hasDerivAt_sdot_line z d v).mul_const (u i.succ))).sub (hc.const_mul (sdot u v))

theorem hasDerivAt_Gam_line (z d u v : E4) :
    HasDerivAt (fun s : ℝ => Gam (z + s • d) u v) (DGam z d u v) 0 := by
  rw [hasDerivAt_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (hasDerivAt_kCoef_line z d).mul_const (sdot u v)
  · have h := ((hasDerivAt_cCoef_line z d).mul_const
        (u 0 * v j.succ + v 0 * u j.succ)).add
      ((hasDerivAt_bCoef_line z d).mul (hasDerivAt_spatialShape_line z d u v j))
    convert h using 1 <;> first | rfl | (simp only [DGam, Fin.cases_succ, zero_smul, add_zero]; ring)

/-- Differentiate an actual neighborhood equality on U, rather than a pointwise formula. -/
theorem fderiv_Γ_apply {z : E4} (hz : z ∈ windowDomain) (d u v : E4) :
    fderiv ℝ metric.Γ z d u v = DGam z d u v := by
  have hΓ := metric.differentiableAt_Γ hz
  rw [← fderiv_apply₂ hΓ u v d]
  have hd : DifferentiableAt ℝ (fun y => metric.Γ y u v) z :=
    (hΓ.clm_apply (differentiableAt_const u)).clm_apply (differentiableAt_const v)
  have heq : (fun y => metric.Γ y u v) =ᶠ[𝓝 z] (fun y => Gam y u v) := by
    filter_upwards [isOpen_windowDomain.mem_nhds hz] with y hy
    exact Γ_eq hy u v
  rw [heq.fderiv_eq]
  exact fderiv_eq_of_line (hd.congr_of_eventuallyEq heq.symm) (hasDerivAt_Gam_line z d u v)

theorem finCases_one (a : ℝ) (f : Fin 3 → ℝ) : Fin.cases a f (1 : Fin 4) = f 0 := rfl
theorem finCases_two (a : ℝ) (f : Fin 3 → ℝ) : Fin.cases a f (2 : Fin 4) = f 1 := rfl
theorem finCases_three (a : ℝ) (f : Fin 3 → ℝ) : Fin.cases a f (3 : Fin 4) = f 2 := rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Actual Ricci is obtained by the four diagonal entries of the actual curvature trace. -/
theorem ricci_eq {z : E4} (hz : z ∈ windowDomain) (V W : E4) :
    metric.ricci z V W =
      -3 / (1 + (z 0) ^ 2) ^ 2 * (V 0 * W 0) +
        4 * (3 + 4 * (z 0) ^ 2) /
          ((1 + (z 0) ^ 2) * (1 + spatialSquare z) ^ 2) * sdot V W := by
  rw [LorentzMetric.ricci, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 4))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr, Fin.sum_univ_four, LorentzMetric.riemOp_apply,
    LorentzMetric.riem, fderiv_Γ_apply hz, Γ_eq hz]
  have hA0 : 1 + (z 0) ^ 2 ≠ 0 := (timeDenominator_pos z).ne'
  have hB0 : 1 + spatialSquare z ≠ 0 := (spatialDenominator_pos z).ne'
  simp [Gam, DGam, finCases_one, finCases_two, finCases_three,
    kCoef, cCoef, bCoef, dkCoef, dcCoef, dbCoef, spatialShape, sdot]
  dsimp [spatialSquare, sdot] at hB0 ⊢
  field_simp [hA0, hB0]
  ring

/-- An equivalent actual tensor identity makes the null convergence inequality explicit. -/
theorem ricci_eq_g {z : E4} (hz : z ∈ windowDomain) (V W : E4) :
    metric.ricci z V W =
      (3 + 4 * (z 0) ^ 2) / (1 + (z 0) ^ 2) ^ 2 * g z V W +
        4 * (z 0) ^ 2 / (1 + (z 0) ^ 2) ^ 2 * (V 0 * W 0) := by
  rw [ricci_eq hz, g_apply]
  dsimp [spatialCoefficient]
  field_simp [(timeDenominator_pos z).ne', (spatialDenominator_pos z).ne']
  ring

/-- Pointwise actual null contraction, with no completeness or conserved momentum input. -/
theorem ricci_null_eq {z : E4} (hz : z ∈ windowDomain) (v : E4)
    (hnull : g z v v = 0) :
    metric.ricci z v v = 4 * (z 0) ^ 2 / (1 + (z 0) ^ 2) ^ 2 * (v 0) ^ 2 := by
  rw [ricci_eq_g hz, hnull]
  ring

/-- Actual null Ricci convergence on the explicit coordinate domain. -/
theorem ricci_null_nonneg {z : E4} (hz : z ∈ windowDomain) (v : E4)
    (hnull : g z v v = 0) : 0 ≤ metric.ricci z v v := by
  rw [ricci_null_eq hz v hnull]
  positivity

/-- The earlier scalar timelike expression is now identified with actual Ricci whenever
the actual unit normalization and momentum identity hold. -/
theorem ricci_unit_eq_rTL {z : E4} (hz : z ∈ windowDomain) (v : E4) (p : ℝ)
    (hunit : g z v v = -1)
    (hmomentum : (1 + (z 0) ^ 2) * ((v 0) ^ 2 - 1) = p ^ 2) :
    metric.ricci z v v = rTL p (z 0) := by
  rw [ricci_eq_g hz, hunit]
  unfold rTL
  rw [← hmomentum]
  field_simp [(timeDenominator_pos z).ne']
  ring

/-- The scalar null expression also agrees with actual Ricci under its momentum identity. -/
theorem ricci_null_eq_rNull {z : E4} (hz : z ∈ windowDomain) (v : E4) (q : ℝ)
    (hnull : g z v v = 0)
    (hmomentum : (1 + (z 0) ^ 2) * (v 0) ^ 2 = q ^ 2) :
    metric.ricci z v v = rNull q (z 0) := by
  rw [ricci_null_eq hz v hnull]
  unfold rNull
  rw [← hmomentum]
  field_simp [(timeDenominator_pos z).ne']

/-- Actual negative timelike Ricci at the bounce, without any claim of a complete curve. -/
theorem ricci_unit_at_bounce {z : E4} (hz : z ∈ windowDomain) (v : E4)
    (ht : z 0 = 0) (hunit : g z v v = -1) : metric.ricci z v v = -3 := by
  rw [ricci_eq_g hz, hunit, ht]
  norm_num

/-- Actual Ricci along any actual unit geodesic is the earlier scalar expression with the
nonnegative momentum extracted from its proved first integral at one point of the same curve.
No completeness, existence of a complete test, or average inequality is concluded. -/
theorem ricci_along_unit_geodesic_eq_rTL {γ : ℝ → E4} {I : Set ℝ}
    (hγ : metric.IsGeodesic γ I)
    (hunit : ∀ s ∈ I, g (γ s) (deriv γ s) (deriv γ s) = -1)
    {a s : ℝ} (ha : a ∈ I) (hs : s ∈ I) :
    metric.ricci (γ s) (deriv γ s) (deriv γ s) =
      rTL (Real.sqrt (momentumSquared γ a)) (γ s 0) := by
  apply ricci_unit_eq_rTL (hγ.mem_U s hs) (deriv γ s) _ (hunit s hs)
  calc
    _ = momentumSquared γ s := rfl
    _ = momentumSquared γ a := momentumSquared_const hγ hunit hs ha
    _ = (Real.sqrt (momentumSquared γ a)) ^ 2 :=
      (Real.sq_sqrt (momentumSquared_nonneg (hunit a ha))).symm

end SingularityLab.Geometry.BounceWindow
