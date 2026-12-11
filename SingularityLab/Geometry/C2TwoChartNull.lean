import SingularityLab.Geometry.C2TwoChartCov

/-!
# SG-20 (controls): the null control curve of the two-chart space-time

`gammaN s = H⁻¹(s(e₀+e₂))` on the SG-19 carrier.  Proved here (no parallelism, Jacobi or frame
statement): the `H`-coordinates, the actual readings in `eMinus` (`s k`, `k = e₀+e₂`) and in
`ePlus` (`s k + s² e₁`), the strict-metric line `s k` is a geodesic on all of `ℝ`, both chart
readings are actual chart geodesics on their chart intervals, `gammaN` is an actual space-time
geodesic on `univ` (crossing the chart switch), the preferred-chart velocity (`k` for `s < 0`,
`k + 2s e₁` for `s ≥ 0`, equal to the physical `k` read through the actual chart derivative),
`vel ≠ 0`, and the velocity norm `0`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set Manifold

local notation "kN" => (StrictC2.ev 0 + StrictC2.ev 2 : E4)

theorem H_gammaN (s : ℝ) : H (gammaN s) = s • kN := H.apply_symm_apply _

theorem H_gammaN_zero (s : ℝ) : (H (gammaN s)) 0 = s := by
  rw [H_gammaN]; simp [StrictC2.ev]

theorem eMinus_gammaN : (fun s => eMinus (gammaN s)) = fun s : ℝ => s • kN :=
  funext fun s => H_gammaN s

/-- The `ePlus` reading of `gammaN`. -/
noncomputable def cN (s : ℝ) : E4 := s • kN + (s ^ 2) • StrictC2.ev 1

theorem cN_zero (s : ℝ) : (cN s) 0 = s := by simp [cN, StrictC2.ev]

theorem ePlus_gammaN : (fun s => ePlus (gammaN s)) = cN := by
  funext s
  rw [ePlus_apply, H_gammaN, P]
  simp [cN, StrictC2.ev]

theorem Pinv_cN (s : ℝ) : Pinv (cN s) = s • kN := by
  rw [Pinv, cN_zero]; simp [cN]

theorem hasDerivAt_cN (s : ℝ) : HasDerivAt cN (kN + (2 * s) • StrictC2.ev 1) s := by
  have h1 : HasDerivAt (fun r : ℝ => r • kN) ((1 : ℝ) • kN) s := (hasDerivAt_id s).smul_const _
  have h2 := (hasDerivAt_pow 2 s).smul_const (StrictC2.ev 1 : E4)
  refine (h1.add h2).congr_deriv ?_
  simp

theorem contDiff_nullLine : ContDiff ℝ 2 (fun s : ℝ => s • kN) :=
  contDiff_id.smul contDiff_const

theorem contDiff_cN : ContDiff ℝ 2 cN :=
  (contDiff_id.smul contDiff_const).add ((contDiff_id.pow 2).smul contDiff_const)

theorem Gam_null_null (x : E4) : StrictC2.Gam x kN kN = 0 := by
  ext j; fin_cases j <;> simp [StrictC2.Gam, StrictC2.ev]

theorem g_null_null (x : E4) : StrictC2.g x kN kN = 0 := by
  rw [StrictC2.g_apply]; simp [StrictC2.ev]

theorem kN_ne_zero : kN ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [StrictC2.ev] at this

/-- The physical line `s (e₀+e₂)` is an affine null geodesic of the strict metric on `ℝ`. -/
theorem nullLine_isGeodesic : StrictC2.metric.IsGeodesic (fun s : ℝ => s • kN) univ := by
  have hd : deriv (fun s : ℝ => s • kN) = fun _ => kN :=
    funext fun t => (hasDerivAt_nullLine t).deriv
  refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty, fun _ _ => mem_univ _,
    fun t _ => ?_, fun t _ => ?_⟩
  · rw [hd]; exact hasDerivAt_nullLine t
  · rw [hd, StrictC2.Γ_eq, Gam_null_null, neg_zero]
    exact hasDerivAt_const t kN

/-- Actual `eMinus` chart geodesic on `Iio 1` (general SG-18 iff). -/
theorem eMinus_nullGeodesic :
    (S.metric eMinus eMinus_mem).IsGeodesic (fun s : ℝ => s • kN) (Iio 1) := by
  have hn : (Iio (1 : ℝ)).Nonempty := ⟨0, by norm_num⟩
  refine ((physChart eMinus eMinus_mem).isGeodesic_iff isOpen_Iio isPreconnected_Iio hn
    (fun s hs => ?_) contDiff_nullLine.contDiffOn).2 ?_
  · show (s • kN) 0 < 1
    simpa [StrictC2.ev] using hs
  · have h : (fun s : ℝ => (physChart eMinus eMinus_mem).φ (s • kN)) = fun s : ℝ => s • kN := by
      funext s; rw [physChart_φ, phys_eMinus]; rfl
    rw [h]
    exact nullLine_isGeodesic.mono isOpen_Iio isPreconnected_Iio hn (subset_univ _)

/-- Actual `ePlus` chart geodesic on `Ioi (-1)` (general SG-18 iff). -/
theorem ePlus_nullGeodesic : (S.metric ePlus ePlus_mem).IsGeodesic cN (Ioi (-1)) := by
  have hn : (Ioi (-1 : ℝ)).Nonempty := ⟨0, by norm_num⟩
  refine ((physChart ePlus ePlus_mem).isGeodesic_iff isOpen_Ioi isPreconnected_Ioi hn
    (fun s hs => ?_) contDiff_cN.contDiffOn).2 ?_
  · show -1 < (cN s) 0
    rw [cN_zero]; exact hs
  · have h : (fun s : ℝ => (physChart ePlus ePlus_mem).φ (cN s)) = fun s : ℝ => s • kN := by
      funext s; rw [physChart_φ, phys_ePlus, Pinv_cN]
    rw [h]
    exact nullLine_isGeodesic.mono isOpen_Ioi isPreconnected_Ioi hn (subset_univ _)

theorem gammaN_mem_eMinus {s : ℝ} (hs : s < 1) : gammaN s ∈ eMinus.source := by
  show (H (gammaN s)) 0 < 1
  rw [H_gammaN_zero]; exact hs

theorem gammaN_mem_ePlus {s : ℝ} (hs : -1 < s) : gammaN s ∈ ePlus.source := by
  show -1 < (H (gammaN s)) 0
  rw [H_gammaN_zero]; exact hs

theorem gammaN_not_mem_eMinus {s : ℝ} (hs : 1 ≤ s) : gammaN s ∉ eMinus.source := by
  show ¬ (H (gammaN s)) 0 < 1
  rw [H_gammaN_zero]; exact not_lt.2 hs

theorem gammaN_not_mem_ePlus {s : ℝ} (hs : s ≤ -1) : gammaN s ∉ ePlus.source := by
  show ¬ -1 < (H (gammaN s)) 0
  rw [H_gammaN_zero]; exact not_lt.2 hs

/-- **`gammaN` is a space-time geodesic on all of `ℝ`** (crossing the chart switch). -/
theorem gammaN_isSpacetimeGeodesic : S.IsSpacetimeGeodesic gammaN univ := by
  refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty, fun t _ => ?_⟩
  by_cases ht : t < 1
  · refine ⟨eMinus, eMinus_mem, Iio 1, ht, subset_univ _, fun s hs => gammaN_mem_eMinus hs, ?_⟩
    rw [eMinus_gammaN]; exact eMinus_nullGeodesic
  · refine ⟨ePlus, ePlus_mem, Ioi (-1), show -1 < t by linarith [not_lt.1 ht], subset_univ _,
      fun s hs => gammaN_mem_ePlus hs, ?_⟩
    rw [ePlus_gammaN]; exact ePlus_nullGeodesic

/-- Preferred-chart velocity of `gammaN`. -/
theorem vel_gammaN (s : ℝ) :
    vel (E := E4) gammaN s = if s < 0 then kN else kN + (2 * s) • StrictC2.ev 1 := by
  simp only [vel, chartAt_eq, H_gammaN_zero]
  by_cases hs : s < 0
  · simp only [if_pos hs]
    rw [eMinus_gammaN]; exact (hasDerivAt_nullLine s).deriv
  · simp only [if_neg hs]
    rw [ePlus_gammaN]; exact (hasDerivAt_cN s).deriv

theorem physField_gammaN_neg {s : ℝ} (hs : s < 0) (w : ℝ → E4) :
    physField gammaN w s = w s := by
  show toPref (gammaN s) (w s) = w s
  exact toPref_neg (p := gammaN s) (by rw [H_gammaN_zero]; exact hs) (w s)

theorem physField_gammaN_nonneg {s : ℝ} (hs : 0 ≤ s) (w : ℝ → E4) :
    physField gammaN w s = DP (cN s) (w s) := by
  have h : ePlus (gammaN s) = cN s := congrFun ePlus_gammaN s
  show toPref (gammaN s) (w s) = DP (cN s) (w s)
  rw [toPref_nonneg (p := gammaN s) (by rw [H_gammaN_zero]; exact not_lt.2 hs) (w s), h]

/-- The actual velocity is the physical `e₀ + e₂` read through the actual chart derivative. -/
theorem vel_gammaN_phys (s : ℝ) :
    vel (E := E4) gammaN s = physField gammaN (fun _ => kN) s := by
  rw [vel_gammaN]
  by_cases hs : s < 0
  · rw [if_pos hs, physField_gammaN_neg hs]
  · rw [if_neg hs, physField_gammaN_nonneg (not_lt.1 hs), DP_apply, cN_zero]
    simp [StrictC2.ev]

theorem vel_gammaN_ne_zero (s : ℝ) : vel (E := E4) gammaN s ≠ 0 := by
  rw [vel_gammaN_phys]
  intro h
  exact kN_ne_zero ((physField_eq_zero_iff gammaN (fun _ => kN) s).1 h)

/-- **The metric velocity norm of `gammaN` is `0` everywhere** (conservation on `univ` and one
`eMinus` chart value). -/
theorem gA_gammaN (s : ℝ) : S.gA gammaN (vel gammaN) (vel gammaN) s = 0 := by
  have hgeo := gammaN_isSpacetimeGeodesic
  rw [hgeo.gA_vel_const S (mem_univ s) (mem_univ (-1)),
    S.gA_vel_chart (hgeo.curveDiffAt S (mem_univ (-1))) eMinus_mem
      (gammaN_mem_eMinus (by norm_num)),
    eMinus_gammaN, (hasDerivAt_nullLine (-1)).deriv, metric_eMinus_g, g_null_null]

end TwoChart

end SingularityLab.Geometry
