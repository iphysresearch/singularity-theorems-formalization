import SingularityLab.Geometry.C2TwoChartPara

/-!
# SG-20 (controls): explicit physical covariant derivatives and curvature of the strict metric

Pure computations for the actual strict `C²` metric `StrictC2.metric` (`-dt² + a(t)²dx² + dy² + dz²`,
`a = 1 + |t|³`) along the two physical lines `s e₀` and `s (e₀ + e₂)`: the Christoffel symbols
contracted with a direction without `e₁` part, the covariant derivative `covD` of a differentiable
physical field, and the actual curvature `riem` on the vectors used by the controls.  No
parallelism, Jacobi or frame statement about the space-time `TwoChart.S` is proved here.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set Manifold

theorem gam_zero (t : ℝ) : (StrictC2.gam t) 0 = t := by
  simp [StrictC2.gam, StrictC2.ev]

theorem hasDerivAt_smulLine (v : E4) (t : ℝ) : HasDerivAt (fun s : ℝ => s • v) v t := by
  simpa using (hasDerivAt_id t).smul_const v

/-- Christoffel symbols of the strict metric contracted with a direction without `e₁` part. -/
theorem Gam_noE1 (x u v : E4) (hu1 : u 1 = 0) :
    StrictC2.Gam x u v =
      (StrictC2.da (x 0) / StrictC2.a (x 0) * (u 0 * v 1)) • StrictC2.ev 1 := by
  ext k
  fin_cases k <;> simp [StrictC2.Gam, StrictC2.ev, hu1]

/-- Covariant derivative of a differentiable physical field along a physical curve whose
velocity has no `e₁` part. -/
theorem covD_phys_field {c w : ℝ → E4} {u w' : E4} {t : ℝ} (hc : HasDerivAt c u t)
    (hw : HasDerivAt w w' t) (hu1 : u 1 = 0) :
    StrictC2.metric.covD c w t =
      w' + (StrictC2.da (c t 0) / StrictC2.a (c t 0) * (u 0 * w t 1)) • StrictC2.ev 1 := by
  simp only [LorentzMetricC2.covD, hw.deriv, hc.deriv, StrictC2.Γ_eq]
  rw [Gam_noE1 _ _ _ hu1]

theorem covD_gam_field {w : ℝ → E4} {w' : E4} {t : ℝ} (hw : HasDerivAt w w' t) :
    StrictC2.metric.covD StrictC2.gam w t =
      w' + (StrictC2.da t / StrictC2.a t * w t 1) • StrictC2.ev 1 := by
  have h := covD_phys_field (StrictC2.hasDerivAt_gam t) hw (by simp [StrictC2.ev])
  rw [h, gam_zero]
  simp [StrictC2.ev]

theorem hasDerivAt_nullLine (t : ℝ) :
    HasDerivAt (fun s : ℝ => s • (StrictC2.ev 0 + StrictC2.ev 2 : E4))
      (StrictC2.ev 0 + StrictC2.ev 2) t :=
  hasDerivAt_smulLine _ t

theorem covD_null_field {w : ℝ → E4} {w' : E4} {t : ℝ} (hw : HasDerivAt w w' t) :
    StrictC2.metric.covD (fun s : ℝ => s • (StrictC2.ev 0 + StrictC2.ev 2 : E4)) w t =
      w' + (StrictC2.da t / StrictC2.a t * w t 1) • StrictC2.ev 1 := by
  have h := covD_phys_field (hasDerivAt_nullLine t) hw (by simp [StrictC2.ev])
  rw [h]
  simp [StrictC2.ev]

/-- Constant physical fields without `e₁` part are parallel along `s e₀`. -/
theorem covD_gam_const {v : E4} (hv : v 1 = 0) (t : ℝ) :
    StrictC2.metric.covD StrictC2.gam (fun _ => v) t = 0 := by
  rw [covD_gam_field (hasDerivAt_const t v)]
  simp [hv]

/-- Constant physical fields without `e₁` part are parallel along `s (e₀ + e₂)`. -/
theorem covD_null_const {v : E4} (hv : v 1 = 0) (t : ℝ) :
    StrictC2.metric.covD (fun s : ℝ => s • (StrictC2.ev 0 + StrictC2.ev 2 : E4)) (fun _ => v) t =
      0 := by
  rw [covD_null_field (hasDerivAt_const t v)]
  simp [hv]

theorem covD_gam_e1 (t : ℝ) :
    StrictC2.metric.covD StrictC2.gam (fun _ => (StrictC2.ev 1 : E4)) t =
      (StrictC2.da t / StrictC2.a t) • StrictC2.ev 1 := by
  rw [covD_gam_field (hasDerivAt_const t _)]
  simp [StrictC2.ev]

theorem covD_null_e1 (t : ℝ) :
    StrictC2.metric.covD (fun s : ℝ => s • (StrictC2.ev 0 + StrictC2.ev 2 : E4))
      (fun _ => (StrictC2.ev 1 : E4)) t = (StrictC2.da t / StrictC2.a t) • StrictC2.ev 1 := by
  rw [covD_null_field (hasDerivAt_const t _)]
  simp [StrictC2.ev]

theorem hasDerivAt_invA (t : ℝ) :
    HasDerivAt (fun r => (StrictC2.a r)⁻¹) (-(StrictC2.da t) / StrictC2.a t ^ 2) t :=
  (StrictC2.hasDerivAt_a t).inv (StrictC2.a_pos t).ne'

theorem hasDerivAt_ratio (t : ℝ) :
    HasDerivAt (fun r => StrictC2.da r / StrictC2.a r)
      ((StrictC2.dda t * StrictC2.a t - StrictC2.da t * StrictC2.da t) / StrictC2.a t ^ 2) t :=
  (StrictC2.hasDerivAt_da t).div (StrictC2.hasDerivAt_a t) (StrictC2.a_pos t).ne'

/-- The physical field `e₁ / a` is parallel along `s e₀`. -/
theorem covD_gam_invA (t : ℝ) :
    StrictC2.metric.covD StrictC2.gam (fun s => (StrictC2.a s)⁻¹ • (StrictC2.ev 1 : E4)) t = 0 := by
  have ha := (StrictC2.a_pos t).ne'
  rw [covD_gam_field ((hasDerivAt_invA t).smul_const (StrictC2.ev 1))]
  have h1 : ((StrictC2.a t)⁻¹ • (StrictC2.ev 1 : E4)) 1 = (StrictC2.a t)⁻¹ := by
    simp [StrictC2.ev]
  rw [h1, ← add_smul]
  have h2 : -(StrictC2.da t) / StrictC2.a t ^ 2 +
      StrictC2.da t / StrictC2.a t * (StrictC2.a t)⁻¹ = 0 := by
    field_simp; ring
  rw [h2, zero_smul]

/-- The physical field `e₁ / a` is parallel along `s (e₀ + e₂)`. -/
theorem covD_null_invA (t : ℝ) :
    StrictC2.metric.covD (fun s : ℝ => s • (StrictC2.ev 0 + StrictC2.ev 2 : E4))
      (fun s => (StrictC2.a s)⁻¹ • (StrictC2.ev 1 : E4)) t = 0 := by
  have ha := (StrictC2.a_pos t).ne'
  rw [covD_null_field ((hasDerivAt_invA t).smul_const (StrictC2.ev 1))]
  have h1 : ((StrictC2.a t)⁻¹ • (StrictC2.ev 1 : E4)) 1 = (StrictC2.a t)⁻¹ := by
    simp [StrictC2.ev]
  rw [h1, ← add_smul]
  have h2 : -(StrictC2.da t) / StrictC2.a t ^ 2 +
      StrictC2.da t / StrictC2.a t * (StrictC2.a t)⁻¹ = 0 := by
    field_simp; ring
  rw [h2, zero_smul]

/-- Second covariant derivative of `e₁` along `s e₀`: `D_t((a'/a) e₁) = (a''/a) e₁`. -/
theorem covD_gam_ratio (t : ℝ) :
    StrictC2.metric.covD StrictC2.gam
      (fun s => (StrictC2.da s / StrictC2.a s) • (StrictC2.ev 1 : E4)) t =
      (StrictC2.dda t / StrictC2.a t) • StrictC2.ev 1 := by
  have ha := (StrictC2.a_pos t).ne'
  rw [covD_gam_field ((hasDerivAt_ratio t).smul_const (StrictC2.ev 1))]
  have h1 : ((StrictC2.da t / StrictC2.a t) • (StrictC2.ev 1 : E4)) 1 =
      StrictC2.da t / StrictC2.a t := by
    simp [StrictC2.ev]
  rw [h1, ← add_smul]
  congr 1
  field_simp; ring

/-- Second covariant derivative of `e₁` along `s (e₀ + e₂)`. -/
theorem covD_null_ratio (t : ℝ) :
    StrictC2.metric.covD (fun s : ℝ => s • (StrictC2.ev 0 + StrictC2.ev 2 : E4))
      (fun s => (StrictC2.da s / StrictC2.a s) • (StrictC2.ev 1 : E4)) t =
      (StrictC2.dda t / StrictC2.a t) • StrictC2.ev 1 := by
  have ha := (StrictC2.a_pos t).ne'
  rw [covD_null_field ((hasDerivAt_ratio t).smul_const (StrictC2.ev 1))]
  have h1 : ((StrictC2.da t / StrictC2.a t) • (StrictC2.ev 1 : E4)) 1 =
      StrictC2.da t / StrictC2.a t := by
    simp [StrictC2.ev]
  rw [h1, ← add_smul]
  congr 1
  field_simp; ring

/-! ### The actual curvature on the control vectors -/

/-- `R(e₁, e₀) e₀ = −(a''/a) e₁` for the actual Riemann tensor of the strict metric. -/
theorem riem_e1_e0_e0 (x : E4) :
    StrictC2.metric.riem x (StrictC2.ev 1) (StrictC2.ev 0) (StrictC2.ev 0) =
      (-(StrictC2.dda (x 0) / StrictC2.a (x 0))) • StrictC2.ev 1 := by
  have ha := (StrictC2.a_pos (x 0)).ne'
  simp only [LorentzMetricC2.riem, StrictC2.fderiv_Γ_apply, StrictC2.Γ_eq]
  ext k
  fin_cases k <;> simp [StrictC2.Gam, StrictC2.DGam, StrictC2.ev]; field_simp; ring

/-- `R(e₁, k) k = −(a''/a) e₁` for `k = e₀ + e₂`. -/
theorem riem_e1_null_null (x : E4) :
    StrictC2.metric.riem x (StrictC2.ev 1) (StrictC2.ev 0 + StrictC2.ev 2)
      (StrictC2.ev 0 + StrictC2.ev 2) =
      (-(StrictC2.dda (x 0) / StrictC2.a (x 0))) • StrictC2.ev 1 := by
  have ha := (StrictC2.a_pos (x 0)).ne'
  simp only [LorentzMetricC2.riem, StrictC2.fderiv_Γ_apply, StrictC2.Γ_eq]
  ext k
  fin_cases k <;> simp [StrictC2.Gam, StrictC2.DGam, StrictC2.ev]; field_simp; ring

/-- `R(u, e₀) e₀ = 0` when `u` has no `e₀` and no `e₁` part. -/
theorem riem_u_e0_e0 (x u : E4) (hu0 : u 0 = 0) (hu1 : u 1 = 0) :
    StrictC2.metric.riem x u (StrictC2.ev 0) (StrictC2.ev 0) = 0 := by
  simp only [LorentzMetricC2.riem, StrictC2.fderiv_Γ_apply, StrictC2.Γ_eq]
  ext k
  fin_cases k <;> simp [StrictC2.Gam, StrictC2.DGam, StrictC2.ev, hu0, hu1]

/-- `R(u, k) k = 0` for `k = e₀ + e₂` when `u` has no `e₀` and no `e₁` part. -/
theorem riem_u_null_null (x u : E4) (hu0 : u 0 = 0) (hu1 : u 1 = 0) :
    StrictC2.metric.riem x u (StrictC2.ev 0 + StrictC2.ev 2) (StrictC2.ev 0 + StrictC2.ev 2) =
      0 := by
  simp only [LorentzMetricC2.riem, StrictC2.fderiv_Γ_apply, StrictC2.Γ_eq]
  ext k
  fin_cases k <;> simp [StrictC2.Gam, StrictC2.DGam, StrictC2.ev, hu0, hu1]

end TwoChart

end SingularityLab.Geometry
