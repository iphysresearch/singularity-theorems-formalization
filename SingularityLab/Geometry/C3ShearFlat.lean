import SingularityLab.Geometry.C2Chart
import SingularityLab.Geometry.C2Bridge
import SingularityLab.Geometry.C3ShearDefs
import SingularityLab.Geometry.Minkowski

/-!
# SG-18 control (flat target): `Γ` does not transform as a tensor

Target: the frozen Minkowski metric **lowered to the `C²` layer** (`Minkowski.minkowski.toC2`,
the only place where the controls may consume a smooth metric).  Coordinates: the strict `C³`
shear `Φ` of `C3ShearDefs` on `V = univ`.  The pulled-back metric is the **actual** object of
`C2ChartDefs`; every statement below is derived from the general theorems of `C2Chart`, never from
a separately chosen candidate connection or curvature.

* `pullback_g_apply`: `g'(y)(u,v) = −u₀v₀ + (u₁ + q u₀)(v₁ + q v₀) + u₂v₂ + u₃v₃`, `q = 4|y₀|³`;
* `pullback_first`: `g'(t e₀)(e₀,e₁) = 4|t|³`, hence the actual pulled-back field is `C²` but **not**
  `C³` at the origin (it is not merely `h` that fails to be `C³`);
* `Γ_pullback_apply_flat`: the actual connection is `Γ'(u,v) = 12y₀|y₀|u₀v₀ e₁`, so
  `Γ'(e₀,e₀) = 12 e₁ ≠ 0` although the target `Γ` vanishes — the second-derivative term cannot be
  dropped;
* `riem_pullback_zero`, `ricci_pullback_zero`: the actual Riemann and Ricci tensors still vanish;
* `c_isGeodesic`: `c(s) = (s, −h(s), 0, 0)` is an affine unit timelike geodesic of the pulled-back
  metric on `(−1,1) ∋ 0`, with velocity `e₀ − 4|s|³e₁`.

This is a finite-regularity coordinate control: `g' ∉ C³` and `Γ' ≠ 0` are not physical
singularities, the geometry is still flat.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

namespace ShearFlat

abbrev E4 := StrictC2.E4

/-- The flat target: Minkowski space lowered to the `C²` layer. -/
noncomputable abbrev target : LorentzMetricC2 E4 := Minkowski.minkowski.toC2

theorem target_U : target.U = univ := rfl

/-- The shear as a `C³` chart map for the flat `C²` target. -/
noncomputable abbrev chart : target.ChartMapC3 where
  V := univ
  isOpen_V := isOpen_univ
  φ := Shear.Phi
  c3 := Shear.contDiff_Phi.contDiffOn
  maps := fun _ _ => mem_univ _
  invertible := fun y _ => Shear.phi_invertible y

theorem target_Γ (x : E4) : target.Γ x = 0 := by
  rw [target, LorentzMetric.toC2_Γ, Minkowski.minkowski_Γ]

theorem target_riem (x u v w : E4) : target.riem x u v w = 0 := by
  rw [target, LorentzMetric.toC2_riem, Minkowski.minkowski_riem]

theorem target_ricci (x v w : E4) : target.ricci x v w = 0 := by
  rw [target, LorentzMetric.toC2_ricci, Minkowski.minkowski_ricci]

/-! ### Component form of the shear derivative -/

theorem fderiv_Phi_zero (y u : E4) : (fderiv ℝ Shear.Phi y u) 0 = u 0 := by
  rw [Shear.fderiv_Phi, Shear.L_apply]
  simp [Shear.ev, StrictC2.ev]

theorem fderiv_Phi_one (y u : E4) :
    (fderiv ℝ Shear.Phi y u) 1 = u 1 + Shear.dh (y 0) * u 0 := by
  rw [Shear.fderiv_Phi, Shear.L_apply]
  simp [Shear.ev, StrictC2.ev]

theorem fderiv_Phi_two (y u : E4) : (fderiv ℝ Shear.Phi y u) 2 = u 2 := by
  rw [Shear.fderiv_Phi, Shear.L_apply]
  simp [Shear.ev, StrictC2.ev]

theorem fderiv_Phi_three (y u : E4) : (fderiv ℝ Shear.Phi y u) 3 = u 3 := by
  rw [Shear.fderiv_Phi, Shear.L_apply]
  simp [Shear.ev, StrictC2.ev]

/-- The complete bilinear formula of the actual pulled-back field. -/
theorem pullback_g_apply (y u v : E4) :
    chart.pullback.g y u v =
      -(u 0 * v 0) + (u 1 + Shear.dh (y 0) * u 0) * (v 1 + Shear.dh (y 0) * v 0)
        + u 2 * v 2 + u 3 * v 3 := by
  rw [LorentzMetricC2.ChartMapC3.pullback_g]
  simp only [target]
  rw [LorentzMetric.toC2_g, Minkowski.minkowski_g]
  simp only [Minkowski.eta_apply, fderiv_Phi_zero, fderiv_Phi_one, fderiv_Phi_two,
    fderiv_Phi_three]

/-- **The cross component is `4|t|³`**: the actual pulled-back metric is `C²` and not `C³`. -/
theorem pullback_first (t : ℝ) :
    chart.pullback.g (t • (Shear.ev 0 : E4)) (Shear.ev 0) (Shear.ev 1) = 4 * |t| ^ 3 := by
  rw [pullback_g_apply]
  simp [Shear.ev, StrictC2.ev, Shear.dh, mul_comm, mul_left_comm]

/-- The actual pulled-back metric is **not** `C³` at the origin. -/
theorem not_contDiffAt_three_pullback : ¬ ContDiffAt ℝ 3 chart.pullback.g 0 := by
  intro h
  have hline : ContDiff ℝ 3 (fun t : ℝ => t • (Shear.ev 0 : E4)) :=
    contDiff_id.smul_const (Shear.ev 0)
  have h0 : ContDiffAt ℝ 3 chart.pullback.g ((fun t : ℝ => t • (Shear.ev 0 : E4)) 0) := by
    simpa using h
  have hcomp : ContDiffAt ℝ 3 (fun t : ℝ => chart.pullback.g (t • (Shear.ev 0 : E4))) 0 := by
    have := h0.comp 0 hline.contDiffAt
    simpa [Function.comp_def] using this
  have h1 : ContDiffAt ℝ 3
      (fun t : ℝ => chart.pullback.g (t • (Shear.ev 0 : E4)) (Shear.ev 0) (Shear.ev 1)) 0 :=
    (hcomp.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have heq : (fun t : ℝ => chart.pullback.g (t • (Shear.ev 0 : E4)) (Shear.ev 0) (Shear.ev 1))
      = fun t : ℝ => 4 * |t| ^ 3 := funext pullback_first
  rw [heq] at h1
  have h2 : ContDiffAt ℝ 3 (fun t : ℝ => |t| ^ 3) 0 := by
    have h3 := h1.const_smul (1 / 4 : ℝ)
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only [smul_eq_mul]; ring
  exact StrictC2.not_contDiffAt_absCube h2

/-! ### The actual connection -/

theorem L_smul_e1 (y : E4) (c : ℝ) : fderiv ℝ Shear.Phi y (c • (Shear.ev 1 : E4)) = c • Shear.ev 1 := by
  rw [Shear.fderiv_Phi, Shear.L_apply]
  have h0 : (c • (Shear.ev 1 : E4)) 0 = 0 := by simp [Shear.ev, StrictC2.ev]
  rw [h0, mul_zero, zero_smul, add_zero]

/-- **The actual pulled-back connection**: `Γ'(u,v) = 12y₀|y₀|u₀v₀ e₁`. -/
theorem Γ_pullback_apply_flat (y u v : E4) :
    chart.pullback.Γ y u v = (12 * (y 0 * |y 0|) * (u 0 * v 0)) • (Shear.ev 1 : E4) := by
  have hy : y ∈ chart.V := mem_univ y
  apply chart.Dφ_injective hy
  rw [chart.Γ_pullback_apply hy u v, L_smul_e1]
  have hΓ : target.Γ (chart.φ y) (fderiv ℝ chart.φ y u) (fderiv ℝ chart.φ y v) = 0 := by
    rw [target_Γ]
    rfl
  rw [hΓ, add_zero, Shear.fderiv_fderiv_Phi_apply]
  congr 1
  simp only [Shear.ddh]
  ring

/-- In particular `Γ'(e₀,e₀) = 12 e₁ ≠ 0`: the connection does not transform tensorially. -/
theorem Γ_pullback_e0 :
    chart.pullback.Γ (Shear.ev 0 : E4) (Shear.ev 0) (Shear.ev 0) = 12 • (Shear.ev 1 : E4) := by
  rw [Γ_pullback_apply_flat]
  have h0 : (Shear.ev 0 : E4) 0 = 1 := by simp [Shear.ev, StrictC2.ev]
  rw [h0]
  norm_num
  rfl

/-! ### Curvature still vanishes -/

theorem riem_pullback_zero (y u v w : E4) : chart.pullback.riem y u v w = 0 := by
  have hy : y ∈ chart.V := mem_univ y
  apply chart.Dφ_injective hy
  rw [chart.riem_pullback hy u v w, target_riem, map_zero]

theorem ricci_pullback_zero (y v w : E4) : chart.pullback.ricci y v w = 0 := by
  have hy : y ∈ chart.V := mem_univ y
  rw [chart.ricci_pullback hy v w, target_ricci]

/-! ### The control curve -/

/-- The image of the control curve is the Minkowski time line. -/
theorem Phi_c_timeline (s : ℝ) : chart.φ (Shear.c s) = Minkowski.timeline s := by
  show Shear.Phi (Shear.c s) = Minkowski.timeline s
  rw [Shear.Phi_c]
  simp [Minkowski.timeline, Shear.ev, Minkowski.ev, StrictC2.ev]

theorem timeline_geodesic_Ioo : target.IsGeodesic Minkowski.timeline (Ioo (-1) 1) := by
  refine (LorentzMetric.isGeodesic_toC2_iff Minkowski.minkowski Minkowski.timeline _).2 ?_
  refine ⟨isOpen_Ioo, isPreconnected_Ioo, ⟨(0 : ℝ), by norm_num, by norm_num⟩,
    fun _ _ => mem_univ _, fun t _ => ?_, fun t _ => ?_⟩
  · rw [Minkowski.deriv_timeline]
    exact Minkowski.hasDerivAt_timeline t
  · rw [Minkowski.deriv_timeline, Minkowski.minkowski_Γ]
    simpa using hasDerivAt_const t (Minkowski.ev 0)

/-- **`c(s) = (s, −h(s), 0, 0)` is an affine geodesic of the actual pulled-back metric** on
`(−1,1) ∋ 0` (it crosses `0`). -/
theorem c_isGeodesic : chart.pullback.IsGeodesic Shear.c (Ioo (-1) 1) := by
  have hc2 : ContDiffOn ℝ 2 Shear.c (Ioo (-1 : ℝ) 1) :=
    (Shear.contDiff_c.of_le (by norm_num)).contDiffOn
  refine (chart.isGeodesic_iff isOpen_Ioo isPreconnected_Ioo
    ⟨(0 : ℝ), by norm_num, by norm_num⟩ (fun _ _ => mem_univ _) hc2).2 ?_
  have heq : (fun s => chart.φ (Shear.c s)) = Minkowski.timeline := funext Phi_c_timeline
  rw [heq]
  exact timeline_geodesic_Ioo

theorem deriv_c_formula (s : ℝ) :
    deriv Shear.c s = Shear.ev 0 - (Shear.dh s) • (Shear.ev 1 : E4) := by
  rw [Shear.deriv_c]

/-- The velocity is unit timelike for the actual pulled-back metric. -/
theorem g_velocity (s : ℝ) :
    chart.pullback.g (Shear.c s) (deriv Shear.c s) (deriv Shear.c s) = -1 := by
  rw [deriv_c_formula, pullback_g_apply]
  have h0 : (Shear.c s) 0 = s := Shear.c_zero s
  rw [h0]
  simp [Shear.ev, StrictC2.ev, Shear.dh]

end ShearFlat

end SingularityLab.Geometry
