import SingularityLab.Geometry.C2TwoChartFlowDefs
import SingularityLab.Geometry.C2TwoChartControl
import SingularityLab.Geometry.C2PhaseMain

/-!
# SG-21 J (controls): basic facts on the SG-19/20 strict two-chart space-time

Same object `TwoChart.S` (`a = 1 + |t|³`, atlas `{eMinus, ePlus}`), all statements from the
actual chart metrics, actual chart derivatives and actual velocities:

* `vel_H_symm`: the actual velocity of a physical curve `s ↦ H⁻¹(c s)` is the preferred reading of
  the physical derivative (through the actual chart derivative `DP` in `ePlus`);
* `physLine_isSpacetimeGeodesic`: physical lines `t ↦ H⁻¹(t u + y)` with `u⁰ = 1`, `u¹ = 0`,
  `y⁰ = 0` are actual space-time geodesics on `ℝ` (both charts, SG-18 pullback iff);
* `Γ_eMinus`: the actual Christoffel map of the `eMinus` chart metric is the SG-17 strict one;
* `Bint` (`B = ∫₀ a⁻²`): `B(0) = 0`, `B′ = a⁻²`, continuity, interval integrability, `B > 0` on
  `t > 0`;
* `bField_isJacobi`: the physical field `B e₁` along `gamma` is an actual Jacobi field, with actual
  `D_t` the physical `(a⁻² + (a′/a)B) e₁` (proved through `covDA_physField`, not assumed).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set Manifold

theorem H_H_symm (z : E4) : H (H.symm z) = z := H.apply_symm_apply z

/-! ### Actual velocities of physical curves -/

theorem vel_H_symm {c : ℝ → E4} {c' : E4} {r : ℝ} (hc : HasDerivAt c c' r) :
    vel (E := E4) (fun s => H.symm (c s)) r = toPref (H.symm (c r)) c' := by
  by_cases h : (c r) 0 < 0
  · have hp : (H (H.symm (c r))) 0 < 0 := by rw [H_H_symm]; exact h
    rw [toPref_neg hp]
    have hch : chartAt E4 (H.symm (c r)) = eMinus := by rw [chartAt_eq, if_pos hp]
    have hfun : (fun s => eMinus (H.symm (c s))) = c := funext fun s => by
      rw [eMinus_apply, H_H_symm]
    simp only [vel, hch, hfun, hc.deriv]
  · have hp : ¬ (H (H.symm (c r))) 0 < 0 := by rw [H_H_symm]; exact h
    rw [toPref_nonneg hp]
    have hch : chartAt E4 (H.symm (c r)) = ePlus := by rw [chartAt_eq, if_neg hp]
    have hfun : (fun s => ePlus (H.symm (c s))) = fun s => P (c s) := funext fun s => by
      rw [ePlus_apply, H_H_symm]
    have hd0 := (hasFDerivAt_P (c r)).comp_hasDerivAt r hc
    have hd : HasDerivAt (fun s => P (c s)) (DP (c r) c') r := hd0
    simp only [vel, hch, hfun]
    rw [hd.deriv, ePlus_apply, H_H_symm]
    simp only [DP_apply, P_zero]

/-! ### Physical lines -/

theorem hasDerivAt_line (u y : E4) (t : ℝ) : HasDerivAt (fun t : ℝ => t • u + y) u t := by
  simpa using ((hasDerivAt_id t).smul_const u).add_const y

theorem line_zero {u y : E4} (hu0 : u 0 = 1) (hy0 : y 0 = 0) (t : ℝ) : (t • u + y) 0 = t := by
  simp [hu0, hy0]

theorem line_isGeodesic {u y : E4} (hu1 : u 1 = 0) {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) (hIn : I.Nonempty) :
    StrictC2.metric.IsGeodesic (fun t => t • u + y) I := by
  have hderiv : deriv (fun t : ℝ => t • u + y) = fun _ => u :=
    funext fun t => (hasDerivAt_line u y t).deriv
  refine ⟨hI, hIc, hIn, fun t _ => by rw [StrictC2.metric_g.2]; exact mem_univ _,
    fun t _ => by rw [hderiv]; exact hasDerivAt_line u y t, fun t _ => ?_⟩
  rw [hderiv]
  refine (hasDerivAt_const t u).congr_deriv ?_
  rw [StrictC2.Γ_eq, Gam_noE1 _ _ _ hu1]
  simp [hu1]

theorem contDiff_line (u y : E4) : ContDiff ℝ 2 (fun t : ℝ => t • u + y) := by
  fun_prop

/-- **Physical lines are actual space-time geodesics on `ℝ`** (crossing the chart switch). -/
theorem physLine_isSpacetimeGeodesic {u y : E4} (hu0 : u 0 = 1) (hu1 : u 1 = 0)
    (hy0 : y 0 = 0) : S.IsSpacetimeGeodesic (fun t => H.symm (t • u + y)) univ := by
  refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty, fun t _ => ?_⟩
  by_cases ht : t < 1
  · refine ⟨eMinus, eMinus_mem, Iio 1, ht, subset_univ _, fun s hs => ?_, ?_⟩
    · show (H (H.symm (s • u + y))) 0 < 1
      rw [H_H_symm, line_zero hu0 hy0]; exact hs
    · have hfun : (fun s : ℝ => eMinus (H.symm (s • u + y))) = fun s : ℝ => s • u + y :=
        funext fun s => by rw [eMinus_apply, H_H_symm]
      rw [hfun]
      have hn : (Iio (1 : ℝ)).Nonempty := ⟨0, by norm_num⟩
      refine ((physChart eMinus eMinus_mem).isGeodesic_iff isOpen_Iio isPreconnected_Iio hn
        (fun s hs => ?_) (contDiff_line u y).contDiffOn).2 ?_
      · show (s • u + y) 0 < 1
        rw [line_zero hu0 hy0]; exact hs
      · have h : (fun s : ℝ => (physChart eMinus eMinus_mem).φ (s • u + y)) = fun s : ℝ => s • u + y := by
          funext s; rw [physChart_φ, phys_eMinus]; rfl
        rw [h]
        exact line_isGeodesic hu1 isOpen_Iio isPreconnected_Iio hn
  · have ht' : -1 < t := by linarith [not_lt.1 ht]
    refine ⟨ePlus, ePlus_mem, Ioi (-1), ht', subset_univ _, fun s hs => ?_, ?_⟩
    · show -1 < (H (H.symm (s • u + y))) 0
      rw [H_H_symm, line_zero hu0 hy0]; exact hs
    · have hfun : (fun s : ℝ => ePlus (H.symm (s • u + y))) = fun s : ℝ => P (s • u + y) :=
        funext fun s => by rw [ePlus_apply, H_H_symm]
      rw [hfun]
      have hn : (Ioi (-1 : ℝ)).Nonempty := ⟨0, by norm_num⟩
      refine ((physChart ePlus ePlus_mem).isGeodesic_iff isOpen_Ioi isPreconnected_Ioi hn
        (fun s hs => ?_) (contDiff_P.comp (contDiff_line u y)).contDiffOn).2 ?_
      · show -1 < (P (s • u + y)) 0
        rw [P_zero, line_zero hu0 hy0]; exact hs
      · refine (line_isGeodesic (u := u) (y := y) hu1 isOpen_Ioi isPreconnected_Ioi hn).congr
          fun s _ => ?_
        show s • u + y = (physChart ePlus ePlus_mem).φ (P (s • u + y))
        rw [physChart_φ, phys_ePlus, Pinv_P]

theorem vel_physLine (u y : E4) (t : ℝ) :
    vel (E := E4) (fun t => H.symm (t • u + y)) t =
      physField (fun t => H.symm (t • u + y)) (fun _ => u) t :=
  vel_H_symm (hasDerivAt_line u y t)

/-! ### The actual `eMinus` connection -/

theorem Γ_eMinus : (S.metric eMinus eMinus_mem).Γ = StrictC2.metric.Γ := by
  funext x
  simp only [LorentzMetricC2.Γ, metric_eMinus_g, StrictC2.metric_g.1]

theorem geodesicField_eMinus (q : E4 × E4) :
    (S.metric eMinus eMinus_mem).geodesicField q = (q.2, -StrictC2.Gam q.1 q.2 q.2) := by
  simp only [LorentzMetricC2.geodesicField, Γ_eMinus, StrictC2.Γ_eq]

/-! ### `B = ∫₀ a⁻²` -/

theorem continuous_aInvSq : Continuous fun r => (StrictC2.a r ^ 2)⁻¹ :=
  (StrictC2.contDiff_a.continuous.pow 2).inv₀ fun r => (pow_pos (StrictC2.a_pos r) 2).ne'

theorem Bint_zero : Bint 0 = 0 := by simp [Bint]

theorem hasDerivAt_Bint (t : ℝ) : HasDerivAt Bint ((StrictC2.a t ^ 2)⁻¹) t :=
  (continuous_aInvSq.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem continuous_Bint : Continuous Bint :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_Bint t).continuousAt

theorem intervalIntegrable_aInvSq (u v : ℝ) :
    IntervalIntegrable (fun r => (StrictC2.a r ^ 2)⁻¹) MeasureTheory.volume u v :=
  continuous_aInvSq.intervalIntegrable u v

theorem Bint_pos {t : ℝ} (ht : 0 < t) : 0 < Bint t :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_aInvSq 0 t)
    (fun r _ => inv_pos.2 (pow_pos (StrictC2.a_pos r) 2)) ht

theorem hasDerivAt_aInvSq (t : ℝ) :
    HasDerivAt (fun r => (StrictC2.a r ^ 2)⁻¹)
      (-(2 * StrictC2.da t) / StrictC2.a t ^ 3) t := by
  have ha := (StrictC2.a_pos t).ne'
  have h := ((StrictC2.hasDerivAt_a t).pow 2).inv (pow_ne_zero 2 ha)
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply, StrictC2.da]
  field_simp
  ring

/-! ### The physical field `B e₁` along `gamma` -/

/-- `g = a⁻² + (a′/a) B`, the coefficient of `D_t(B e₁)`. -/
noncomputable def gB (r : ℝ) : ℝ :=
  (StrictC2.a r ^ 2)⁻¹ + StrictC2.da r / StrictC2.a r * Bint r

theorem hasDerivAt_gB (t : ℝ) :
    HasDerivAt gB (-(2 * StrictC2.da t) / StrictC2.a t ^ 3 +
      ((StrictC2.dda t * StrictC2.a t - StrictC2.da t * StrictC2.da t) / StrictC2.a t ^ 2 * Bint t +
        StrictC2.da t / StrictC2.a t * (StrictC2.a t ^ 2)⁻¹)) t :=
  (hasDerivAt_aInvSq t).add ((hasDerivAt_ratio t).mul (hasDerivAt_Bint t))

/-- `g′ + (a′/a) g = (a″/a) B`. -/
theorem gB_identity (t : ℝ) :
    -(2 * StrictC2.da t) / StrictC2.a t ^ 3 +
      ((StrictC2.dda t * StrictC2.a t - StrictC2.da t * StrictC2.da t) / StrictC2.a t ^ 2 * Bint t +
        StrictC2.da t / StrictC2.a t * (StrictC2.a t ^ 2)⁻¹) +
      StrictC2.da t / StrictC2.a t * gB t =
    StrictC2.dda t / StrictC2.a t * Bint t := by
  have ha := (StrictC2.a_pos t).ne'
  simp only [gB]
  field_simp
  ring

theorem covD_gam_B (t : ℝ) :
    StrictC2.metric.covD StrictC2.gam (fun r => Bint r • (StrictC2.ev 1 : E4)) t =
      gB t • StrictC2.ev 1 := by
  rw [covD_gam_field ((hasDerivAt_Bint t).smul_const (StrictC2.ev 1 : E4))]
  simp only [gB, add_smul]
  simp [StrictC2.ev]

theorem covD_gam_gB (t : ℝ) :
    StrictC2.metric.covD StrictC2.gam (fun r => gB r • (StrictC2.ev 1 : E4)) t =
      (StrictC2.dda t / StrictC2.a t * Bint t) • StrictC2.ev 1 := by
  rw [covD_gam_field ((hasDerivAt_gB t).smul_const (StrictC2.ev 1 : E4)), ← gB_identity t]
  simp [StrictC2.ev, add_smul]

theorem covDA_bField (t : ℝ) :
    S.covDA gamma (physField gamma (fun r => Bint r • (StrictC2.ev 1 : E4))) t =
      physField gamma (fun r => gB r • (StrictC2.ev 1 : E4)) t := by
  rw [covDA_physField (gamma_curveDiff t) ((hasDerivAt_Bint t).smul_const _).differentiableAt,
    H_comp_gamma]
  simp only [physField]
  rw [covD_gam_B]

theorem covDA_gField (t : ℝ) :
    S.covDA gamma (physField gamma (fun r => gB r • (StrictC2.ev 1 : E4))) t =
      physField gamma (fun r => (StrictC2.dda r / StrictC2.a r * Bint r) • (StrictC2.ev 1 : E4))
        t := by
  rw [covDA_physField (gamma_curveDiff t) ((hasDerivAt_gB t).smul_const _).differentiableAt,
    H_comp_gamma]
  simp only [physField]
  rw [covD_gam_gB]

theorem riemA_bField (t : ℝ) :
    S.riemA gamma (physField gamma (fun r => Bint r • (StrictC2.ev 1 : E4))) (vel gamma)
        (vel gamma) t =
      physField gamma
        (fun r => (-(StrictC2.dda r / StrictC2.a r * Bint r)) • (StrictC2.ev 1 : E4)) t := by
  rw [vel_gamma_eq, riemA_physField]
  simp only [physField]
  congr 1
  rw [← LorentzMetricC2.riemOp_apply, map_smul, LorentzMetricC2.riemOp_apply, riem_e1_e0_e0,
    H_gamma_zero, smul_smul]
  congr 1
  ring

/-- **The physical field `B e₁` is an actual Jacobi field along `gamma` on `ℝ`.** -/
theorem bField_isJacobi :
    S.IsJacobiAlong gamma (physField gamma (fun r => Bint r • (StrictC2.ev 1 : E4))) univ := by
  refine isJacobiAlong_physField (fun t _ => gamma_curveDiff t)
    (fun t _ => ((hasDerivAt_Bint t).smul_const _).differentiableAt)
    (fun t _ => ((hasDerivAt_gB t).smul_const _).differentiableAt) (funext covDA_bField)
    fun t _ => ?_
  rw [covDA_gField, riemA_bField, physField_add, physField_eq_zero_iff]
  simp

end TwoChart

end SingularityLab.Geometry
