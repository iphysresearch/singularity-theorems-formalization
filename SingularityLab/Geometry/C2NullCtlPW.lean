import SingularityLab.Geometry.C2NullMain
import SingularityLab.Geometry.SG25CtlSpec
import SingularityLab.Geometry.C2ConjCtlPW

/-!
# SG-25 §6.1, §6.2, §7.1: plane-wave controls (`q ≡ 2`, same actual object `Spw`)

* null axis `γN = (t,0,0,0)`: actual geodesic, `D_t = d/dt` on the axis, `R(U,K)K = U₂e₂ + U₃e₃`;
  `J = sin t e₂` is an actual `C²` Jacobi field, actual conjugacy `(0,π)`; the general null main
  root is **called** on `(0,0,π,2π)` and `(−1,0,π,2π)`.
* `V = sin(t/2) e₂`: `q_V = (−3 + 5 cos t)/8`, `I = −3π/4`, `c = −3/8`, `h₀ = −5 sin t/8`,
  `Z₀ = (5 sin t/8) e_v`; the actual corrected radial family is identified (maximal-geodesic
  uniqueness) with `(t, 5s² sin t/16, s sin(t/2), 0)`, energy `−3s²/8`; the correction bridge is
  **called** with the given parallel `L = e_v`.
* uncorrected family `(t, 0, s sin(t/2), 0)`, energy `s²(−3 + 5 cos t)/8`, positive at `t = 0`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace PlaneWave

open Minkowski (E4 ev)
open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

theorem gamN_geo_pw : SG23Spec.Spw.IsSpacetimeGeodesic gamN univ := by
  have hg := isGeodesic_axisLine (q := fun _ : ℝ => (2 : ℝ)) contDiff_const (p := 0) (V := vN)
    (by simp) (by simp) (by simp [vN]) (by simp [vN])
  have he : (fun s : ℝ => (0 : E4) + s • vN) = gamN := funext fun s => by simp [gamN]
  rw [he] at hg
  exact (LorentzSpacetime.toC2_isSpacetimeGeodesic_iff _ gamN univ).2
    (isSpacetimeGeodesic_of_isGeodesic contDiff_const hg)

theorem vN_eq_ev : vN = (ev 0 : E4) := by
  ext k; fin_cases k <;> simp [vN, ev]

/-- On the null axis the actual covariant derivative is the ordinary derivative. -/
theorem covDA_gamN {F : ℝ → E4} {F' : E4} {t : ℝ} (hF : HasDerivAt F F' t) :
    SG23Spec.Spw.covDA gamN F t = F' := by
  have h1 : (fun s => chartAt E4 (gamN t) (gamN s)) = gamN := funext fun s => chartAt_apply _ _
  unfold LorentzSpacetimeC2.covDA
  rw [h1, rep_pwT gamN F t]
  show deriv F t + (metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).Γ (gamN t)
    (deriv gamN t) (F t) = _
  rw [Γ_axis contDiff_const (gamN_two t) (gamN_three t), hF.deriv]
  simp

theorem alongDiffAt_gamN {F : ℝ → E4} {t : ℝ} (hF : DifferentiableAt ℝ F t) :
    AlongDiffAt gamN F t := by
  unfold AlongDiffAt
  rw [rep_pwT gamN _ t]
  exact hF

theorem riemA_gamN (U : ℝ → E4) (t : ℝ) :
    SG23Spec.Spw.riemA gamN U (vel gamN) (vel gamN) t = (U t 2) • ev 2 + (U t 3) • ev 3 := by
  show (metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).riem (chartAt E4 (gamN t) (gamN t))
    (U t) (vel gamN t) (vel gamN t) = _
  rw [chartAt_apply, vel_gamN, riem_eq contDiff_const]
  ext k
  fin_cases k <;> simp [Rf, vN, ev]

theorem vel_gamN_ev (t : ℝ) : vel (E := E4) gamN t = ev 0 := by rw [vel_gamN, vN_eq_ev]

theorem ev_zero_ne_zero : (ev 0 : E4) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [ev] at this

theorem gamN_nullC2 (t : ℝ) :
    SG23Spec.Spw.gA gamN (vel gamN) (vel gamN) t = 0 :=
  (gamN_null (q := fun _ : ℝ => (2 : ℝ)) contDiff_const t).2.1

theorem gamN_fut (t : ℝ) : SG23Spec.Spw.IsFutureVecC2 (gamN t) (vel gamN t) := by
  rw [isFutureVecC2_pw, (gamN_null (q := fun _ : ℝ => (2 : ℝ)) contDiff_const t).2.2]
  norm_num

theorem covDA_jPW_N (t : ℝ) : SG23Spec.Spw.covDA gamN SG24Spec.jPW t = Real.cos t • ev 2 :=
  covDA_gamN ((Real.hasDerivAt_sin t).smul_const (ev 2 : E4))

theorem jPW_jacobi_N : SG23Spec.Spw.IsJacobiAlong gamN SG24Spec.jPW univ := by
  intro t _
  have hcov : SG23Spec.Spw.covDA gamN SG24Spec.jPW = fun r => Real.cos r • ev 2 :=
    funext covDA_jPW_N
  refine ⟨⟨alongDiffAt_gamN (Real.differentiableAt_sin.smul_const _), ?_⟩, ?_⟩
  · rw [hcov]; exact alongDiffAt_gamN (Real.differentiableAt_cos.smul_const _)
  · rw [hcov, covDA_gamN ((Real.hasDerivAt_cos t).smul_const (ev 2 : E4)), riemA_gamN]
    simp [SG24Spec.jPW, ev]

theorem pw_conjN : SG23Spec.Spw.IsConjugateAlong gamN univ 0 Real.pi :=
  ⟨gamN_geo_pw, mem_univ _, mem_univ _, Real.pi_pos, SG24Spec.jPW, jPW_jacobi_N, jPW_zero,
    by rw [covDA_jPW_N, Real.cos_zero, one_smul]; exact ev_two_ne_zero, jPW_pi⟩

end PlaneWave

open PlaneWave
open Minkowski (E4 ev)
open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

/-- **§6.1** (`ControlPWNullConjugate`): the general null main root is called twice. -/
theorem controlPWNullConjugate : SG25Spec.ControlPWNullConjugate := by
  have hv0 : vel (E := E4) gamN 0 ≠ 0 := by rw [vel_gamN_ev]; exact ev_zero_ne_zero
  refine ⟨gamN_geo_pw, jPW_jacobi_N, covDA_jPW_N, jPW_zero, jPW_pi,
    by rw [covDA_jPW_N, Real.cos_zero, one_smul], ev_two_ne_zero, pw_conjN, vel_gamN_ev,
    ev_zero_ne_zero, gamN_nullC2, gamN_fut, ?_, ?_⟩
  · exact LorentzSpacetimeC2.nullConjugateConnection SG23Spec.Spw gamN univ 0 (2 * Real.pi) 0
      Real.pi gamN_geo_pw (subset_univ _) le_rfl (by linarith [Real.pi_pos]) pw_conjN hv0
      (gamN_nullC2 0) (fun t _ => gamN_fut t)
  · exact LorentzSpacetimeC2.nullConjugateConnection SG23Spec.Spw gamN univ (-1) (2 * Real.pi) 0
      Real.pi gamN_geo_pw (subset_univ _) (by norm_num) (by linarith [Real.pi_pos]) pw_conjN hv0
      (gamN_nullC2 0) (fun t _ => gamN_fut t)

namespace PlaneWave

theorem c1Along_vPW_N : C1Along gamN SG23Spec.vPW univ := fun t _ => by
  rw [rep_pwT gamN _ t]
  show ContDiffAt ℝ 1 (fun r => Real.sin (r / 2) • (ev 2 : E4)) t
  fun_prop

theorem covDA_vPW_N (t : ℝ) :
    SG23Spec.Spw.covDA gamN SG23Spec.vPW t = ((1 / 2) * Real.cos (t / 2)) • ev 2 :=
  covDA_gamN (hasDerivAt_vPW t)

theorem riemA_vPW_N (t : ℝ) :
    SG23Spec.Spw.riemA gamN SG23Spec.vPW (vel gamN) (vel gamN) t = SG23Spec.vPW t := by
  rw [riemA_gamN]
  ext k
  fin_cases k <;> simp [SG23Spec.vPW, ev]

theorem half_trig (t : ℝ) : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
  have h := Real.cos_two_mul (t / 2)
  rwa [show 2 * (t / 2) = t by ring] at h

theorem indexDensity_vPW_N (t : ℝ) :
    SG23Spec.Spw.indexDensity gamN SG23Spec.vPW t = (-3 + 5 * Real.cos t) / 8 := by
  simp only [LorentzSpacetimeC2.indexDensity]
  rw [gA_pw, gA_pw, covDA_vPW_N, riemA_vPW_N]
  simp only [g_apply, H, gamN, vN, SG23Spec.vPW, ev]
  simp
  have hc := half_trig t
  have hs := Real.sin_sq_add_cos_sq (t / 2)
  linear_combination (-5 / 8) * hc - hs

theorem indexForm_vPW_N :
    SG23Spec.Spw.indexForm gamN SG23Spec.vPW 0 (2 * Real.pi) = -(3 * Real.pi / 4) := by
  show (∫ t in (0 : ℝ)..(2 * Real.pi), SG23Spec.Spw.indexDensity gamN SG23Spec.vPW t) = _
  simp_rw [indexDensity_vPW_N]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add intervalIntegrable_const
    ((Real.continuous_cos.intervalIntegrable _ _).const_mul 5), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_cos, Real.sin_two_pi, Real.sin_zero, smul_eq_mul]
  ring

theorem corrSlope_PW : SG23Spec.Spw.corrSlope gamN SG23Spec.vPW (fun _ => (0 : E4))
    (fun _ => (0 : E4)) 0 (2 * Real.pi) (2 * Real.pi) (2 * Real.pi) = -(3 / 8) := by
  simp only [LorentzSpacetimeC2.corrSlope, LorentzSpacetimeC2.indexForm_zero_field,
    indexForm_vPW_N]
  have := Real.pi_pos
  field_simp
  ring

theorem corrH0_PW (t : ℝ) : SG23Spec.Spw.corrH0 gamN SG23Spec.vPW (fun _ => (0 : E4))
    (fun _ => (0 : E4)) 0 (2 * Real.pi) (2 * Real.pi) (2 * Real.pi) t = -(5 * Real.sin t / 8) := by
  simp only [LorentzSpacetimeC2.corrH0, LorentzSpacetimeC2.corrPrim, corrSlope_PW]
  rw [intervalIntegral.integral_congr (g := fun r => (-(5 / 8 : ℝ)) * Real.cos r)
    (fun r _ => by beta_reduce; rw [indexDensity_vPW_N]; ring),
    intervalIntegral.integral_const_mul, integral_cos, Real.sin_zero]
  ring

theorem corrZ0_PW (t : ℝ) : SG23Spec.Spw.corrZ0 gamN SG23Spec.vPW (fun _ => (0 : E4))
    (fun _ => (0 : E4)) (fun _ => ev 1) 0 (2 * Real.pi) (2 * Real.pi) (2 * Real.pi) t =
    SG25Spec.zPW t := by
  simp only [LorentzSpacetimeC2.corrZ0, corrField, corrH0_PW, SG25Spec.zPW, neg_neg]

theorem line_radial {W : E4} (hW : W 0 = 0) (t s : ℝ) :
    SG23Spec.Spw.maxGeo (gamN t) W 0 s = gamN t + s • W := by
  obtain ⟨-, -, -, -, huniq⟩ := SG23Spec.Spw.maxGeo_spec (gamN t) W 0
  have hgeo : SG23Spec.Spw.IsSpacetimeGeodesic (fun σ => gamN t + σ • W) univ :=
    (LorentzSpacetime.toC2_isSpacetimeGeodesic_iff _ _ univ).2
      (isSpacetimeGeodesic_of_isGeodesic contDiff_const
        (isGeodesic_transverseLine (p := gamN t) hW))
  have hvel : vel (E := E4) (fun σ => gamN t + σ • W) 0 = W := by
    rw [vel_eq]
    exact ((hasDerivAt_id (0 : ℝ)).smul_const W).const_add (gamN t) |>.deriv.trans (by simp)
  obtain ⟨-, heq⟩ := huniq _ univ hgeo (mem_univ _) (by simp) hvel
  exact (heq (mem_univ s)).symm

theorem famCorrPW_eq (s t : ℝ) : SG25Spec.famCorrPW s t =
    gamN t + s • (SG23Spec.vPW t + (s / 2) • SG25Spec.zPW t) := by
  ext k
  fin_cases k <;> simp [SG25Spec.famCorrPW, gamN, vN, SG23Spec.vPW, SG25Spec.zPW, ev]
  ring


theorem famUncPW_eq (s t : ℝ) : SG25Spec.famUncPW s t = gamN t + s • SG23Spec.vPW t := by
  ext k
  fin_cases k <;> simp [SG25Spec.famUncPW, gamN, vN, SG23Spec.vPW, ev]

theorem corrVar_PW (s t : ℝ) :
    SG23Spec.Spw.corrVar gamN SG23Spec.vPW SG25Spec.zPW s t = SG25Spec.famCorrPW s t := by
  rw [famCorrPW_eq]
  exact line_radial (by simp [SG23Spec.vPW, SG25Spec.zPW, ev]) t s

theorem radialVar_unc (s t : ℝ) :
    SG23Spec.Spw.radialVar gamN SG23Spec.vPW s t = SG25Spec.famUncPW s t := by
  rw [famUncPW_eq]
  exact line_radial (by simp [SG23Spec.vPW, ev]) t s

theorem hasDerivAt_zPW (t : ℝ) :
    HasDerivAt SG25Spec.zPW ((5 * Real.cos t / 8) • ev 1) t := by
  have h := (((Real.hasDerivAt_sin t).const_mul 5).div_const 8).smul_const (ev 1 : E4)
  exact h

theorem hasDerivAt_famCorrPW (s t : ℝ) : HasDerivAt (SG25Spec.famCorrPW s)
    (vN + s • (((1 / 2) * Real.cos (t / 2)) • ev 2 + (s / 2) • ((5 * Real.cos t / 8) • ev 1))) t := by
  have hf : SG25Spec.famCorrPW s =
      fun r => gamN r + s • (SG23Spec.vPW r + (s / 2) • SG25Spec.zPW r) :=
    funext fun r => famCorrPW_eq s r
  rw [hf]
  have hg : HasDerivAt gamN vN t := by
    have h : HasDerivAt (fun s : ℝ => s • vN) vN t := by
      simpa using (hasDerivAt_id t).smul_const vN
    exact h
  exact hg.fun_add (((hasDerivAt_vPW t).fun_add
 ((hasDerivAt_zPW t).const_smul (s / 2))).const_smul s)

theorem hasDerivAt_famUncPW (s t : ℝ) : HasDerivAt (SG25Spec.famUncPW s)
    (vN + s • (((1 / 2) * Real.cos (t / 2)) • ev 2)) t := by
  have hf : SG25Spec.famUncPW s = fun r => gamN r + s • SG23Spec.vPW r :=
    funext fun r => famUncPW_eq s r
  rw [hf]
  have hg : HasDerivAt gamN vN t := by
    have h : HasDerivAt (fun s : ℝ => s • vN) vN t := by
      simpa using (hasDerivAt_id t).smul_const vN
    exact h
  exact hg.fun_add ((hasDerivAt_vPW t).const_smul s)


theorem corrSlice_PW (s : ℝ) :
    SG23Spec.Spw.corrSlice gamN SG23Spec.vPW SG25Spec.zPW s = SG25Spec.famCorrPW s :=
  funext fun t => corrVar_PW s t

theorem radialSlice_unc (s : ℝ) :
    SG23Spec.Spw.radialSlice gamN SG23Spec.vPW s = SG25Spec.famUncPW s :=
  funext fun t => radialVar_unc s t

theorem corrEnergy_PW (s t : ℝ) :
    SG23Spec.Spw.corrEnergy gamN SG23Spec.vPW SG25Spec.zPW s t = -(3 * s ^ 2 / 8) := by
  simp only [LorentzSpacetimeC2.corrEnergy]
  rw [corrSlice_PW, gA_pw, vel_eq, (hasDerivAt_famCorrPW s t).deriv]
  simp only [g_apply, H, SG25Spec.famCorrPW, vN, ev]
  simp
  have hc := half_trig t
  have hs := Real.sin_sq_add_cos_sq (t / 2)
  linear_combination (-5 * s ^ 2 / 8) * hc - s ^ 2 * hs

theorem energy_unc (s t : ℝ) :
    SG23Spec.Spw.energyDensity gamN SG23Spec.vPW s t = s ^ 2 * (-3 + 5 * Real.cos t) / 8 := by
  simp only [LorentzSpacetimeC2.energyDensity]
  rw [radialSlice_unc, gA_pw, vel_eq, (hasDerivAt_famUncPW s t).deriv]
  simp only [g_apply, H, SG25Spec.famUncPW, vN, ev]
  simp
  have hc := half_trig t
  have hs := Real.sin_sq_add_cos_sq (t / 2)
  linear_combination (-5 * s ^ 2 / 8) * hc - s ^ 2 * hs

theorem contDiff_famCorrPW (s : ℝ) : ContDiff ℝ 1 (SG25Spec.famCorrPW s) := by
  have hf : SG25Spec.famCorrPW s =
      fun r => r • vN + s • (Real.sin (r / 2) • (ev 2 : E4) + (s / 2) • ((5 * Real.sin r / 8) • ev 1)) :=
    funext fun r => by rw [famCorrPW_eq]; rfl
  rw [hf]
  fun_prop

theorem future_famCorrPW {s : ℝ} (hs : |s| < 1) (t : ℝ) :
    SG23Spec.Spw.IsFutureVecC2 (SG25Spec.famCorrPW s t)
      (vN + s • (((1 / 2) * Real.cos (t / 2)) • ev 2 + (s / 2) • ((5 * Real.cos t / 8) • ev 1))) := by
  rw [isFutureVecC2_pw, g_tau_left]
  have hH : 0 ≤ H (fun _ : ℝ => (2 : ℝ)) (SG25Spec.famCorrPW s t) := by
    simp only [H]; positivity
  have hs2 : s ^ 2 < 1 := by
    have := sq_lt_one_iff_abs_lt_one s |>.2 hs; exact this
  have hcos := Real.neg_one_le_cos t
  simp [vN, ev]
  nlinarith [sq_nonneg s]

end PlaneWave

/-- **§6.2** (`ControlPWCorrection`): explicit correction, through the correction bridge. -/
theorem controlPWCorrection : SG25Spec.ControlPWCorrection := by
  have hpar : SG23Spec.Spw.IsParallelAlong gamN (fun _ => (ev 1 : E4)) univ := fun t _ =>
    ⟨alongDiffAt_gamN (differentiableAt_const _), covDA_gamN (hasDerivAt_const t _)⟩
  have hLg : ∀ t : ℝ, SG23Spec.Spw.gA gamN (vel gamN) (fun _ => (ev 1 : E4)) t = -1 := fun t => by
    rw [gA_pw, vel_gamN]; simp [g_apply, vN, ev]
  have horth : ∀ t : ℝ, SG23Spec.Spw.gA gamN SG23Spec.vPW (vel gamN) t = 0 := fun t => by
    rw [gA_pw, vel_gamN]; simp [g_apply, vN, SG23Spec.vPW, ev]
  have hv2pi : SG23Spec.vPW (2 * Real.pi) = 0 := by
    simp [SG23Spec.vPW, show 2 * Real.pi / 2 = Real.pi by ring]
  have hv0 : SG23Spec.vPW 0 = 0 := by simp [SG23Spec.vPW]
  refine ⟨hpar, hLg, c1Along_vPW_N, horth, indexDensity_vPW_N, indexForm_vPW_N, corrSlope_PW,
    corrH0_PW, corrZ0_PW, corrVar_PW, corrEnergy_PW, fun s hs0 hs => ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [corrSlice_PW]
    intro t _
    have hvel : vel (E := E4) (SG25Spec.famCorrPW s) t = vN + s • (((1 / 2) * Real.cos (t / 2)) •
        ev 2 + (s / 2) • ((5 * Real.cos t / 8) • ev 1)) := by
      rw [vel_eq]; exact (hasDerivAt_famCorrPW s t).deriv
    refine ⟨(contDiff_famCorrPW s).continuous.continuousAt, ?_, ?_, ?_⟩
    · simp only [chartAt_apply]; exact (contDiff_famCorrPW s).contDiffAt
    · have h := corrEnergy_PW s t
      simp only [LorentzSpacetimeC2.corrEnergy, corrSlice_PW] at h
      rw [h]
      have : 0 < s ^ 2 := sq_pos_iff.2 hs0
      linarith
    · rw [hvel]; exact future_famCorrPW hs t
  · rw [corrVar_PW]; ext k; fin_cases k <;> simp [SG25Spec.famCorrPW, gamN, vN]
  · rw [corrVar_PW]; ext k
    fin_cases k <;> simp [SG25Spec.famCorrPW, gamN, vN, show 2 * Real.pi / 2 = Real.pi by ring]
  · exact LorentzSpacetimeC2.nullCorrectionBridge SG23Spec.Spw gamN univ SG23Spec.vPW
      (fun _ => (0 : E4)) (fun _ => (0 : E4)) (fun _ => ev 1) 0 (2 * Real.pi) (2 * Real.pi)
      (2 * Real.pi) gamN_geo_pw (by linarith [Real.pi_pos]) (subset_univ _)
      (by linarith [Real.pi_pos]) le_rfl le_rfl (fun t _ => gamN_nullC2 t)
      (fun t _ => by rw [vel_gamN_ev]; exact ev_zero_ne_zero) (fun t _ => gamN_fut t)
      c1Along_vPW_N c1Along_zero_field c1Along_zero_field

      (fun t _ => horth t) (fun t _ => by simp [LorentzSpacetimeC2.gA])
      (fun t _ => by simp [LorentzSpacetimeC2.gA]) hv0 hv2pi rfl rfl
      (by
        have h1 := indexForm_vPW_N
        have h2 := SG23Spec.Spw.indexForm_zero_field (γ := gamN) (2 * Real.pi) (2 * Real.pi)
        linarith [Real.pi_pos])

      hpar (fun t _ => hLg t)

/-- **§7.1** (`NegativeUncorrectedPW`). -/
theorem negativeUncorrectedPW : SG25Spec.NegativeUncorrectedPW := by
  refine ⟨indexForm_vPW_N, radialVar_unc, energy_unc, fun s hs0 => ?_, corrEnergy_PW⟩
  have h0 : SG23Spec.Spw.energyDensity gamN SG23Spec.vPW s 0 = s ^ 2 / 4 := by
    rw [energy_unc, Real.cos_zero]; ring
  have hpos : 0 < SG23Spec.Spw.energyDensity gamN SG23Spec.vPW s 0 := by
    rw [h0]; have := sq_pos_iff.2 hs0; linarith
  refine ⟨h0, hpos, fun h => ?_⟩
  have h1 := (h 0 ⟨le_rfl, by linarith [Real.pi_pos]⟩).2.2.1
  have h2 : SG23Spec.Spw.energyDensity gamN SG23Spec.vPW s 0 < 0 := h1
  linarith

end SingularityLab.Geometry

