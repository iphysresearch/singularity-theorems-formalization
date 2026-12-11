import SingularityLab.Geometry.C2ConjMain
import SingularityLab.Geometry.SG24CtlSpec
import SingularityLab.Geometry.C2RadialCtlPW

/-!
# SG-24 §6.1 and §7.1: the actual plane wave `q ≡ 2` (same `C²` object `SG23Spec.Spw`)

* `J = sin t e_x` is proved to be an actual `C²` Jacobi field from the same metric/`Γ`/`R`
  (`Γ = 0` on the axis, `R(e_x, γ')γ' = e_x`), `D_tJ(0) = e_x ≠ 0`, `J 0 = J π = 0`: the new
  conjugacy `(0, π)` holds (not assumed).
* §6.1: the general root `conjugateLonger` is **called** on `[0, 2π]`, `t₀ = 0` (degenerate first
  piece), `t₁ = π`; no SG-23 `sin(t/2)` field and no smooth non-maximality result is used.
* §7.1: on `[0, π]` (conjugate point at the end) the actual radial family is identified with
  `(t, t/2, s sin t, 0)` by maximal-geodesic uniqueness (transverse lines are geodesics), its energy
  density is `−1 + s² cos 2t`, the SG-23 general root gives `L₁(0) = 0`, `L₁'(0) = −I = 0`, and for
  `|s| < 1` every slice is a fixed-endpoint `C¹` future-timelike curve with `L(s) ≤ π`
  (`√x ≤ (x + 1)/2`, `∫₀^π cos 2t = 0`).  This only says that this actual family has no strict
  gain; it is not a maximality statement over all curves.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace PlaneWave

open Minkowski (E4 ev)
open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

theorem covDA_pw_e2 {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    SG23Spec.Spw.covDA gamT (fun r => f r • ev 2) t = f' • ev 2 := by
  have h1 : (fun s => chartAt E4 (gamT t) (gamT s)) = gamT := funext fun s => chartAt_apply _ _
  unfold LorentzSpacetimeC2.covDA
  rw [h1, rep_pwT gamT _ t]
  show deriv (fun r => f r • ev 2) t + (metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).Γ (gamT t)
    (deriv gamT t) (f t • ev 2) = _
  rw [Γ_axis contDiff_const (gamT_two t) (gamT_three t), (hf.smul_const (ev 2 : E4)).deriv]
  simp

theorem riemA_pw_e2 (c : ℝ → ℝ) (t : ℝ) :
    SG23Spec.Spw.riemA gamT (fun r => c r • ev 2) (vel gamT) (vel gamT) t = c t • ev 2 := by
  show (metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).riem (chartAt E4 (gamT t) (gamT t))
    (c t • ev 2) (vel gamT t) (vel gamT t) = c t • ev 2
  rw [chartAt_apply, vel_gamT, riem_eq contDiff_const]
  ext k
  fin_cases k <;> simp [Rf, vT, ev]

theorem alongDiffAt_pw_e2 {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    AlongDiffAt gamT (fun r => f r • ev 2) t := by
  unfold AlongDiffAt
  rw [rep_pwT gamT _ t]
  exact hf.smul_const (ev 2 : E4)

theorem covDA_jPW (t : ℝ) : SG23Spec.Spw.covDA gamT SG24Spec.jPW t = Real.cos t • ev 2 :=
  covDA_pw_e2 (Real.hasDerivAt_sin t)

theorem riemA_jPW (t : ℝ) :
    SG23Spec.Spw.riemA gamT SG24Spec.jPW (vel gamT) (vel gamT) t = SG24Spec.jPW t :=
  riemA_pw_e2 Real.sin t

theorem jPW_jacobi : SG23Spec.Spw.IsJacobiAlong gamT SG24Spec.jPW univ := by
  intro t _
  have hcov : SG23Spec.Spw.covDA gamT SG24Spec.jPW = fun r => Real.cos r • ev 2 :=
    funext covDA_jPW
  refine ⟨⟨alongDiffAt_pw_e2 (Real.differentiableAt_sin), ?_⟩, ?_⟩
  · rw [hcov]; exact alongDiffAt_pw_e2 Real.differentiableAt_cos
  · rw [hcov, covDA_pw_e2 (Real.hasDerivAt_cos t), riemA_jPW]
    simp [SG24Spec.jPW]

theorem ev_two_ne_zero : (ev 2 : E4) ≠ 0 := by
  intro h
  have := congrFun h 2
  simp [ev] at this

theorem jPW_zero : SG24Spec.jPW 0 = 0 := by simp [SG24Spec.jPW]

theorem jPW_pi : SG24Spec.jPW Real.pi = 0 := by simp [SG24Spec.jPW]

theorem pw_conj : SG23Spec.Spw.IsConjugateAlong gamT univ 0 Real.pi :=
  ⟨gamT_geo_pw, mem_univ _, mem_univ _, Real.pi_pos, SG24Spec.jPW, jPW_jacobi, jPW_zero,
    by rw [covDA_jPW, Real.cos_zero, one_smul]; exact ev_two_ne_zero, jPW_pi⟩

theorem pw_unit (t : ℝ) :
    SG23Spec.Spw.gA gamT (vel gamT) (vel gamT) t = -1 :=
  (gamT_timelike (q := fun _ : ℝ => (2 : ℝ)) contDiff_const t).2.1

theorem pw_fut (t : ℝ) : SG23Spec.Spw.IsFutureVecC2 (gamT t) (vel gamT t) :=
  (gamT_timelike (q := fun _ : ℝ => (2 : ℝ)) contDiff_const t).1.2

theorem isFutureVecC2_pw (x v : E4) :
    SG23Spec.Spw.IsFutureVecC2 x v ↔
      g (fun _ : ℝ => (2 : ℝ)) x (tau (fun _ : ℝ => (2 : ℝ)) x) v < 0 := by
  show ((spacetime (fun _ : ℝ => (2 : ℝ)) contDiff_const).met x).g (chartAt E4 x x)
    ((spacetime (fun _ : ℝ => (2 : ℝ)) contDiff_const).timeAt x) v < 0 ↔ _
  rw [met_g_apply, timeAt_eq]

/-- Transverse straight lines (`V 0 = 0`) are geodesics of the plane wave. -/
theorem isGeodesic_transverseLine {p V : E4} (hV0 : V 0 = 0) :
    (metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).IsGeodesic (fun s => p + s • V) univ := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => p + s • V) V t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const V).const_add p
  have hderiv : deriv (fun s : ℝ => p + s • V) = fun _ => V := funext fun t => (hd t).deriv
  have hG : ∀ z : E4, (metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).Γ z V V = 0 := fun z => by
    rw [Γ_eq (q := fun _ : ℝ => (2 : ℝ)) contDiff_const]
    ext k
    fin_cases k <;> simp [Gam, hV0]
  refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty, fun _ _ => mem_univ _,
    fun t _ => by rw [hderiv]; exact hd t, fun t _ => ?_⟩
  rw [hderiv, hG]
  simpa using hasDerivAt_const t V

theorem famPW_eq (s t : ℝ) : SG24Spec.famPW s t = gamT t + s • SG24Spec.jPW t := by
  simp only [SG24Spec.famPW, SG24Spec.jPW, smul_smul]

/-- **Identification of the actual radial family** of `J` with `(t, t/2, s sin t, 0)`. -/
theorem radialVar_jPW (s t : ℝ) :
    s ∈ SG23Spec.Spw.radialDom gamT SG24Spec.jPW t ∧
      SG23Spec.Spw.radialVar gamT SG24Spec.jPW s t = SG24Spec.famPW s t := by
  obtain ⟨-, -, -, -, huniq⟩ := SG23Spec.Spw.maxGeo_spec (gamT t) (SG24Spec.jPW t) 0
  have hgeo : SG23Spec.Spw.IsSpacetimeGeodesic (fun σ => gamT t + σ • SG24Spec.jPW t) univ :=
    (LorentzSpacetime.toC2_isSpacetimeGeodesic_iff _ _ univ).2
      (isSpacetimeGeodesic_of_isGeodesic contDiff_const
        (isGeodesic_transverseLine (p := gamT t) (by simp [SG24Spec.jPW, ev])))
  have hvel : vel (E := E4) (fun σ => gamT t + σ • SG24Spec.jPW t) 0 = SG24Spec.jPW t := by
    rw [vel_eq]
    exact ((hasDerivAt_id (0 : ℝ)).smul_const (SG24Spec.jPW t)).const_add (gamT t) |>.deriv.trans
      (by simp)
  obtain ⟨hsub, heq⟩ := huniq _ univ hgeo (mem_univ _) (by simp) hvel
  refine ⟨hsub (mem_univ s), ?_⟩
  rw [famPW_eq]
  exact (heq (mem_univ s)).symm

theorem radialSlice_jPW (s : ℝ) :
    SG23Spec.Spw.radialSlice gamT SG24Spec.jPW s = SG24Spec.famPW s :=
  funext fun t => (radialVar_jPW s t).2

theorem hasDerivAt_famPW (s t : ℝ) :
    HasDerivAt (SG24Spec.famPW s) (vT + (s * Real.cos t) • ev 2) t := by
  have h1 : HasDerivAt gamT vT t := by
    have h : HasDerivAt (fun s : ℝ => s • vT) vT t := by
      simpa using (hasDerivAt_id t).smul_const vT
    exact h
  have h2 : HasDerivAt (fun r => s * Real.sin r) (s * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul s
  exact h1.add (h2.smul_const (ev 2 : E4))

theorem vel_famPW (s t : ℝ) :
    vel (E := E4) (SG24Spec.famPW s) t = vT + (s * Real.cos t) • ev 2 := by
  rw [vel_eq]; exact (hasDerivAt_famPW s t).deriv

theorem energy_jPW (s t : ℝ) :
    SG23Spec.Spw.energyDensity gamT SG24Spec.jPW s t = -1 + s ^ 2 * Real.cos (2 * t) := by
  show SG23Spec.Spw.gA (SG23Spec.Spw.radialSlice gamT SG24Spec.jPW s)
    (vel (SG23Spec.Spw.radialSlice gamT SG24Spec.jPW s))
    (vel (SG23Spec.Spw.radialSlice gamT SG24Spec.jPW s)) t = _
  rw [radialSlice_jPW, gA_pw, vel_famPW, g_apply]
  simp only [SG24Spec.famPW, H, gamT, vT, ev]
  simp
  have hc := Real.cos_two_mul t
  have hs := Real.sin_sq_add_cos_sq t
  linear_combination (-(s ^ 2)) * hs - s ^ 2 * hc

theorem future_famPW (s t : ℝ) :
    SG23Spec.Spw.IsFutureVecC2 (SG24Spec.famPW s t) (vT + (s * Real.cos t) • ev 2) := by
  rw [isFutureVecC2_pw, g_tau_left]
  have hH : 0 ≤ H (fun _ : ℝ => (2 : ℝ)) (SG24Spec.famPW s t) := by
    simp only [H]; positivity
  simp [vT, ev]
  nlinarith

end PlaneWave

open PlaneWave
open Minkowski (E4 ev)
open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

/-- **SG-24 §6.1 control** (through the general conjugacy root). -/
theorem controlPWConjugate : SG24Spec.ControlPWConjugate := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  refine ⟨jPW_jacobi, covDA_jPW, jPW_zero, jPW_pi, by rw [covDA_jPW, Real.cos_zero, one_smul],
    ev_two_ne_zero, pw_conj, pw_unit, pw_fut, ?_⟩
  exact conjugateLonger (E := E4) (X := E4) SG23Spec.Spw gamT univ 0 (2 * Real.pi) 0 Real.pi
    gamT_geo_pw (subset_univ _) le_rfl (by linarith) pw_conj (fun t _ => pw_unit t)
    (fun t _ => pw_fut t)

/-- **SG-24 §7.1 negative control** (endpoint conjugacy). -/
theorem negativeEndConjugate : SG24Spec.NegativeEndConjugate := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hC1 : C1Along gamT SG24Spec.jPW univ := fun t _ => by
    rw [rep_pwT gamT SG24Spec.jPW t]
    exact (Real.contDiff_sin.smul contDiff_const).contDiffAt
  have horth : ∀ t : ℝ, SG23Spec.Spw.gA gamT SG24Spec.jPW (vel gamT) t = 0 := fun t => by
    rw [gA_pw, vel_gamT, g_apply]; simp [vT, SG24Spec.jPW, ev]
  have hq : ∀ t : ℝ, SG23Spec.Spw.indexDensity gamT SG24Spec.jPW t =
      Real.cos t ^ 2 - Real.sin t ^ 2 := fun t => by
    simp only [LorentzSpacetimeC2.indexDensity]
    rw [gA_pw, gA_pw, covDA_jPW, riemA_jPW, g_apply, g_apply]
    simp [SG24Spec.jPW, ev]
    ring
  have hI : SG23Spec.Spw.indexForm gamT SG24Spec.jPW 0 Real.pi = 0 := by
    show (∫ t in (0 : ℝ)..Real.pi, SG23Spec.Spw.indexDensity gamT SG24Spec.jPW t) = 0
    simp only [hq]
    have hF : ∀ x ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt (fun t : ℝ => Real.sin t * Real.cos t)
        (Real.cos x ^ 2 - Real.sin x ^ 2) x := fun x _ => by
      have := (Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x)
      exact this.congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hF ((by fun_prop : Continuous fun t : ℝ =>
      Real.cos t ^ 2 - Real.sin t ^ 2).intervalIntegrable _ _)]
    simp
  obtain ⟨η, L, R, hη, hLa, hbR, -, hFP, hJP, hEP, hPT, -⟩ :=
    (timelikeSecondVariation (E := E4) (X := E4)) SG23Spec.Spw gamT univ SG24Spec.jPW 0 Real.pi
      gamT_geo_pw hπ (subset_univ _) hC1 (fun t _ => pw_unit t) (fun t _ => pw_fut t) jPW_zero
      jPW_pi (fun t _ => horth t)
  obtain ⟨δ, hδ, -, -, -, L₁, hLd, hL₁0, hL₁d⟩ := hPT
  rw [hI, neg_zero] at hL₁d
  have hne0 : SG23Spec.Spw.covDA gamT SG24Spec.jPW 0 ≠ 0 := by
    rw [covDA_jPW, Real.cos_zero, one_smul]; exact ev_two_ne_zero
  refine ⟨pw_conj, jPW_zero, jPW_pi, hne0, hI, radialVar_jPW, energy_jPW,
    ⟨δ, hδ, L₁, hLd, hL₁0, hL₁d⟩, fun s hs => ?_⟩
  have hs2 : s ^ 2 < 1 := by
    have := abs_lt.1 hs
    nlinarith
  have hneg : ∀ t : ℝ, -1 + s ^ 2 * Real.cos (2 * t) < 0 := fun t => by
    have := Real.cos_le_one (2 * t)
    nlinarith [sq_nonneg s]
  refine ⟨fun t _ => ?_, ?_, ?_, ?_⟩
  · rw [radialSlice_jPW]
    have hcont : Continuous (SG24Spec.famPW s) := by
      unfold SG24Spec.famPW gamT; fun_prop
    refine ⟨hcont.continuousAt, ?_, ?_, ?_⟩
    · have : (fun r => chartAt E4 (SG24Spec.famPW s t) (SG24Spec.famPW s r)) =
          SG24Spec.famPW s := funext fun r => chartAt_apply _ _
      rw [this]
      unfold SG24Spec.famPW gamT
      exact (by fun_prop : ContDiff ℝ 1 fun r : ℝ => r • vT + (s * Real.sin r) • (ev 2 : E4)).contDiffAt
    · have h := energy_jPW s t
      rw [show SG23Spec.Spw.energyDensity gamT SG24Spec.jPW s t =
        SG23Spec.Spw.gA (SG24Spec.famPW s) (vel (SG24Spec.famPW s)) (vel (SG24Spec.famPW s)) t by
          rw [← radialSlice_jPW]; rfl] at h
      rw [h]; exact hneg t
    · rw [vel_famPW]; exact future_famPW s t
  · rw [(radialVar_jPW s 0).2]; simp [SG24Spec.famPW]
  · rw [(radialVar_jPW s Real.pi).2]; simp [SG24Spec.famPW]
  · show (∫ t in (0 : ℝ)..Real.pi, Real.sqrt (-(SG23Spec.Spw.gA
      (SG23Spec.Spw.radialSlice gamT SG24Spec.jPW s)
      (vel (SG23Spec.Spw.radialSlice gamT SG24Spec.jPW s))
      (vel (SG23Spec.Spw.radialSlice gamT SG24Spec.jPW s)) t))) ≤ Real.pi
    have he : ∀ t : ℝ, SG23Spec.Spw.gA (SG23Spec.Spw.radialSlice gamT SG24Spec.jPW s)
        (vel (SG23Spec.Spw.radialSlice gamT SG24Spec.jPW s))
        (vel (SG23Spec.Spw.radialSlice gamT SG24Spec.jPW s)) t = -1 + s ^ 2 * Real.cos (2 * t) :=
      energy_jPW s
    simp only [he]
    have hle : ∀ t ∈ Icc (0 : ℝ) Real.pi, Real.sqrt (-(-1 + s ^ 2 * Real.cos (2 * t))) ≤
        1 - s ^ 2 / 2 * Real.cos (2 * t) := fun t _ => by
      set x := -(-1 + s ^ 2 * Real.cos (2 * t)) with hx
      have hx0 : 0 ≤ x := by rw [hx]; linarith [hneg t]
      have hsq := Real.sq_sqrt hx0
      nlinarith [sq_nonneg (Real.sqrt x - 1)]
    have hi1 : IntervalIntegrable (fun t : ℝ => Real.sqrt (-(-1 + s ^ 2 * Real.cos (2 * t))))
        volume 0 Real.pi := (by fun_prop : Continuous fun t : ℝ =>
          Real.sqrt (-(-1 + s ^ 2 * Real.cos (2 * t)))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ => 1 - s ^ 2 / 2 * Real.cos (2 * t))
        volume 0 Real.pi := (by fun_prop : Continuous fun t : ℝ =>
          1 - s ^ 2 / 2 * Real.cos (2 * t)).intervalIntegrable _ _
    refine (integral_mono_on hπ.le hi1 hi2 hle).trans (le_of_eq ?_)
    have hF : ∀ x ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt
        (fun t : ℝ => t - s ^ 2 / 2 * (Real.sin (2 * t) / 2))
        (1 - s ^ 2 / 2 * Real.cos (2 * x)) x := fun x _ => by
      have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have := (hasDerivAt_id x).sub ((((Real.hasDerivAt_sin (2 * x)).comp x h2).div_const 2).const_mul
        (s ^ 2 / 2))
      exact this.congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hF hi2]
    have : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
    simp [this]

end SingularityLab.Geometry
