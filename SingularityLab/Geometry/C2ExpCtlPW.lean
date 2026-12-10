import SingularityLab.Geometry.C2ExpRadial
import SingularityLab.Geometry.SG26CtlSpec
import SingularityLab.Geometry.C2NullCtlPW

/-!
# SG-26 M4c: plane-wave conjugate control — the actual endpoint differential has a kernel (§7.3)

`SG23Spec.Spw` (`q ≡ 2`, through `toC2`), self chart `e = chartAt E4 0`, nonzero datum
`(0, π e₀)` (not assumed to lie in any near-zero IFT ball):

* `gamNpi t = γN(π t)` is an actual space-time geodesic on `ℝ` (SG-26 actual affine rescaling).
* SG-22 `locRep_along` along this same actual curve identifies the family member of `(0, π e₀)`
  with it (so the actual maximal domain is `ℝ`) and gives `LocRep` at every time; the compact tube
  lemma on `[-1,2]` gives an actual open data neighbourhood with `(−1/2, 3/2)`-legal times on which
  the endpoint map is actually `C¹`, hence actually Fréchet differentiable at `(0, π e₀)`.
* `jPWpi t = (sin(πt)/π) e₂` is an actual Jacobi field along `gamNpi` (axis `Γ = 0`, actual
  curvature `R(U, πe₀)πe₀ = π²(U₂e₂ + U₃e₃)`), with `J 0 = 0`, `D_tJ 0 = e₂`, `J 1 = 0`.
* SG-22 `LocRep.variation` on the data curve `s ↦ (0, π e₀ + s e₂)` gives an actual Jacobi field with
  the same initial data, so by actual Jacobi uniqueness it is `jPWpi`; its time-`1` reading is the
  actual endpoint derivative, hence `D_v expRead(0, π e₀)(e₂) = 0`, `e₂ ≠ 0`: the actual endpoint
  differential is not injective at this legal nonzero datum.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace PlaneWave

open Minkowski (E4 ev)
open ContinuousLinearMap Filter Topology Set Manifold

/-- (Construction) the rescaled null axis `t ↦ γN(π t)`. -/
noncomputable def gamNpi (t : ℝ) : E4 := gamN (Real.pi * t)

theorem gamNpi_geo : SG23Spec.Spw.IsSpacetimeGeodesic gamNpi univ := by
  have := gamN_geo_pw.comp_mul Real.pi_ne_zero
  rwa [preimage_univ] at this

theorem hasDerivAt_gamNpi (t : ℝ) : HasDerivAt gamNpi (Real.pi • ev 0) t := by
  have h := ((hasDerivAt_id' t).const_mul Real.pi).smul_const vN
  rw [mul_one] at h
  exact h.congr_deriv (by rw [vN_eq_ev])

theorem vel_gamNpi (t : ℝ) : vel (E := E4) gamNpi t = Real.pi • ev 0 := by
  show vel (E := E4) (fun s => gamN (Real.pi * s)) t = _
  rw [LorentzSpacetimeC2.vel_mul_reparam, vel_gamN_ev]

theorem covDA_gamNpi {F : ℝ → E4} {F' : E4} {t : ℝ} (hF : HasDerivAt F F' t) :
    SG23Spec.Spw.covDA gamNpi F t = F' := by
  have h1 : (fun s => chartAt E4 (gamNpi t) (gamNpi s)) = gamNpi :=
    funext fun s => chartAt_apply _ _
  unfold LorentzSpacetimeC2.covDA
  rw [h1, rep_pwT gamNpi F t]
  show deriv F t + (metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).Γ (gamNpi t)
    (deriv gamNpi t) (F t) = _
  rw [Γ_axis contDiff_const (z := gamNpi t) (gamN_two _) (gamN_three _), hF.deriv]
  simp

theorem alongDiffAt_gamNpi {F : ℝ → E4} {t : ℝ} (hF : DifferentiableAt ℝ F t) :
    AlongDiffAt gamNpi F t := by
  unfold AlongDiffAt
  rw [rep_pwT gamNpi _ t]
  exact hF

theorem riemA_gamNpi (U : ℝ → E4) (t : ℝ) :
    SG23Spec.Spw.riemA gamNpi U (vel gamNpi) (vel gamNpi) t =
      (Real.pi ^ 2 * U t 2) • ev 2 + (Real.pi ^ 2 * U t 3) • ev 3 := by
  show (metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).riem (chartAt E4 (gamNpi t) (gamNpi t))
    (U t) (vel gamNpi t) (vel gamNpi t) = _
  rw [chartAt_apply, vel_gamNpi, riem_eq contDiff_const]
  ext k
  fin_cases k <;> simp [Rf, ev] <;> ring

theorem hasDerivAt_jPWpi (t : ℝ) :
    HasDerivAt SG26Spec.jPWpi (Real.cos (Real.pi * t) • ev 2) t := by
  have hπ := Real.pi_ne_zero
  have h := (((Real.hasDerivAt_sin (Real.pi * t)).comp t
    ((hasDerivAt_id' t).const_mul Real.pi)).div_const Real.pi).smul_const (ev 2 : E4)
  refine h.congr_deriv ?_
  congr 1
  field_simp

theorem covDA_jPWpi (t : ℝ) :
    SG23Spec.Spw.covDA gamNpi SG26Spec.jPWpi t = Real.cos (Real.pi * t) • ev 2 :=
  covDA_gamNpi (hasDerivAt_jPWpi t)

theorem jPWpi_jacobi : SG23Spec.Spw.IsJacobiAlong gamNpi SG26Spec.jPWpi univ := by
  intro t _
  have hcov : SG23Spec.Spw.covDA gamNpi SG26Spec.jPWpi =
      fun r => Real.cos (Real.pi * r) • ev 2 := funext covDA_jPWpi
  have hcos : HasDerivAt (fun r => Real.cos (Real.pi * r) • (ev 2 : E4))
      ((-Real.sin (Real.pi * t) * (Real.pi * 1)) • ev 2) t :=
    ((Real.hasDerivAt_cos (Real.pi * t)).comp t
      ((hasDerivAt_id' t).const_mul Real.pi)).smul_const (ev 2 : E4)
  refine ⟨⟨alongDiffAt_gamNpi (hasDerivAt_jPWpi t).differentiableAt, ?_⟩, ?_⟩
  · rw [hcov]
    exact alongDiffAt_gamNpi hcos.differentiableAt
  · rw [hcov, covDA_gamNpi hcos, riemA_gamNpi]
    have hπ := Real.pi_ne_zero
    have h2 : SG26Spec.jPWpi t 2 = Real.sin (Real.pi * t) / Real.pi := by
      simp [SG26Spec.jPWpi, ev]
    have h3 : SG26Spec.jPWpi t 3 = 0 := by simp [SG26Spec.jPWpi, ev]
    rw [h2, h3, mul_zero, zero_smul, add_zero, ← add_smul]
    have hc : -Real.sin (Real.pi * t) * (Real.pi * 1) +
        Real.pi ^ 2 * (Real.sin (Real.pi * t) / Real.pi) = 0 := by
      field_simp
      ring
    rw [hc, zero_smul]

/-- **§7.3 plane-wave conjugate control.** -/
theorem controlPWExpKernel : SG26Spec.ControlPWExpKernel := by
  have he : chartAt E4 (0 : E4) ∈ atlas E4 E4 := chart_mem_atlas E4 (0 : E4)
  have hsrc : ∀ y : E4, y ∈ (chartAt E4 (0 : E4)).source := fun y => by
    rw [chartAt_self_eq, OpenPartialHomeomorph.refl_source]
    exact mem_univ y
  have hrepid : ∀ (γ V : ℝ → E4) (t : ℝ), rep (chartAt E4 (0 : E4)) γ V t = V t :=
    fun γ V t => congrFun (rep_pwT γ V t) t
  have hz : (((chartAt E4 (0 : E4)) (gamNpi 0),
      deriv (fun t => (chartAt E4 (0 : E4)) (gamNpi t)) 0) : E4 × E4) =
      ((0 : E4), Real.pi • ev 0) := by
    have hf : (fun t => (chartAt E4 (0 : E4)) (gamNpi t)) = gamNpi :=
      funext fun t => chartAt_apply _ _
    rw [hf, (hasDerivAt_gamNpi 0).deriv, chartAt_apply]
    simp [gamNpi, gamN]
  have hA : (univ ⊆ SG23Spec.Spw.domC (chartAt E4 (0 : E4)) 0
        ((chartAt E4 (0 : E4)) (gamNpi 0), deriv (fun t => (chartAt E4 (0 : E4)) (gamNpi t)) 0) ∧
      EqOn gamNpi (SG23Spec.Spw.famC (chartAt E4 (0 : E4)) 0
        ((chartAt E4 (0 : E4)) (gamNpi 0), deriv (fun t => (chartAt E4 (0 : E4)) (gamNpi t)) 0))
        univ) ∧
      ∀ T ∈ univ, SG23Spec.Spw.LocRep (chartAt E4 (0 : E4)) 0 T
        ((chartAt E4 (0 : E4)) (gamNpi 0), deriv (fun t => (chartAt E4 (0 : E4)) (gamNpi t)) 0) :=
    LorentzSpacetimeC2.locRep_along (S := SG23Spec.Spw) (t₀ := 0) he gamNpi_geo (mem_univ 0)
      (hsrc _)
  rw [hz] at hA
  obtain ⟨⟨hsub, heq⟩, hloc⟩ := hA
  have hcurve : SG23Spec.Spw.famC (chartAt E4 (0 : E4)) 0 ((0 : E4), Real.pi • ev 0) = gamNpi :=
    funext fun t => (heq (mem_univ t)).symm
  -- the compact tube on `[-1, 2]` around the nonzero datum
  have htube : ∀ᶠ z in 𝓝 (((0 : E4), Real.pi • ev 0) : E4 × E4), ∀ t ∈ Icc (-1 : ℝ) 2,
      SG23Spec.Spw.LocRep (chartAt E4 (0 : E4)) 0 t z :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      (continuous_swap.tendsto ((((0 : E4), Real.pi • ev 0) : E4 × E4), t)).eventually
        (hloc t (mem_univ t)).eventually
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 htube
  have hUC : ContDiffOn ℝ 1 (fun z : E4 × E4 => SG23Spec.Spw.expRead (chartAt E4 (0 : E4)) z.1 z.2)
      (Metric.ball (((0 : E4), Real.pi • ev 0) : E4 × E4) ε) := fun z hz =>
    ((hball hz 1 ⟨by norm_num, by norm_num⟩).read_slice he (hsrc _)).fst.contDiffWithinAt
  have hJd : HasFDerivAt (fun z : E4 × E4 => SG23Spec.Spw.expRead (chartAt E4 (0 : E4)) z.1 z.2)
      (fderiv ℝ (fun z : E4 × E4 => SG23Spec.Spw.expRead (chartAt E4 (0 : E4)) z.1 z.2)
        ((0 : E4), Real.pi • ev 0)) ((0 : E4), Real.pi • ev 0) :=
    ((hUC.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))).differentiableAt
      (by norm_num)).hasFDerivAt
  have hin : HasFDerivAt (fun w : E4 => (((0 : E4), w) : E4 × E4))
      (ContinuousLinearMap.inr ℝ E4 E4) (Real.pi • ev 0) :=
    (hasFDerivAt_const (0 : E4) _).prodMk (hasFDerivAt_id _)
  have hfib : HasFDerivAt (SG23Spec.Spw.expRead (chartAt E4 (0 : E4)) 0)
      (fderiv ℝ (SG23Spec.Spw.expRead (chartAt E4 (0 : E4)) 0) (Real.pi • ev 0))
      (Real.pi • ev 0) :=
    (HasFDerivAt.comp (g := fun z : E4 × E4 => SG23Spec.Spw.expRead (chartAt E4 (0 : E4)) z.1 z.2)
      (Real.pi • ev 0) hJd hin).differentiableAt.hasFDerivAt
  -- the actual variation along the data curve `s ↦ (0, π e₀ + s e₂)`
  have hzc : ContDiffOn ℝ 1 (fun s : ℝ => (((0 : E4), Real.pi • ev 0 + s • ev 2) : E4 × E4))
      (Ioo (-1) 1) :=
    (contDiff_const.prodMk (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffOn
  have hzc0 : (fun s : ℝ => (((0 : E4), Real.pi • ev 0 + s • ev 2) : E4 × E4)) 0 =
      ((0 : E4), Real.pi • ev 0) := by simp
  have hdzc : deriv (fun s : ℝ => (((0 : E4), Real.pi • ev 0 + s • ev 2) : E4 × E4)) 0 =
      ((0 : E4), ev 2) := by
    have h := (hasDerivAt_const (0 : ℝ) (0 : E4)).prodMk
      (((hasDerivAt_id' (0 : ℝ)).smul_const (ev 2 : E4)).const_add (Real.pi • ev 0))
    have h' : deriv (fun s : ℝ => (((0 : E4), Real.pi • ev 0 + s • ev 2) : E4 × E4)) 0 =
        ((0 : E4), (1 : ℝ) • ev 2) := h.deriv
    rw [h', one_smul]
  have hvar := fun t => (hloc t (mem_univ t)).variation he (hsrc _) one_pos hzc hzc0
  have hY0 : fderiv ℝ (fun q => phaseRead (chartAt E4 (0 : E4))
      (SG23Spec.Spw.famC (chartAt E4 (0 : E4)) 0) q 0) ((0 : E4), Real.pi • ev 0) =
      ContinuousLinearMap.id ℝ (E4 × E4) :=
    LorentzSpacetimeC2.fderiv_eq_id_of_eqOn (V := univ) isOpen_univ
      (fun q _ => LorentzSpacetimeC2.phaseRead_famC_init he (by
        rw [chartAt_self_eq, OpenPartialHomeomorph.refl_target]; exact mem_univ _)) (mem_univ _)
  have hJ1jac : SG23Spec.Spw.IsJacobiAlong gamNpi (varField fun s =>
      SG23Spec.Spw.expCurve (chartAt E4 (0 : E4)) 0 (Real.pi • ev 0 + s • ev 2)) univ := by
    intro t _
    have h := (hvar t).1
    rw [hcurve] at h
    exact h
  have hJ10 : (varField (E := E4) fun s => SG23Spec.Spw.expCurve (chartAt E4 (0 : E4)) 0
      (Real.pi • ev 0 + s • ev 2)) 0 = 0 := by
    have h := (hvar 0).2.2.1
    rw [hdzc, hY0, hrepid] at h
    exact h.trans (by simp)
  have hJ1D : SG23Spec.Spw.covDA gamNpi (varField fun s =>
      SG23Spec.Spw.expCurve (chartAt E4 (0 : E4)) 0 (Real.pi • ev 0 + s • ev 2)) 0 = ev 2 := by
    have h := (hvar 0).2.2.2
    rw [hdzc, hY0, hrepid, hcurve] at h
    exact h.trans (by simp)
  have hJ0D : SG23Spec.Spw.covDA gamNpi SG26Spec.jPWpi 0 = ev 2 := by
    rw [covDA_jPWpi, mul_zero, Real.cos_zero, one_smul]
  have hjp0 : SG26Spec.jPWpi 0 = 0 := by simp [SG26Spec.jPWpi]
  have hjp1 : SG26Spec.jPWpi 1 = 0 := by simp [SG26Spec.jPWpi]
  have hEq : EqOn (varField fun s =>
      SG23Spec.Spw.expCurve (chartAt E4 (0 : E4)) 0 (Real.pi • ev 0 + s • ev 2))
      SG26Spec.jPWpi univ :=
    LorentzSpacetimeC2.IsJacobiAlong.eqOn SG23Spec.Spw gamNpi_geo isOpen_univ isPreconnected_univ
      subset_rfl hJ1jac jPWpi_jacobi (mem_univ 0) (hJ10.trans hjp0.symm) (hJ1D.trans hJ0D.symm)
  -- the time-`1` reading is the actual endpoint derivative
  have hker : fderiv ℝ (SG23Spec.Spw.expRead (chartAt E4 (0 : E4)) 0) (Real.pi • ev 0) (ev 2) =
      0 := by
    have hF1 := ((hloc 1 (mem_univ 1)).varEq he (hsrc _)).2.1
    have hc := HasFDerivAt.comp (g := fun z : E4 × E4 => (phaseRead (chartAt E4 (0 : E4))
      (SG23Spec.Spw.famC (chartAt E4 (0 : E4)) 0) z 1).1) (Real.pi • ev 0) hF1.fst hin
    have hc' : HasFDerivAt (SG23Spec.Spw.expRead (chartAt E4 (0 : E4)) 0) _ (Real.pi • ev 0) := hc
    have h := (hvar 1).2.2.1
    rw [hdzc, hrepid] at h
    rw [hc'.fderiv]
    show (fderiv ℝ (fun q => phaseRead (chartAt E4 (0 : E4))
      (SG23Spec.Spw.famC (chartAt E4 (0 : E4)) 0) q 1) ((0 : E4), Real.pi • ev 0)
        ((0 : E4), ev 2)).1 = 0
    rw [← h]
    exact (hEq (mem_univ 1)).trans hjp1
  refine ⟨eq_univ_of_univ_subset hsub, fun t => (heq (mem_univ t)).symm, ?_,
    ⟨Metric.ball (((0 : E4), Real.pi • ev 0) : E4 × E4) ε, Metric.isOpen_ball,
      Metric.mem_ball_self hε, fun z hz => ⟨1 / 2, by norm_num, fun t ht =>
        (hball hz t ⟨by linarith [ht.1], by linarith [ht.2]⟩).mem_dom⟩, hUC⟩,
    hJd, hfib, ?_, hjp0, ?_, hjp1, hEq, hker, ev_two_ne_zero, fun hinj => ev_two_ne_zero
      (hinj (by rw [hker, map_zero]))⟩
  · show SG23Spec.Spw.famC (chartAt E4 (0 : E4)) 0 ((0 : E4), Real.pi • ev 0) 1 = gamN Real.pi
    rw [hcurve]
    show gamN (Real.pi * 1) = gamN Real.pi
    rw [mul_one]
  · show SG23Spec.Spw.IsJacobiAlong (SG23Spec.Spw.famC (chartAt E4 (0 : E4)) 0
      ((0 : E4), Real.pi • ev 0)) SG26Spec.jPWpi univ
    rw [hcurve]
    exact jPWpi_jacobi
  · show SG23Spec.Spw.covDA (SG23Spec.Spw.famC (chartAt E4 (0 : E4)) 0
      ((0 : E4), Real.pi • ev 0)) SG26Spec.jPWpi 0 = ev 2
    rw [hcurve]
    exact hJ0D

end PlaneWave

end SingularityLab.Geometry
