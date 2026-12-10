import SingularityLab.Geometry.SG33Spec
import SingularityLab.Geometry.SG32Ctl

/-!
# SG-33 direct controls (actual `C²` Minkowski `Smink`, unit sphere, `d = 2`)

Proves the controls `CtlVarSphereIn`, `CtlVarFieldIn`, `CtlMismatchVar`, `CtlEndpointIn`,
`CtlVarSphereOut` of `SG33Spec` by **direct computation** on the explicit straight-line variation
(this file imports only the C1 file `SG33Spec` and the frozen SG-32 control file; it does not
import any SG-33 general proof).  The consumer control `CtlPackageConsumer` (which must go through
the general package) is in `SG33CtlConsumer.lean`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG33Spec

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec SG32Spec LorentzSpacetimeC2
open Minkowski (E4 ev)

/-! ### The explicit variation on `Smink` -/

theorem normalVel_E4 (σ : (Fin 2 → ℝ) → E4) (ℓ : (Fin 2 → ℝ) → E4) (u₀ w : Fin 2 → ℝ) (s : ℝ) :
    normalVel σ ℓ u₀ w s = ℓ (u₀ + s • w) := by
  simp only [normalVel, chartAt_E4]
  rw [trD_self (mem_univ _)]
  rfl

theorem hasDerivAt_affine (p v : E4) (t : ℝ) : HasDerivAt (fun τ : ℝ => p + τ • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add p

/-- The variation for `ellE ε`: straight lines `σ(sw) + t ℓ(sw)` with maximal domain `univ`. -/
theorem normalVar_ellE (ε : ℝ) (w : Fin 2 → ℝ) (s : ℝ) :
    normalVarDom Smink sphS (ellE ε) 0 w s = univ ∧
      normalVar Smink sphS (ellE ε) 0 w s = fun t => sphS (s • w) + t • ellE ε (s • w) := by
  have hg := line_geod (sphS (s • w)) (ellE ε (s • w))
  have hv : vel (E := E4) (fun t => sphS (s • w) + t • ellE ε (s • w)) 0 = ellE ε (s • w) := by
    rw [vel_E4]; exact (hasDerivAt_affine _ _ 0).deriv
  have hnv : normalVel sphS (ellE ε) 0 w s = ellE ε (s • w) := by rw [normalVel_E4, zero_add]
  obtain ⟨hsub, heq⟩ := (Smink.maxGeo_spec (sphS (0 + s • w)) (normalVel sphS (ellE ε) 0 w s)
    0).2.2.2.2 (fun t => sphS (s • w) + t • ellE ε (s • w)) univ hg (mem_univ 0)
    (by simp) (by rw [hv, hnv])
  exact ⟨eq_univ_of_univ_subset hsub, funext fun t => (heq (mem_univ t)).symm⟩

theorem hasDerivAt_sphS_line (w : Fin 2 → ℝ) :
    HasDerivAt (fun s : ℝ => sphS (s • w)) (surfTan (E := E4) sphS 0 w) 0 := by
  have hd : DifferentiableAt ℝ sphS 0 :=
    (sphS_contDiffAt rr_zero_pos).differentiableAt (by norm_num)
  have h := hasDerivAt_line hd w
  simp only [zero_add] at h
  rw [surfTan_E4]
  exact h

/-- The actual variation field of the `ellE ε` variation: `(1 + ε t) ∂_wσ`. -/
theorem varField_ellE (ε : ℝ) (w : Fin 2 → ℝ) (t : ℝ) :
    varField (E := E4) (normalVar Smink sphS (ellE ε) 0 w) t =
      (1 + ε * t) • surfTan (E := E4) sphS 0 w := by
  have hF : (fun s : ℝ => normalVar Smink sphS (ellE ε) 0 w s t) =
      fun s : ℝ => t • ev 0 + (1 + ε * t) • sphS (s • w) := by
    funext s
    rw [(normalVar_ellE ε w s).2]
    simp only [ellE]
    module
  have hd : HasDerivAt (fun s : ℝ => t • ev 0 + (1 + ε * t) • sphS (s • w))
      ((1 + ε * t) • surfTan (E := E4) sphS 0 w) 0 :=
    ((hasDerivAt_sphS_line w).const_smul (1 + ε * t)).const_add (t • ev 0)
  show vel (E := E4) (fun s : ℝ => normalVar Smink sphS (ellE ε) 0 w s t) 0 = _
  rw [vel_E4, hF]
  exact hd.deriv

/-- `r ∂_wσ` is never a multiple of `ℓ(0)` for `r ≠ 0`, `w ≠ 0`. -/
theorem tan_ne_smul_ell {w : Fin 2 → ℝ} (hw : w ≠ 0) {r : ℝ} (hr : r ≠ 0) (ε β : ℝ) :
    r • surfTan (E := E4) sphS 0 w ≠ β • ellE ε 0 := by
  intro h
  rw [sph_surfTan, ellE_zero] at h
  have h1 : r * w 0 = 0 := by simpa using congrFun h 1
  have h2 : r * w 1 = 0 := by simpa using congrFun h 2
  apply hw
  funext i
  fin_cases i
  · simpa using (mul_eq_zero.1 h1).resolve_left hr
  · simpa using (mul_eq_zero.1 h2).resolve_left hr

theorem ev0_eq : (ev 0 : E4) = ![1, 0, 0, 0] := by
  funext k
  fin_cases k <;> simp [ev]

/-! ### Ctl-6, Ctl-7 -/

/-- **Ctl-6.** -/
theorem ctlVarSphereIn : CtlVarSphereIn := by
  unfold CtlVarSphereIn
  rw [ellIn_eq']
  refine ⟨fun w s t => by rw [(normalVar_ellE (-1) w s).2], fun w s => (normalVar_ellE (-1) w s).1,
    fun w s => ?_, fun w => ?_, fun w t => ?_⟩
  · rw [(normalVar_ellE (-1) w s).2, ← ev0_eq]
    simp only [one_smul, ellE, neg_one_smul]
    abel
  · rw [(normalVar_ellE (-1) w 0).2, (normal_ellE (-1)).2]
    funext t
    simp [lineE]
  · have hfun : (fun q : ℝ × ℝ => phaseRead (chartAt E4 (sphS 0))
        (normalVar Smink sphS (ellE (-1)) 0 w) q.1 q.2) =
        fun q => (sphS (q.1 • w) + q.2 • ellE (-1) (q.1 • w), ellE (-1) (q.1 • w)) := by
      funext q
      simp only [phaseRead, chartAt_E4_apply, (normalVar_ellE (-1) w q.1).2]
      rw [(hasDerivAt_affine (sphS (q.1 • w)) (ellE (-1) (q.1 • w)) q.2).deriv]
    rw [hfun]
    have hl : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => q.1 • w) (0, t) :=
      (contDiff_fst.smul contDiff_const).contDiffAt
    have hS : ContDiffAt ℝ 1 sphS ((fun q : ℝ × ℝ => q.1 • w) (0, t)) := by
      simpa using (sphS_contDiffAt rr_zero_pos).of_le (by norm_num)
    have hE : ContDiffAt ℝ 1 (ellE (-1)) ((fun q : ℝ × ℝ => q.1 • w) (0, t)) := by
      simpa using (ellE_contDiffAt (-1) rr_zero_pos).of_le (by norm_num)
    have hS' := hS.comp (0, t) hl
    have hE' := hE.comp (0, t) hl
    exact (hS'.add (contDiff_snd.contDiffAt.smul hE')).prodMk hE'

/-- **Ctl-7.** -/
theorem ctlVarFieldIn : CtlVarFieldIn := by
  intro w t
  rw [ellIn_eq', varField_ellE]
  congr 1
  ring

/-! ### Ctl-9 (mismatched fresh variation) -/

/-- **Ctl-9.** -/
theorem ctlMismatchVar : CtlMismatchVar := by
  intro w
  have hvel : ∀ s t, vel (E := E4) (transVar w s) t = ellIn 0 := fun s t => by
    rw [vel_E4]; exact (hasDerivAt_affine (sphS (s • w)) (ellIn 0) t).deriv
  have hvf : ∀ t, varField (E := E4) (transVar w) t = surfTan (E := E4) sphS 0 w := fun t => by
    show vel (E := E4) (fun s => sphS (s • w) + t • ellIn 0) 0 = _
    rw [vel_E4]
    exact ((hasDerivAt_sphS_line w).add_const (t • ellIn 0)).deriv
  have hnorm : ∀ t, normalGeo Smink sphS ellIn 0 t = sphS 0 + t • ellIn 0 := fun t => by
    rw [ellIn_eq', (normal_ellE (-1)).2]; rfl
  refine ⟨fun s => ⟨line_geod (sphS (s • w)) (ellIn 0), by simp [transVar], fun t => ?_⟩,
    funext fun t => ?_, hvf, ?_, ?_, fun hw => ⟨?_, ?_, fun s hs => ?_⟩⟩
  · rw [smink_gA, hvel, ellIn_eq', ellE_zero, Minkowski.eta_apply]
    simp
  · rw [hnorm]; simp [transVar]
  · have : varField (E := E4) (transVar w) = fun _ => surfTan (E := E4) sphS 0 w := funext hvf
    rw [this]
    exact covDA_smink (hasDerivAt_const 0 _)
  · rw [ellIn_eq', weingarten_ellE, neg_one_smul]
  · rw [hvf]
    intro h
    have := tan_ne_smul_ell hw one_ne_zero 0 0
    rw [one_smul, zero_smul] at this
    exact this h
  · rw [ellIn_eq', varField_ellE]
    simp
  · rw [(ctlVarSphereIn).2.2.1 w s]
    intro h
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [transVar, sphS, ellIn] at h1 h2
    apply hw
    funext i
    fin_cases i
    · simpa using h1.resolve_left hs
    · simpa using h2.resolve_left hs

/-- The fresh family `transVar` is not tangential at `t = 1` either: its variation field there is
never a multiple of `γ′(1)` (so the anti-control also fails the focal (tangency) notion). -/
theorem transVar_not_tangent {w : Fin 2 → ℝ} (hw : w ≠ 0) (β : ℝ) :
    varField (E := E4) (transVar w) 1 ≠ β • vel (E := E4) (normalGeo Smink sphS ellIn 0) 1 := by
  rw [(ctlMismatchVar w).2.2.1 1, ellIn_eq', vel_normal_ellE, ← one_smul ℝ (surfTan sphS 0 w)]
  exact tan_ne_smul_ell hw one_ne_zero (-1) β

/-! ### Ctl-10, Ctl-11 -/

/-- **Ctl-10.** -/
theorem ctlEndpointIn : CtlEndpointIn := by
  unfold CtlEndpointIn
  rw [ellIn_eq']
  refine ⟨by rw [nullExpansion_ellE]; norm_num, by rw [(normal_ellE (-1)).1]; exact mem_univ 1,
    fun w hw t => ⟨fun ⟨β, hβ⟩ => ?_, fun ht => ⟨0, ?_⟩⟩⟩
  · rw [varField_ellE, vel_normal_ellE] at hβ
    by_contra ht
    exact tan_ne_smul_ell hw (r := 1 + -1 * t) (by intro h; apply ht; linarith) (-1) β hβ
  · rw [varField_ellE, ht]
    simp

/-- **Ctl-11.** -/
theorem ctlVarSphereOut : CtlVarSphereOut := by
  unfold CtlVarSphereOut
  rw [ellOut_eq']
  refine ⟨fun w s t => by rw [(normalVar_ellE 1 w s).2], fun w t => by rw [varField_ellE, one_mul],
    fun w hw t ht β => ?_⟩
  rw [varField_ellE, vel_normal_ellE]
  exact tan_ne_smul_ell hw (r := 1 + 1 * t) (by linarith) 1 β

end SG33Spec

end SingularityLab.Geometry
