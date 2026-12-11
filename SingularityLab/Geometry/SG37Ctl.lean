import SingularityLab.Geometry.SG37Spec
import SingularityLab.Geometry.C2NullCtlPW
import SingularityLab.Geometry.SG31Ctl
import SingularityLab.Geometry.SG32Ctl

/-!
# SG-37 direct controls in the actual `C²` plane wave `SG23Spec.Spw` (before any general proof)

This file imports **no** SG-37 proof module: every control below is proved directly from closed
forms in the same actual curved object (`q ≡ 2`, `H = x² + y²`), with frozen plane-wave facts
(`gamN_geo_pw`, `maxGeo_spec`, `Γ_axis`, `riemA_gamN`, `ctl_ricA_gamN`, `gA_pw`,
`isFutureVecC2_pw`, `g_apply`, `g_tau_left`).

* Ctl-A surface data (`IsNullNormalSurfaceAt`, `χ = −1`, `θ = −2`, `γ(t) = (t,0,0,0)`, nonzero
  curvature `R(e_x,γ′)γ′ = e_x`, `Ric(γ′,γ′) = 2`).
* Ctl-B closed forms: chord `(t, −(s²/2)(1−t/b), s(1−t/b), 0)`, density
  `s²(1/b² − 1/b − (1−t/b)²)`, time pairing `−s²/(2b) − (1 + s²(1−t/b)²)/2`.
* Ctl-C/D witness at `b = 2` (all `s ≠ 0`), energy `−(7/12)s²`.
* N1–N5b negative controls (N4 is an abstract function, not a curve).

Review dispositions (docstrings only): the binding G26 coefficient of this family sits at `t = b`, where
`H = 0`, so curvature never decides G26 here (the `b = 2` witness would also hold for the flat analogue;
the curvature-decisive control is `SG37CtlB.pwDefocusFlip`).  `PWFocalBoundary` (C1 name) is the flat
endpoint-coefficient threshold `b = 1/|χ| = 1`, **not** a focal point: in `Spw` the focal point of `σ`
along `γ` is `t = π/4` (hand computation `x(t) = p(cos t − sin t)`, not formalized).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG37Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral
open SG31Spec SG32Spec SG33Spec SG34Spec SG35Spec SG36Spec PlaneWave
open Minkowski (E4 ev)

/-! ### The actual object: basic readings -/

theorem spw_met_g (x y : E4) : (SG23Spec.Spw.met x).g y = g (fun _ : ℝ => (2 : ℝ)) y := rfl

theorem spw_timeField (e : OpenPartialHomeomorph E4 E4) (he : e ∈ atlas E4 E4) (y : E4) :
    SG23Spec.Spw.timeField e he y = tau (fun _ : ℝ => (2 : ℝ)) y := rfl

theorem H_two (z : E4) : H (fun _ : ℝ => (2 : ℝ)) z = z 2 ^ 2 + z 3 ^ 2 := by
  simp only [H]; ring

theorem chartAt_symm_E4 (x y : E4) : (chartAt E4 x).symm y = y := by
  rw [chartAt_E4]; rfl

theorem chartAt_target_E4 (x y : E4) : y ∈ (chartAt E4 x).target := by
  rw [chartAt_E4]; exact mem_univ _

theorem chartAt_source_E4 (x y : E4) : y ∈ (chartAt E4 x).source := by
  rw [chartAt_E4]; exact mem_univ _

theorem sigPW_apply (u : Fin 2 → ℝ) : sigPW u = ![0, -(u 0 ^ 2 + u 1 ^ 2) / 2, u 0, u 1] := rfl

theorem sigPW_zero : sigPW 0 = 0 := by
  ext k; fin_cases k <;> simp [sigPW]

theorem ellPW_zero : ellPW 0 = vN := by
  ext k; fin_cases k <;> simp [ellPW, vN]

theorem uStd0_line (s : ℝ) : (0 + s • uStd 0 : Fin 2 → ℝ) 0 = s ∧ (0 + s • uStd 0 : Fin 2 → ℝ) 1 = 0 := by
  simp [uStd]

theorem sigPW_line (s : ℝ) : sigPW (0 + s • uStd 0) = ![0, -(s ^ 2 / 2), s, 0] := by
  obtain ⟨h0, h1⟩ := uStd0_line s
  ext k; fin_cases k <;> simp [sigPW, h0, h1]; ring

/-! ### Ctl-A: surface data -/

theorem sigPW_contDiff : ContDiff ℝ 2 sigPW := by
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · simpa [sigPW] using (contDiff_const : ContDiff ℝ 2 fun _ : Fin 2 → ℝ => (0 : ℝ))
  · simpa [sigPW] using ((((contDiff_apply ℝ ℝ (0 : Fin 2)).pow 2).add
      ((contDiff_apply ℝ ℝ (1 : Fin 2)).pow 2)).neg.div_const 2)
  · simpa [sigPW] using contDiff_apply ℝ ℝ (0 : Fin 2)
  · simpa [sigPW] using contDiff_apply ℝ ℝ (1 : Fin 2)

theorem ellPW_contDiff : ContDiff ℝ 1 ellPW := by
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · simpa [ellPW] using (contDiff_const : ContDiff ℝ 1 fun _ : Fin 2 → ℝ => (1 : ℝ))
  · simpa [ellPW] using (contDiff_const : ContDiff ℝ 1 fun _ : Fin 2 → ℝ => (0 : ℝ))
  · simpa [ellPW] using (contDiff_apply ℝ ℝ (0 : Fin 2)).neg
  · simpa [ellPW] using (contDiff_apply ℝ ℝ (1 : Fin 2)).neg

theorem sigPW_fderiv (u w : Fin 2 → ℝ) :
    fderiv ℝ sigPW u w = ![0, -(u 0 * w 0 + u 1 * w 1), w 0, w 1] := by
  refine fderiv_apply_of_line (sigPW_contDiff.contDiffAt.differentiableAt (by norm_num)) ?_
  refine hasDerivAt_pi.2 fun k => ?_
  fin_cases k
  · show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0
    exact hasDerivAt_const _ _
  · show HasDerivAt (fun s : ℝ => -((u + s • w) 0 ^ 2 + (u + s • w) 1 ^ 2) / 2)
      (-(u 0 * w 0 + u 1 * w 1)) 0
    have h0 : HasDerivAt (fun s : ℝ => (u + s • w) 0) (w 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w 0)).const_add (u 0)
    have h1 : HasDerivAt (fun s : ℝ => (u + s • w) 1) (w 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w 1)).const_add (u 1)
    have h := ((h0.pow 2).add (h1.pow 2)).neg.div_const 2
    refine h.congr_deriv ?_
    simp; ring
  · show HasDerivAt (fun s : ℝ => (u + s • w) 0) (w 0) 0
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w 0)).const_add (u 0)
  · show HasDerivAt (fun s : ℝ => (u + s • w) 1) (w 1) 0
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w 1)).const_add (u 1)

theorem ellPW_fderiv (u w : Fin 2 → ℝ) : fderiv ℝ ellPW u w = ![0, 0, -w 0, -w 1] := by
  refine fderiv_apply_of_line (ellPW_contDiff.contDiffAt.differentiableAt (by norm_num)) ?_
  refine hasDerivAt_pi.2 fun k => ?_
  fin_cases k
  · show HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 0
    exact hasDerivAt_const _ _
  · show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0
    exact hasDerivAt_const _ _
  · show HasDerivAt (fun s : ℝ => -(u + s • w) 0) (-w 0) 0
    have h : HasDerivAt (fun s : ℝ => -(u 0 + s * w 0)) (-(1 * w 0)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (w 0)).const_add (u 0)).neg
    rw [one_mul] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp)
  · show HasDerivAt (fun s : ℝ => -(u + s • w) 1) (-w 1) 0
    have h : HasDerivAt (fun s : ℝ => -(u 1 + s * w 1)) (-(1 * w 1)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (w 1)).const_add (u 1)).neg
    rw [one_mul] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp)

theorem gBase_PW (u₀ : Fin 2 → ℝ) :
    gBase SG23Spec.Spw sigPW u₀ = g (fun _ : ℝ => (2 : ℝ)) (sigPW u₀) := by
  simp only [gBase, spw_met_g, chartAt_E4_apply]

theorem surfTan_PW (w : Fin 2 → ℝ) : surfTan (E := E4) sigPW 0 w = ![0, 0, w 0, w 1] := by
  rw [surfTan_E4, sigPW_fderiv]; simp

theorem nullNormal_PW : IsNullNormalSurfaceAt SG23Spec.Spw sigPW ellPW 0 := by
  refine ⟨Eventually.of_forall fun u => chartAt_source_E4 _ _, ?_,
    ellPW_contDiff.contDiffAt, ?_, Eventually.of_forall fun u => ⟨?_, fun w => ?_⟩, ?_⟩
  · rw [surfRead_E4]; exact sigPW_contDiff.contDiffAt
  · intro w hw
    rw [gBase_PW, surfTan_PW, g_apply]
    have : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext fun i => by fin_cases i <;> simp [h.1, h.2])
    simp
    rcases this with h | h
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (w 1)]
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (w 0)]
  · rw [spw_met_g, surfRead_E4, g_apply, H_two]
    simp [sigPW, ellPW]
    ring
  · rw [spw_met_g, surfRead_E4, g_apply, H_two, sigPW_fderiv]
    simp [sigPW, ellPW]
  · rw [ellPW_zero]; exact vN_ne_zero

theorem ortho_PW : IsOrthonormalTangent SG23Spec.Spw sigPW 0 uStd := by
  intro a b
  rw [gBase_PW, surfTan_PW, surfTan_PW, g_apply]
  fin_cases a <;> fin_cases b <;> simp [uStd]

theorem nullWeingarten_PW (w : Fin 2 → ℝ) :
    nullWeingarten SG23Spec.Spw sigPW ellPW 0 w = ![0, 0, -w 0, -w 1] := by
  have hΓ : (SG23Spec.Spw.met (sigPW 0)).Γ (chartAt E4 (sigPW 0) (sigPW 0)) = 0 := by
    show (metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).Γ (chartAt E4 (sigPW 0) (sigPW 0)) = 0
    rw [chartAt_E4_apply, sigPW_zero]
    exact Γ_axis contDiff_const (by simp) (by simp)
  simp only [nullWeingarten, hΓ, ellPW_fderiv]
  simp

theorem chiMat_PW : chiMat SG23Spec.Spw sigPW ellPW 0 uStd = -1 := by
  ext a b
  simp only [chiMat, chiForm, gBase_PW, nullWeingarten_PW, surfTan_PW, g_apply]
  fin_cases a <;> fin_cases b <;> simp [uStd]

theorem nullExpansion_PW : nullExpansion SG23Spec.Spw sigPW ellPW 0 uStd = -2 := by
  rw [nullExpansion, chiMat_PW, Matrix.trace_neg, Matrix.trace_one]
  simp

theorem normal_PW :
    normalDom SG23Spec.Spw sigPW ellPW 0 = univ ∧ normalGeo SG23Spec.Spw sigPW ellPW 0 = gamN := by
  have hv : vel (E := E4) gamN 0 = ellPW 0 := by rw [vel_gamN, ellPW_zero]
  obtain ⟨hsub, heq⟩ := (SG23Spec.Spw.maxGeo_spec (sigPW 0) (ellPW 0) 0).2.2.2.2 gamN univ
    gamN_geo_pw (mem_univ 0) (by rw [sigPW_zero]; simp [gamN]) hv
  exact ⟨eq_univ_of_univ_subset hsub, funext fun t => (heq (mem_univ t)).symm⟩

theorem normalGeo_PW (t : ℝ) : normalGeo SG23Spec.Spw sigPW ellPW 0 t = ![t, 0, 0, 0] := by
  rw [normal_PW.2]; ext k; fin_cases k <;> simp [gamN, vN]

theorem pwSurfaceData : PWSurfaceData := by
  refine ⟨nullNormal_PW, ortho_PW, chiMat_PW, nullExpansion_PW, normal_PW.1, normalGeo_PW,
    fun t => ?_, fun t => ?_⟩
  · rw [normal_PW.2, riemA_gamN]; ext k; fin_cases k <;> simp [ev]
  · rw [normal_PW.2]; exact ctl_ricA_gamN t

/-! ### Ctl-B: chord closed forms -/

/-- (Helper) the moved start reading `σ(s,0) = (0, −s²/2, s, 0)`. -/
noncomputable def cA (s : ℝ) : E4 := ![0, -(s ^ 2 / 2), s, 0]

/-- (Helper) the chord velocity `(1, s²/(2b), −s/b, 0)`. -/
noncomputable def cV (b s : ℝ) : E4 := ![1, s ^ 2 / (2 * b), -(s / b), 0]

/-- General (any `S`): the chord read is `A(s) + t • chordVel`. -/
theorem chordRead_eq_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
    (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ w : Fin d → ℝ) (b s t : ℝ) :
    chordRead S σ ℓ u₀ w b s t =
      surfRead σ u₀ (u₀ + s • w) + t • chordVel S σ ℓ u₀ w b s := by
  simp only [chordRead, chordVel, smul_smul, div_eq_mul_one_div t b]

theorem chordEnd_PW (b : ℝ) : chordEnd SG23Spec.Spw sigPW ellPW 0 b = ![b, 0, 0, 0] := by
  simp only [chordEnd, chartAt_E4_apply, normalGeo_PW]

theorem surfRead_line_PW (s : ℝ) : surfRead (E := E4) sigPW 0 (0 + s • uStd 0) = cA s := by
  rw [surfRead_E4, sigPW_line]; rfl

theorem chordVel_PW {b : ℝ} (hb : b ≠ 0) (s : ℝ) :
    chordVel SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s = cV b s := by
  simp only [chordVel, chordEnd_PW, surfRead_line_PW]
  ext k; fin_cases k <;> simp [cA, cV] <;> field_simp

theorem chordRead_PW {b : ℝ} (hb : b ≠ 0) (s t : ℝ) :
    chordRead SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s t = cA s + t • cV b s := by
  rw [chordRead_eq_add_smul, surfRead_line_PW, chordVel_PW hb]

theorem chordSlice_PW {b : ℝ} (hb : b ≠ 0) (s : ℝ) :
    chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s = fun t => cA s + t • cV b s := by
  funext t
  show (chartAt E4 (sigPW 0)).symm (chordRead SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s t) = _
  rw [chartAt_symm_E4, chordRead_PW hb]

theorem chordSlice_apply_PW {b : ℝ} (hb : b ≠ 0) (s t : ℝ) :
    chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s t = cA s + t • cV b s := by
  rw [chordSlice_PW hb]

theorem hasDerivAt_affine (P V : E4) (t : ℝ) : HasDerivAt (fun r : ℝ => P + r • V) V t := by
  simpa using ((hasDerivAt_id t).smul_const V).const_add P

theorem vel_chordSlice_PW {b : ℝ} (hb : b ≠ 0) (s t : ℝ) :
    vel (E := E4) (chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s) t = cV b s := by
  rw [chordSlice_PW hb, vel_E4]; exact (hasDerivAt_affine _ _ t).deriv

theorem density_PW {b : ℝ} (hb : b ≠ 0) (s t : ℝ) :
    g (fun _ : ℝ => (2 : ℝ)) (cA s + t • cV b s) (cV b s) (cV b s) =
      s ^ 2 * (1 / b ^ 2 - 1 / b - (1 - t / b) ^ 2) := by
  rw [g_apply, H_two]
  simp [cA, cV]
  field_simp
  ring

theorem timePair_PW {b : ℝ} (hb : b ≠ 0) (s t : ℝ) :
    g (fun _ : ℝ => (2 : ℝ)) (cA s + t • cV b s) (tau (fun _ : ℝ => (2 : ℝ)) (cA s + t • cV b s))
      (cV b s) = -(s ^ 2 / (2 * b)) - (1 + s ^ 2 * (1 - t / b) ^ 2) / 2 := by
  rw [g_tau_left, H_two]
  simp [cA, cV]
  field_simp
  ring

theorem chordDensity_PW {b : ℝ} (hb : b ≠ 0) (s t : ℝ) :
    chordDensity SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s t =
      s ^ 2 * (1 / b ^ 2 - 1 / b - (1 - t / b) ^ 2) := by
  rw [chordDensity, spw_met_g, chordRead_PW hb, chordVel_PW hb, density_PW hb]

theorem chordTimePair_PW {b : ℝ} (hb : b ≠ 0) (s t : ℝ) :
    chordTimePair SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s t =
      -(s ^ 2 / (2 * b)) - (1 + s ^ 2 * (1 - t / b) ^ 2) / 2 := by
  rw [chordTimePair, spw_met_g, spw_timeField, chordRead_PW hb, chordVel_PW hb, timePair_PW hb]

theorem pwChordClosedForm : PWChordClosedForm := by
  intro b s t hb
  refine ⟨?_, chordDensity_PW hb.ne' s t, chordTimePair_PW hb.ne' s t⟩
  rw [chordRead_PW hb.ne']
  ext k; fin_cases k <;> simp [cA, cV] <;> field_simp <;> ring

/-! ### The actual curve: velocity norm, future direction, regularity, energy -/

theorem gA_chordSlice_PW {b : ℝ} (hb : b ≠ 0) (s t : ℝ) :
    SG23Spec.Spw.gA (chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s)
      (vel (chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s))
      (vel (chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s)) t =
      s ^ 2 * (1 / b ^ 2 - 1 / b - (1 - t / b) ^ 2) := by
  rw [gA_pw, vel_chordSlice_PW hb, chordSlice_apply_PW hb, density_PW hb]

theorem future_chordSlice_PW {b : ℝ} (hb : 0 < b) (s t : ℝ) :
    SG23Spec.Spw.IsFutureVecC2 (chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s t)
      (vel (chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s) t) := by
  rw [isFutureVecC2_pw, vel_chordSlice_PW hb.ne', chordSlice_apply_PW hb.ne', timePair_PW hb.ne']
  have h1 : 0 ≤ s ^ 2 / (2 * b) := by positivity
  have h2 : 0 ≤ s ^ 2 * (1 - t / b) ^ 2 := by positivity
  linarith

theorem c1_affine (P V : E4) (t : ℝ) :
    C1CurveAt (E := E4) (fun r : ℝ => P + r • V) t := by
  refine ⟨(hasDerivAt_affine P V t).continuousAt, ?_⟩
  simp only [chartAt_E4_apply]
  exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt

theorem c1_chordSlice_PW {b : ℝ} (hb : b ≠ 0) (s t : ℝ) :
    C1CurveAt (E := E4) (chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s) t := by
  rw [chordSlice_PW hb]; exact c1_affine _ _ t

/-- Antiderivative of the chord density. -/
theorem hasDerivAt_energyPrim {b : ℝ} (hb : b ≠ 0) (s t : ℝ) :
    HasDerivAt (fun r : ℝ => s ^ 2 * ((1 / b ^ 2 - 1 / b) * r + b / 3 * (1 - r / b) ^ 3))
      (s ^ 2 * (1 / b ^ 2 - 1 / b - (1 - t / b) ^ 2)) t := by
  have h1 : HasDerivAt (fun r : ℝ => 1 - r / b) (-(1 / b)) t := by
    simpa using ((hasDerivAt_id t).div_const b).const_sub 1
  have h2 : HasDerivAt (fun r : ℝ => (1 - r / b) ^ 3)
      (((3 : ℕ) : ℝ) * (1 - t / b) ^ (3 - 1) * -(1 / b)) t := h1.pow 3
  have h := (((hasDerivAt_id t).const_mul (1 / b ^ 2 - 1 / b)).add
    (h2.const_mul (b / 3))).const_mul (s ^ 2)
  refine h.congr_deriv ?_
  simp only [show (3 : ℕ) - 1 = 2 from rfl]
  field_simp
  ring

theorem energy_PW {b : ℝ} (hb : 0 < b) (s : ℝ) :
    chordEnergy SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s = 1 / 2 * (s ^ 2 * (1 / b - 1 - b / 3)) := by
  have hfun : (fun t => SG23Spec.Spw.gA (chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s)
      (vel (chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s))
      (vel (chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s)) t) =
      fun t => s ^ 2 * (1 / b ^ 2 - 1 / b - (1 - t / b) ^ 2) :=
    funext fun t => gA_chordSlice_PW hb.ne' s t
  have hint : ∫ t in (0 : ℝ)..b, s ^ 2 * (1 / b ^ 2 - 1 / b - (1 - t / b) ^ 2) =
      s ^ 2 * (1 / b - 1 - b / 3) := by
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_energyPrim hb.ne' s t)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    field_simp
    ring
  show 1 / 2 * ∫ t in (0 : ℝ)..b, _ = _
  rw [hfun, hint]

theorem pwChordEnergy : PWChordEnergy := by
  intro s
  rw [energy_PW two_pos]
  ring

theorem chordStart_PW {b : ℝ} (hb : b ≠ 0) (s : ℝ) :
    chordPoint SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s 0 = sigPW (0 + s • uStd 0) := by
  show chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s 0 = _
  rw [chordSlice_apply_PW hb, sigPW_line, zero_smul, add_zero]; rfl

theorem chordFinish_PW {b : ℝ} (hb : b ≠ 0) (s : ℝ) :
    chordPoint SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s b = normalGeo SG23Spec.Spw sigPW ellPW 0 b := by
  show chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s b = _
  rw [chordSlice_apply_PW hb, normalGeo_PW]
  ext k; fin_cases k <;> simp [cA, cV] <;> field_simp <;> ring

/-! ### Ctl-C: the direct witness (`b = 2`, every `s ≠ 0`) -/

theorem density_two_neg {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    s ^ 2 * (1 / (2 : ℝ) ^ 2 - 1 / 2 - (1 - t / 2) ^ 2) < 0 := by
  have hs2 : 0 < s ^ 2 := by positivity
  have : 1 / (2 : ℝ) ^ 2 - 1 / 2 - (1 - t / 2) ^ 2 < 0 := by nlinarith [sq_nonneg (1 - t / 2)]
  exact mul_neg_of_pos_of_neg hs2 this

theorem pwChordWitness : PWChordWitness := by
  intro δ hδ
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  refine ⟨two_pos, hδ, fun s _ hs0 => ⟨chordStart_PW h2 s, chordFinish_PW h2 s, ?_,
    fun t _ => c1_chordSlice_PW h2 s t, fun t _ => ?_, fun t _ => ?_, ?_⟩⟩
  · rw [chordSlice_PW h2]
    exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  · rw [gA_chordSlice_PW h2]; exact density_two_neg hs0 t
  · obtain ⟨hc, hd⟩ := c1_chordSlice_PW h2 s t
    refine ⟨hc, hd, ?_, future_chordSlice_PW two_pos s t⟩
    rw [gA_chordSlice_PW h2]; exact density_two_neg hs0 t
  · rw [energy_PW two_pos]
    have hs2 : 0 < s ^ 2 := by positivity
    nlinarith

/-! ### Second derivatives of `s ↦ s² c` -/

theorem deriv_sq_mul (c : ℝ) : deriv (fun s : ℝ => s ^ 2 * c) = fun s => 2 * s * c := by
  funext s
  have h := (hasDerivAt_pow 2 s).mul_const c
  rw [h.deriv]; push_cast; ring

theorem deriv_sq_mul_zero (c : ℝ) : deriv (fun s : ℝ => s ^ 2 * c) 0 = 0 := by
  rw [deriv_sq_mul]; ring

theorem deriv2_sq_mul (c : ℝ) : deriv (deriv (fun s : ℝ => s ^ 2 * c)) 0 = 2 * c := by
  rw [deriv_sq_mul]
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const c
  rw [show (fun s : ℝ => 2 * s * c) = fun s => 2 * id s * c from rfl, h.deriv]; ring

theorem chordDensity_fun_PW {b : ℝ} (hb : b ≠ 0) (t : ℝ) :
    (fun s => chordDensity SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s t) =
      fun s => s ^ 2 * (1 / b ^ 2 - 1 / b - (1 - t / b) ^ 2) :=
  funext fun s => chordDensity_PW hb s t

/-! ### N1: zero parameter null -/

theorem pwZeroParamNull : PWZeroParamNull := by
  refine ⟨fun t => by rw [chordDensity_PW two_ne_zero]; ring, fun h => ?_⟩
  have := h 0 ⟨le_rfl, zero_le_two⟩
  rw [gA_chordSlice_PW two_ne_zero] at this
  simp at this

/-! ### N2: future reversed -/

theorem revSlice_eq (s : ℝ) : revSlice s = fun r => cA s + (2 - r) • cV 2 s := by
  funext r; simp only [revSlice, chordSlice_apply_PW two_ne_zero]

theorem vel_revSlice (s r : ℝ) : vel (E := E4) (revSlice s) r = -cV 2 s := by
  rw [revSlice_eq, vel_E4]
  have h : HasDerivAt (fun r : ℝ => cA s + (2 - r) • cV 2 s) ((-1 : ℝ) • cV 2 s) r := by
    simpa using (((hasDerivAt_id r).const_sub 2).smul_const (cV 2 s)).const_add (cA s)
  rw [h.deriv, neg_one_smul]

theorem pwReversedPast : PWReversedPast := by
  intro s hs0
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  have hpt : ∀ r, revSlice s r = cA s + (2 - r) • cV 2 s := fun r => by rw [revSlice_eq]
  have hgA : ∀ r, SG23Spec.Spw.gA (revSlice s) (vel (revSlice s)) (vel (revSlice s)) r =
      s ^ 2 * (1 / (2 : ℝ) ^ 2 - 1 / 2 - (1 - (2 - r) / 2) ^ 2) := fun r => by
    have hneg : ∀ z v : E4, g (fun _ : ℝ => (2 : ℝ)) z (-v) (-v) = g (fun _ : ℝ => (2 : ℝ)) z v v :=
      fun z v => by rw [g_apply, g_apply]; simp only [Pi.neg_apply]; ring
    rw [gA_pw, vel_revSlice, hpt, hneg, density_PW h2]
  have hnf : ∀ r, ¬ SG23Spec.Spw.IsFutureVecC2 (revSlice s r) (vel (revSlice s) r) := fun r => by
    rw [isFutureVecC2_pw, vel_revSlice, hpt, map_neg, timePair_PW h2]
    have h1 : 0 ≤ s ^ 2 / (2 * 2) := by positivity
    have h3 : 0 ≤ s ^ 2 * (1 - (2 - r) / 2) ^ 2 := by positivity
    intro h; linarith
  refine ⟨?_, ?_, fun t _ => ?_, fun t _ => hnf t, fun h => hnf 0 (h 0 ⟨le_rfl, zero_le_two⟩).2.2.2⟩
  · show chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 s (2 - 0) = _
    rw [sub_zero]; exact chordFinish_PW h2 s
  · show chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 s (2 - 2) = _
    rw [sub_self]; exact chordStart_PW h2 s
  · rw [hgA]; exact density_two_neg hs0 _

/-! ### N3 / N3b: negative energy but locally spacelike; flat endpoint-coefficient threshold `b = 1`
(C1 name `PWFocalBoundary` is a misnomer; the actual focal point in `Spw` is `π/4`, not formalized) -/

theorem pwNegEnergySpacelike : PWNegEnergySpacelike := by
  have hb : (4 / 5 : ℝ) ≠ 0 := by norm_num
  refine ⟨fun s hs0 => ⟨?_, ?_, fun h => ?_⟩, ?_⟩
  · rw [energy_PW (by norm_num)]; ring
  · rw [gA_chordSlice_PW hb]
    have hs2 : 0 < s ^ 2 := by positivity
    norm_num; positivity
  · have := h (4 / 5) ⟨by norm_num, le_rfl⟩
    rw [gA_chordSlice_PW hb] at this
    have hs2 : 0 < s ^ 2 := by positivity
    norm_num at this; nlinarith
  · rw [chordDensity_fun_PW hb, deriv2_sq_mul]; norm_num

theorem pwFocalBoundary : PWFocalBoundary := by
  have hb : (1 : ℝ) ≠ 0 := one_ne_zero
  refine ⟨fun s => ⟨by rw [chordDensity_PW hb]; ring, fun h => ?_⟩, ?_⟩
  · have := h 1 ⟨zero_le_one, le_rfl⟩
    rw [gA_chordSlice_PW hb] at this
    norm_num at this
  · rw [chordDensity_fun_PW hb, deriv2_sq_mul]; norm_num

/-! ### N4: missing uniform remainder control (abstract function, not a curve) -/

theorem nuF_ne {t : ℝ} (ht : t ≠ 0) : (fun s => nuF s t) = fun s => s ^ 2 * (s ^ 2 - t) := by
  funext s; simp [nuF, ht]

theorem nuF_zero : (fun s => nuF s 0) = fun s => s ^ 2 * (-1) := by
  funext s; simp [nuF]

theorem deriv_nuF_ne {t : ℝ} (ht : t ≠ 0) :
    deriv (fun s => nuF s t) = fun s => 4 * s ^ 3 - 2 * t * s := by
  rw [nuF_ne ht]
  funext s
  have h : HasDerivAt (fun s : ℝ => s ^ 2 * (s ^ 2 - t))
      (↑2 * s ^ (2 - 1) * (s ^ 2 - t) + s ^ 2 * (↑2 * s ^ (2 - 1))) s :=
    (hasDerivAt_pow 2 s).mul ((hasDerivAt_pow 2 s).sub_const t)
  rw [h.deriv]; simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; ring

theorem noUniformRemainder : NoUniformRemainder := by
  refine ⟨fun t _ => by by_cases ht : t = 0 <;> simp [nuF, ht], fun t _ => ?_, fun t ht => ?_, ?_⟩
  · by_cases ht : t = 0
    · rw [ht, nuF_zero, deriv_sq_mul_zero]
    · rw [deriv_nuF_ne ht]; ring
  · by_cases ht0 : t = 0
    · rw [ht0, nuF_zero, deriv2_sq_mul]; norm_num
    · rw [deriv_nuF_ne ht0]
      have h : HasDerivAt (fun s : ℝ => 4 * s ^ 3 - 2 * t * s)
          (4 * (↑3 * (0 : ℝ) ^ (3 - 1)) - 2 * t * 1) 0 :=
        ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 4).sub ((hasDerivAt_id (0 : ℝ)).const_mul (2 * t))
      rw [h.deriv]
      have : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      norm_num; linarith
  · rintro ⟨δ, hδ, hall⟩
    set s : ℝ := min (δ / 2) (1 / 2) with hs_def
    have hs : 0 < s := lt_min (by linarith) (by norm_num)
    have hsδ : |s| < δ := by
      rw [abs_of_pos hs]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hs1 : s ≤ 1 / 2 := min_le_right _ _
    have ht : s ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by nlinarith⟩
    have := hall s hs.ne' hsδ (s ^ 2) ht
    have hne : s ^ 2 ≠ 0 := by positivity
    simp [nuF, hne] at this

/-! ### N5 / N5b: endpoint-free and splice through `γ` -/

theorem freeSlice_eq (s : ℝ) : freeSlice s = fun t => cA s + t • (ev 0 : E4) := by
  funext t; simp only [freeSlice, sigPW_line]; rfl

theorem pwEndpointFree : PWEndpointFree := by
  intro s hs0
  have hv : ∀ t, vel (E := E4) (freeSlice s) t = ev 0 := fun t => by
    rw [freeSlice_eq, vel_E4]; exact (hasDerivAt_affine _ _ t).deriv
  have hs2 : 0 < s ^ 2 := by positivity
  refine ⟨by simp [freeSlice], fun t _ => ⟨?_, ?_, ?_, ?_⟩, fun h => ?_⟩
  · rw [freeSlice_eq]; exact (hasDerivAt_affine _ _ t).continuousAt
  · rw [freeSlice_eq]; exact (c1_affine _ _ t).2
  · rw [gA_pw, hv, freeSlice_eq, g_apply, H_two]
    simp [cA, ev]; linarith
  · rw [isFutureVecC2_pw, hv, freeSlice_eq, g_tau_left, H_two]
    simp [cA, ev]; nlinarith
  · rw [freeSlice_eq, normalGeo_PW] at h
    have := congrFun h 2
    simp [cA, ev] at this
    exact hs0 this

theorem brokenSlice_eq (s : ℝ) : brokenSlice s =
    fun t => if t ≤ 1 then cA s + t • cV 1 s else (![t, 0, 0, 0] : E4) := by
  funext t
  simp only [brokenSlice, chordSlice_apply_PW one_ne_zero, normalGeo_PW]

theorem pwBrokenSplice : PWBrokenSplice := by
  intro s
  have hγ : ∀ t : ℝ, (![t, 0, 0, 0] : E4) = gamN t := fun t => by
    ext k; fin_cases k <;> simp [gamN, vN]
  have hev : ∀ t ∈ Ioo (1 : ℝ) 2, brokenSlice s =ᶠ[𝓝 t] gamN := fun t ht => by
    filter_upwards [lt_mem_nhds ht.1] with r hr
    rw [brokenSlice_eq]; simp only [not_le.2 hr, if_false, hγ]
  have hnull : ∀ t ∈ Ioo (1 : ℝ) 2,
      SG23Spec.Spw.gA (brokenSlice s) (vel (brokenSlice s)) (vel (brokenSlice s)) t = 0 := by
    intro t ht
    have hvel : vel (E := E4) (brokenSlice s) t = vN := by
      rw [vel_E4, (hev t ht).deriv_eq, ← vel_E4, vel_gamN]
    rw [gA_pw, hvel, (hev t ht).eq_of_nhds]
    exact g_vN_self (gamN_two t) (gamN_three t)
  refine ⟨?_, ?_, ?_, hnull, fun h => ?_⟩
  · rw [brokenSlice_eq]; simp only [zero_le_one, if_true, zero_smul, add_zero, sigPW_line]; rfl
  · rw [brokenSlice_eq, normalGeo_PW]; norm_num
  · rw [brokenSlice_eq]
    refine (Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_).continuousOn
    · refine continuous_pi fun k => ?_
      fin_cases k <;> simp <;> fun_prop
    · intro t ht
      have ht' : t = 1 := ht
      rw [ht']
      ext k; fin_cases k <;> simp [cA, cV]
  · have := h (3 / 2) ⟨by norm_num, by norm_num⟩
    rw [hnull (3 / 2) ⟨by norm_num, by norm_num⟩] at this
    exact lt_irrefl 0 this

/-- **All SG-37 direct controls.** -/
theorem sg37Controls : SG37Controls :=
  ⟨pwSurfaceData, pwChordClosedForm, pwChordWitness, pwChordEnergy, pwZeroParamNull, pwReversedPast,
    pwNegEnergySpacelike, pwFocalBoundary, noUniformRemainder, pwEndpointFree, pwBrokenSplice⟩

end SG37Spec

end SingularityLab.Geometry
