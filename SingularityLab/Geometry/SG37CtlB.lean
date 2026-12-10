import SingularityLab.Geometry.SG37SpecB
import SingularityLab.Geometry.SG37Ctl

/-!
# SG-37 Ctl-E: the curvature-decisive control (defocusing plane wave `q ≡ −2`), direct proof

Imports no SG-37 general proof module.  Same surface `sigPW`, same null geodesic `γ(t) = (t,0,0,0)`,
same coordinate chord as the `Spw` control; only the plane-wave profile changes sign
(`H = −(x² + y²)`).  The density becomes `s²(1/b² − 1/b + (1 − t/b)²)`, positive at `t = 0` for
`b = 2`: the curvature sign flips the G26 outcome.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG37Spec

open ContinuousLinearMap Filter Topology Set
open SG31Spec SG32Spec SG33Spec SG34Spec SG35Spec SG36Spec PlaneWave
open Minkowski (E4 ev)

theorem spwN_met_g (x y : E4) : (SpwNeg.met x).g y = g (fun _ : ℝ => (-2 : ℝ)) y := rfl

theorem H_negtwo (z : E4) : H (fun _ : ℝ => (-2 : ℝ)) z = -(z 2 ^ 2 + z 3 ^ 2) := by
  simp only [H]; ring

theorem gA_neg (G V W : ℝ → E4) (t : ℝ) :
    SpwNeg.gA G V W t = g (fun _ : ℝ => (-2 : ℝ)) (G t) (V t) (W t) :=
  gA_eq (q := fun _ : ℝ => (-2 : ℝ)) contDiff_const G V W t

theorem ellNeg_contDiff : ContDiff ℝ 1 ellNeg := by
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · simpa [ellNeg] using (contDiff_const : ContDiff ℝ 1 fun _ : Fin 2 → ℝ => (1 : ℝ))
  · simpa [ellNeg] using ((contDiff_apply ℝ ℝ (0 : Fin 2)).pow 2).add
      ((contDiff_apply ℝ ℝ (1 : Fin 2)).pow 2)
  · simpa [ellNeg] using (contDiff_apply ℝ ℝ (0 : Fin 2)).neg
  · simpa [ellNeg] using (contDiff_apply ℝ ℝ (1 : Fin 2)).neg

theorem ellNeg_zero : ellNeg 0 = vN := by
  ext k; fin_cases k <;> simp [ellNeg, vN]

theorem nullNormal_neg : IsNullNormalSurfaceAt SpwNeg sigPW ellNeg 0 := by
  refine ⟨Eventually.of_forall fun u => chartAt_source_E4 _ _, ?_,
    ellNeg_contDiff.contDiffAt, ?_, Eventually.of_forall fun u => ⟨?_, fun w => ?_⟩, ?_⟩
  · rw [surfRead_E4]; exact sigPW_contDiff.contDiffAt
  · intro w hw
    have hb : gBase SpwNeg sigPW 0 = g (fun _ : ℝ => (-2 : ℝ)) (sigPW 0) := by
      simp only [gBase, spwN_met_g, chartAt_E4_apply]
    rw [hb, surfTan_PW, g_apply]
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
  · rw [spwN_met_g, surfRead_E4, g_apply, H_negtwo]
    simp [sigPW, ellNeg]
    ring
  · rw [spwN_met_g, surfRead_E4, g_apply, H_negtwo, sigPW_fderiv]
    simp [sigPW, ellNeg]
  · rw [ellNeg_zero]; exact vN_ne_zero

theorem gamN_geo_neg : SpwNeg.IsSpacetimeGeodesic gamN univ :=
  (LorentzSpacetime.toC2_isSpacetimeGeodesic_iff _ gamN univ).2
    (isMaximal_gamN (q := fun _ : ℝ => (-2 : ℝ)) contDiff_const).1

theorem normal_neg : normalGeo SpwNeg sigPW ellNeg 0 = gamN := by
  have hv : vel (E := E4) gamN 0 = ellNeg 0 := by rw [vel_gamN, ellNeg_zero]
  obtain ⟨-, heq⟩ := (SpwNeg.maxGeo_spec (sigPW 0) (ellNeg 0) 0).2.2.2.2 gamN univ
    gamN_geo_neg (mem_univ 0) (by rw [sigPW_zero]; simp [gamN]) hv
  exact funext fun t => (heq (mem_univ t)).symm

theorem normalGeo_neg (t : ℝ) : normalGeo SpwNeg sigPW ellNeg 0 t = ![t, 0, 0, 0] := by
  rw [normal_neg]; ext k; fin_cases k <;> simp [gamN, vN]

theorem chordEnd_neg (b : ℝ) : chordEnd SpwNeg sigPW ellNeg 0 b = ![b, 0, 0, 0] := by
  simp only [chordEnd, chartAt_E4_apply, normalGeo_neg]

theorem chordVel_neg {b : ℝ} (hb : b ≠ 0) (s : ℝ) :
    chordVel SpwNeg sigPW ellNeg 0 (uStd 0) b s = cV b s := by
  simp only [chordVel, chordEnd_neg, surfRead_line_PW]
  ext k; fin_cases k <;> simp [cA, cV] <;> field_simp

theorem chordRead_neg {b : ℝ} (hb : b ≠ 0) (s t : ℝ) :
    chordRead SpwNeg sigPW ellNeg 0 (uStd 0) b s t = cA s + t • cV b s := by
  rw [chordRead_eq_add_smul, surfRead_line_PW, chordVel_neg hb]

theorem chordSlice_neg {b : ℝ} (hb : b ≠ 0) (s : ℝ) :
    chordSlice SpwNeg sigPW ellNeg 0 (uStd 0) b s = fun t => cA s + t • cV b s := by
  funext t
  show (chartAt E4 (sigPW 0)).symm (chordRead SpwNeg sigPW ellNeg 0 (uStd 0) b s t) = _
  rw [chartAt_symm_E4, chordRead_neg hb]

theorem density_neg {b : ℝ} (hb : b ≠ 0) (s t : ℝ) :
    g (fun _ : ℝ => (-2 : ℝ)) (cA s + t • cV b s) (cV b s) (cV b s) =
      s ^ 2 * (1 / b ^ 2 - 1 / b + (1 - t / b) ^ 2) := by
  rw [g_apply, H_negtwo]
  simp [cA, cV]
  field_simp
  ring

theorem chordDensity_neg {b : ℝ} (hb : b ≠ 0) (s t : ℝ) :
    chordDensity SpwNeg sigPW ellNeg 0 (uStd 0) b s t =
      s ^ 2 * (1 / b ^ 2 - 1 / b + (1 - t / b) ^ 2) := by
  rw [chordDensity, spwN_met_g, chordRead_neg hb, chordVel_neg hb, density_neg hb]

theorem gA_chordSlice_neg {b : ℝ} (hb : b ≠ 0) (s t : ℝ) :
    SpwNeg.gA (chordSlice SpwNeg sigPW ellNeg 0 (uStd 0) b s)
      (vel (chordSlice SpwNeg sigPW ellNeg 0 (uStd 0) b s))
      (vel (chordSlice SpwNeg sigPW ellNeg 0 (uStd 0) b s)) t =
      s ^ 2 * (1 / b ^ 2 - 1 / b + (1 - t / b) ^ 2) := by
  have hv : vel (E := E4) (chordSlice SpwNeg sigPW ellNeg 0 (uStd 0) b s) t = cV b s := by
    rw [chordSlice_neg hb, vel_E4]; exact (hasDerivAt_affine _ _ t).deriv
  have hp : chordSlice SpwNeg sigPW ellNeg 0 (uStd 0) b s t = cA s + t • cV b s := by
    rw [chordSlice_neg hb]
  rw [gA_neg, hv, hp, density_neg hb]

/-- **Ctl-E.** -/
theorem pwDefocusFlip : PWDefocusFlip := by
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  refine ⟨nullNormal_neg, normalGeo_neg, fun t => ?_, fun s t => ?_, fun s t => chordDensity_neg h2 s t,
    fun s hs0 => ⟨?_, fun h => ?_⟩, ?_⟩
  · show (PlaneWave.spacetime (fun _ : ℝ => (-2 : ℝ)) contDiff_const).toC2.ricA
      (normalGeo SpwNeg sigPW ellNeg 0) t = -2
    rw [LorentzSpacetime.toC2_ricA, normal_neg]
    exact ricA_gamN (q := fun _ : ℝ => (-2 : ℝ)) contDiff_const t
  · rw [chordRead_neg h2, chordRead_PW h2]
  · rw [gA_chordSlice_neg h2]
    have hs2 : 0 < s ^ 2 := by positivity
    norm_num; positivity
  · have := h 0 ⟨le_rfl, zero_le_two⟩
    rw [gA_chordSlice_neg h2] at this
    have hs2 : 0 < s ^ 2 := by positivity
    norm_num at this; nlinarith
  · have hfun : (fun s => chordDensity SpwNeg sigPW ellNeg 0 (uStd 0) 2 s 0) =
        fun s => s ^ 2 * (1 / (2 : ℝ) ^ 2 - 1 / 2 + (1 - 0 / 2) ^ 2) :=
      funext fun s => chordDensity_neg h2 s 0
    rw [hfun, deriv2_sq_mul]; norm_num

end SG37Spec

end SingularityLab.Geometry
