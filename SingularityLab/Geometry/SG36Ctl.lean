import SingularityLab.Geometry.SG36Spec
import SingularityLab.Geometry.SG35Ctl

/-!
# SG-36 direct controls (actual `C²` Minkowski `Smink`, inward unit sphere, `d = 2`, `w = uStd 0`)

Proves `ChordClosedForm` and `SurfaceStartObstruction` of `SG36Spec` by **direct computation**,
before any SG-36 general proof (the contract requires controls first).  This file imports only the
C1 file and the frozen SG-32/33/34/35 control files; it does not import any SG-36 general proof.
The witness `ChordConnectionWitness` needs the general `C¹`/future-direction machinery and lives in
`SG36CtlConsumer.lean`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG36Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral
open SG31Spec SG32Spec SG33Spec SG34Spec SG35Spec LorentzSpacetimeC2
open Minkowski (E4 ev)

/-! ### Readings of the chord constructions on `Smink` -/

theorem chordEnd_smink : chordEnd Smink sphS ellIn 0 2 = ![2, 0, 0, -1] := by
  simp only [chordEnd, normal_ellE, lineE, ellIn_eq', ellE_zero, sphS_apply,
    rr_zero, Real.sqrt_one, chartAt_E4_apply]
  ext i
  fin_cases i <;> norm_num

theorem surfRead_chord_start (s : ℝ) :
    surfRead (E := E4) sphS 0 (0 + s • uStd 0) = ![0, s, 0, Real.sqrt (1 - s ^ 2)] := by
  rw [surfRead_E4]
  ext i
  fin_cases i <;> simp [sphS_apply, rr, uStd]

/-- The chord difference `c(γ b) − c σ(u₀ + sw)` at `b = 2`. -/
theorem chordDiff_smink (s : ℝ) :
    (![2, 0, 0, -1] : E4) - ![0, s, 0, Real.sqrt (1 - s ^ 2)] =
      ![2, -s, 0, -1 - Real.sqrt (1 - s ^ 2)] := by
  funext i
  fin_cases i <;> simp

/-- **The chord closed form**: `chordRead` at `b = 2` in the identity chart. -/
theorem chordClosedForm : ChordClosedForm := by
  intro s t
  rw [chordRead, surfRead_chord_start, chordEnd_smink, chordDiff_smink]

/-- The chord velocity at `b = 2`: `(1/2) • (2, −s, 0, −1 − √(1 − s²))`. -/
theorem chordVel_smink (s : ℝ) :
    chordVel Smink sphS ellIn 0 (uStd 0) 2 s =
      ((1 : ℝ) / 2) • (![2, -s, 0, -1 - Real.sqrt (1 - s ^ 2)] : E4) := by
  rw [chordVel, chordEnd_smink, surfRead_chord_start, chordDiff_smink]

/-! ### The SG-35 slice at `t = 3/2` is spacelike -/

/-- (Input) the velocity vector `(1, −(3/11)s, 0, −1)` of the SG-35 slice at `t = 3/2`. -/
noncomputable def spVel (s : ℝ) : E4 := ![1, -(3 / 11 * s), 0, -1]

theorem spVel_eta (s : ℝ) : Minkowski.eta (spVel s) (spVel s) = 9 * s ^ 2 / 121 := by
  rw [Minkowski.eta_apply]
  simp only [spVel, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp
  ring

/-- On `(1, 2)` the SG-35 glued slice of the `b = 2` field is the affine line `ℓ t + s • V₂ t`. -/
theorem surfStartVar_affine {s t : ℝ} (h1 : 1 < t) :
    surfStartVar Smink sphS ellIn 0 (uStd 0) ctlV₁ ctlV₂ (1 / 2) 1 s t =
      lineE (-1) t + s • ctlV₂ t := by
  rw [ellIn_eq', surfStartVar_smink]
  rw [if_neg (by intro h; linarith), if_neg (by intro h; linarith)]

theorem smul_e1 (c : ℝ) : c • (![0, 1, 0, 0] : E4) = ![0, c, 0, 0] := by
  ext i
  fin_cases i <;> simp

theorem ctlV₂_deriv : HasDerivAt ctlV₂ ((-((3:ℝ) / 11)) • (![0, 1, 0, 0] : E4)) ((3:ℝ) / 2) := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t) (2 : ℝ) ((3:ℝ) / 2) := by
    simpa using (hasDerivAt_id ((3:ℝ) / 2)).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * ((3:ℝ) / 2)) ((3:ℝ) / 2) := by
    simpa using hasDerivAt_pow 2 ((3:ℝ) / 2)
  have hp : HasDerivAt (fun t : ℝ => 2 * t - t ^ 2) (2 - 2 * ((3:ℝ) / 2)) ((3:ℝ) / 2) := h1.sub h2
  have hc := hp.const_mul ((3:ℝ) / 11)
  have hval : ((3:ℝ) / 11) * (2 - 2 * ((3:ℝ) / 2)) = -((3:ℝ) / 11) := by norm_num
  rw [hval] at hc
  have hs := hc.smul_const (![0, 1, 0, 0] : E4)
  rw [smul_e1] at hs
  rw [ctlV₂_eq, smul_e1]
  exact hs

theorem lineE_deriv : HasDerivAt (lineE (-1)) (ellIn 0) (3 / 2) := by
  rw [ellIn_eq']
  exact hasDerivAt_lineE (-1) (3 / 2)

/-- **The obstruction, part (ii)**: the SG-35 slice at `t = 3/2` is spacelike for every `s ≠ 0`,
with `η = 9 s² / 121 > 0`. -/
theorem surfStart_spacelike_at (s : ℝ) (hs : s ≠ 0) :
    0 < Smink.gA (fun t => surfStartVar Smink sphS ellIn 0 (uStd 0) ctlV₁ ctlV₂ (1 / 2) 1 s t)
      (vel (E := E4)
        (fun t => surfStartVar Smink sphS ellIn 0 (uStd 0) ctlV₁ ctlV₂ (1 / 2) 1 s t))
      (vel (E := E4)
        (fun t => surfStartVar Smink sphS ellIn 0 (uStd 0) ctlV₁ ctlV₂ (1 / 2) 1 s t)) ((3:ℝ) / 2) := by
  set F : ℝ → E4 := fun t => surfStartVar Smink sphS ellIn 0 (uStd 0) ctlV₁ ctlV₂
    ((1:ℝ) / 2) 1 s t with hF
  change 0 < Smink.gA F (vel F) (vel F) ((3:ℝ) / 2)
  have heq : F =ᶠ[𝓝 ((3:ℝ) / 2)] fun t => lineE (-1) t + s • ctlV₂ t := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (1:ℝ) < 3 / 2) (by norm_num : (3/2:ℝ) < 2)]
      with t ht
    exact surfStartVar_affine ht.1
  have hderiv : HasDerivAt (fun t => lineE (-1) t + s • ctlV₂ t)
      (ellIn 0 + s • ((-((3:ℝ) / 11)) • (![0, 1, 0, 0] : E4))) ((3:ℝ) / 2) :=
    lineE_deriv.add (ctlV₂_deriv.const_smul s)
  have hvel : vel F ((3:ℝ) / 2) = spVel s := by
    rw [vel_E4, heq.deriv_eq, hderiv.deriv]
    ext i
    fin_cases i <;> (simp [spVel, ellIn_eq', ellE_zero]; try ring)
  rw [smink_gA]
  simp only [hvel]
  rw [spVel_eta]
  positivity

theorem surfaceStartObstruction : SurfaceStartObstruction := by
  refine ⟨ctlSurfaceStartNumbers.2, fun s hs => surfStart_spacelike_at s hs, ?_⟩
  exact ctlBoundarySign.2.2.1

end SG36Spec

end SingularityLab.Geometry
