import SingularityLab.Geometry.SG36Main
import SingularityLab.Geometry.SG36Ctl

/-!
# SG-36 witness (P-03 main line Q2b): the chord connection in actual `C²` Minkowski

`ChordConnectionWitness` (G20 of `SG36Spec`) realised in the actual `C²` Minkowski `Smink`, inward
unit sphere, `d = 2`, `w = uStd 0`, `b = 2`: for every `0 < |s| < 1` the chord slice from `σ(s)` to
`γ(2)` is an actual `C¹` curve that starts on `σ`, ends at `γ(b)`, is **pointwise timelike** with
mass `(√(1−s²) − 1)/2 < 0`, is **future-directed** (`η(e₀, v) = −1 < 0`) and has **negative**
normalized energy `(√(1−s²) − 1)/2`.

The chart form `cUp s t`, the constant velocity `cVel s` and the mass are computed explicitly; the
C1 file, the direct control file and the general file are imported.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG36Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral
open SG31Spec SG32Spec SG33Spec SG34Spec SG35Spec LorentzSpacetimeC2
open Minkowski (E4 ev)

/-- The chord start `c σ(u₀ + s w) = (0, s, 0, √(1 − s²))`. -/
noncomputable def cBase (s : ℝ) : E4 := ![0, s, 0, Real.sqrt (1 - s ^ 2)]

/-- The chord half-velocity `(1/2)•(2, −s, 0, −1 − √(1 − s²))`. -/
noncomputable def cHalf (s : ℝ) : E4 :=
  (1 / 2 : ℝ) • (![2, -s, 0, -1 - Real.sqrt (1 - s ^ 2)] : E4)

/-- The chord line in the identity chart of `Smink`: `A(s) + t • v(s)`. -/
noncomputable def cUp (s : ℝ) : ℝ → E4 := fun t => cBase s + t • cHalf s

/-- The constant chord velocity `(1, −s/2, 0, −(1 + √(1 − s²))/2)`. -/
noncomputable def cVel (s : ℝ) : E4 :=
  ![1, -(s / 2), 0, -((1 + Real.sqrt (1 - s ^ 2)) / 2)]

theorem cVel_eq_cHalf (s : ℝ) : cVel s = cHalf s := by
  funext i
  fin_cases i <;> simp [cVel, cHalf] <;> ring

theorem hasDerivAt_cUp (s t : ℝ) : HasDerivAt (cUp s) (cVel s) t := by
  have h := hasDerivAt_affine (cBase s) (cHalf s) t
  rw [cVel_eq_cHalf]
  exact h

/-- **The pointwise mass of the chord**: `η(v,v) = (√(1 − s²) − 1)/2`. -/
theorem cVel_eta (s : ℝ) (hs : |s| < 1) :
    Minkowski.eta (cVel s) (cVel s) = (Real.sqrt (1 - s ^ 2) - 1) / 2 := by
  have hq : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := by
    apply Real.sq_sqrt
    nlinarith [abs_lt.1 hs]
  rw [Minkowski.eta_apply]
  simp only [cVel, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp
  ring_nf
  nlinarith [hq]

/-- **The velocity is future-directed**: `η(e₀, v) = −1 < 0`. -/
theorem cVel_future (s : ℝ) : Minkowski.eta (ev 0 : E4) (cVel s) < 0 := by
  rw [Minkowski.eta_apply]
  simp [cVel, ev]

theorem timeVec_smink (x : E4) : Smink.timeVecC2 x = (ev 0 : E4) := rfl

theorem futureVec_smink (x v : E4) :
    Smink.IsFutureVecC2 x v ↔ Minkowski.eta (ev 0) v < 0 := by
  show (Smink.met x).g (chartAt E4 x x) (Smink.timeVecC2 x) v < 0 ↔ _
  rw [smink_g, show Smink.timeVecC2 x = (ev 0 : E4) from rfl]

theorem chordStart_smink (s : ℝ) : cUp s 0 = sphS (0 + s • uStd 0) := by
  simp only [cUp, cBase, cHalf, zero_smul, add_zero]
  ext i
  fin_cases i <;> simp [sphS_apply, rr, uStd]

theorem chordEnd_smink' (s : ℝ) : cUp s 2 = normalGeo Smink sphS ellIn 0 2 := by
  rw [show normalGeo Smink sphS ellIn 0 = lineE (-1) from by
    rw [ellIn_eq']; exact (normal_ellE (-1)).2]
  rw [lineE, ellE_zero, sphS_apply, rr_zero, Real.sqrt_one]
  simp only [cUp, cBase, cHalf, one_div, smul_smul]
  ext i
  fin_cases i <;> simp
  all_goals try ring

/-- The chord point of `Smink` is `cUp`. -/
theorem chordPoint_smink (s t : ℝ) :
    chordPoint Smink sphS ellIn 0 (uStd 0) 2 s t = cUp s t := by
  have h := chordClosedForm s t
  rw [chordPoint, chartAt_symm_E4]
  simp only [cUp, cBase, cHalf, smul_smul, h]
  rw [show t * (1 / 2 : ℝ) = t / 2 from by ring]

theorem chordSlice_smink (s : ℝ) :
    chordSlice Smink sphS ellIn 0 (uStd 0) 2 s = cUp s := by
  funext t
  exact chordPoint_smink s t

theorem vel_chordSlice (s t : ℝ) : vel (E := E4) (cUp s) t = cVel s := by
  rw [vel_E4, (hasDerivAt_cUp s t).deriv]

theorem gA_chordSlice (s : ℝ) (hs : |s| < 1) (t : ℝ) :
    Smink.gA (cUp s) (vel (E := E4) (cUp s)) (vel (E := E4) (cUp s)) t
      = (Real.sqrt (1 - s ^ 2) - 1) / 2 := by
  rw [smink_gA, vel_chordSlice]
  exact cVel_eta s hs

/-- `cUp s` is `C¹` at every `t` (affine), so the chord slice is a `C¹` curve in the identity
chart. -/
theorem contDiffAt_cUp (s t : ℝ) : ContDiffAt ℝ 1 (cUp s) t := by
  have h : cUp s = fun τ => cBase s + τ • cHalf s := rfl
  rw [h]
  fun_prop

/-- **G20: the chord connection witness in actual `C²` Minkowski.** -/
theorem chordConnectionWitness : ChordConnectionWitness := by
  refine ⟨1, by norm_num, by norm_num, fun s hs hs0 => ?_⟩
  have hs1 : |s| < 1 := by
    rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
  have hsq : 0 < s ^ 2 := sq_pos_iff.2 hs0
  have hq : Real.sqrt (1 - s ^ 2) < 1 := by
    have hlt : 1 - s ^ 2 < 1 ^ 2 := by rw [one_pow]; linarith
    have h0 : (0:ℝ) ≤ 1 - s ^ 2 := by nlinarith [abs_lt.1 hs1]
    have := Real.sqrt_lt_sqrt h0 hlt
    simpa using this
  have hneg : (Real.sqrt (1 - s ^ 2) - 1) / 2 < 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- start on σ
    rw [chordPoint_smink, chordStart_smink]
  · -- end at γ(b)
    rw [chordPoint_smink, chordEnd_smink']
  · -- continuity
    rw [chordSlice_smink]
    exact (continuous_iff_continuousAt.2 fun t => (contDiffAt_cUp s t).continuousAt).continuousOn
  · -- C¹ at each point
    intro t ht
    rw [chordSlice_smink]
    refine ⟨(contDiffAt_cUp s t).continuousAt, ?_⟩
    show ContDiffAt ℝ 1 (fun r => cUp s r) t
    exact contDiffAt_cUp s t
  · -- pointwise timelike
    intro t ht
    rw [chordSlice_smink]
    exact lt_of_eq_of_lt (gA_chordSlice s hs1 t) hneg
  · -- future timelike
    intro t ht
    rw [chordSlice_smink]
    refine ⟨(contDiffAt_cUp s t).continuousAt, ?_, ?_, ?_⟩
    · show ContDiffAt ℝ 1 (fun r => cUp s r) t
      exact contDiffAt_cUp s t
    · rw [gA_chordSlice s hs1 t]; exact hneg
    · rw [futureVec_smink]
      rw [show vel (E := E4) (cUp s) t = cVel s from vel_chordSlice s t]
      exact cVel_future s
  · -- negative energy
    rw [chordEnergy, chordSlice_smink, curveEnergyC2]
    have hconst : ∀ t ∈ Set.uIcc (0:ℝ) 2,
        Smink.gA (cUp s) (vel (E := E4) (cUp s)) (vel (E := E4) (cUp s)) t
          = (Real.sqrt (1 - s ^ 2) - 1) / 2 := fun t _ => gA_chordSlice s hs1 t
    rw [intervalIntegral.integral_congr hconst,
      intervalIntegral.integral_const, smul_eq_mul]
    norm_num
    linarith

/-- **The SG-36 controls conjunction** (direct controls; the obstruction and the closed form). -/
theorem sg36Controls : SG36Controls :=
  ⟨surfaceStartObstruction, chordClosedForm⟩

end SG36Spec

end SingularityLab.Geometry
