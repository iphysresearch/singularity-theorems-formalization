import SingularityLab.Geometry.RadialWarpSpacetime
import SingularityLab.MatrixODE.TidalBoundedCutoff

/-! An explicit smooth positive warp for the intended G2 compact collar.
This is the actual background metric only. No claim about the final
perturbed Good/gated spacetime or its H/N hypotheses is made here. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open MatrixODE
open Minkowski (E4)

noncomputable def collarCutoff (t : ℝ) : ℝ :=
  tidalBoundedStep (((1 / 4 : ℝ) - t ^ 2) / (3 / 16))
noncomputable def collarWarpSquare (t : ℝ) : ℝ := 1 + 4 * t ^ 2 * collarCutoff t
noncomputable def collarWarp (t : ℝ) : ℝ := Real.sqrt (collarWarpSquare t)

theorem collarCutoff_contDiff : ContDiff ℝ (⊤ : ℕ∞) collarCutoff := by
  unfold collarCutoff
  exact tidalBoundedStep_contDiff.comp (by fun_prop)
theorem collarCutoff_bounds (t : ℝ) : 0 ≤ collarCutoff t ∧ collarCutoff t ≤ 1 :=
  tidalBoundedStep_bounds _
theorem collarCutoff_one {t : ℝ} (ht : t ^ 2 ≤ 1 / 16) : collarCutoff t = 1 := by
  unfold collarCutoff
  apply tidalBoundedStep_one_of_one_le
  nlinarith
theorem collarCutoff_zero {t : ℝ} (ht : 1 / 4 ≤ t ^ 2) : collarCutoff t = 0 := by
  unfold collarCutoff
  apply tidalBoundedStep_zero_of_nonpos
  nlinarith

theorem collarWarpSquare_lower (t : ℝ) : 1 ≤ collarWarpSquare t := by
  have hp := mul_nonneg (sq_nonneg t) (collarCutoff_bounds t).1
  unfold collarWarpSquare
  nlinarith
theorem collarWarpSquare_upper (t : ℝ) : collarWarpSquare t ≤ 2 := by
  by_cases ht : t ^ 2 ≤ 1 / 4
  · have hp := mul_le_mul_of_nonneg_left (collarCutoff_bounds t).2 (sq_nonneg t)
    unfold collarWarpSquare
    nlinarith
  · have hz := collarCutoff_zero (le_of_lt (lt_of_not_ge ht))
    simp [collarWarpSquare, hz]
theorem collarWarpSquare_contDiff : ContDiff ℝ (⊤ : ℕ∞) collarWarpSquare := by
  have hc := collarCutoff_contDiff
  unfold collarWarpSquare
  fun_prop

theorem collarWarp_contDiff : ContDiff ℝ (⊤ : ℕ∞) collarWarp :=
  collarWarpSquare_contDiff.sqrt (fun t => ne_of_gt (by linarith [collarWarpSquare_lower t]))
theorem collarWarp_bounds (t : ℝ) : 1 ≤ collarWarp t ∧ collarWarp t ≤ Real.sqrt 2 := by
  constructor
  · have h := Real.sqrt_le_sqrt (collarWarpSquare_lower t)
    simpa [collarWarp] using h
  · exact Real.sqrt_le_sqrt (collarWarpSquare_upper t)
theorem collarWarp_pos (t : ℝ) : 0 < collarWarp t := by linarith [(collarWarp_bounds t).1]
theorem collarWarp_collar {t : ℝ} (ht : t ^ 2 ≤ 1 / 16) :
    collarWarp t = Real.sqrt (1 + 4 * t ^ 2) := by simp [collarWarp, collarWarpSquare, collarCutoff_one ht]
theorem collarWarp_flat {t : ℝ} (ht : 1 / 4 ≤ t ^ 2) : collarWarp t = 1 := by
  simp [collarWarp, collarWarpSquare, collarCutoff_zero ht]

noncomputable def collarMetric : LorentzMetric E4 :=
  metric collarWarp collarWarp_contDiff collarWarp_pos
noncomputable def collarSpacetime : LorentzSpacetime E4 Carrier :=
  spacetime collarWarp collarWarp_contDiff collarWarp_pos

theorem collarSpacetime_g_time_time (x : Carrier) :
    (collarSpacetime.met x).g (chartAt E4 x x) (collarSpacetime.timeAt x)
      (collarSpacetime.timeAt x) = -1 := by
  unfold collarSpacetime
  rw [spacetime_timeAt, spacetime_g]
  exact g_time_time _ _ x.property

end SingularityLab.Geometry.RadialWarp
