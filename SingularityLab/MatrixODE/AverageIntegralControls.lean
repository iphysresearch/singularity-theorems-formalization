import SingularityLab.MatrixODE.AverageIntegral
import SingularityLab.MatrixODE.AverageControls

/-!
# SG-16 D (scalar layer): the three-pulse profile `q₃`

`plateau3 t = plateau (t+5) − plateau t + plateau (t−5)` (`q₃` of the contract).  This file only
holds the transparent definition and the basic algebraic facts used by the space-time controls; the
definitions contain no average condition and no integral inequality.
-/

namespace SingularityLab.MatrixODE

open MeasureTheory

/-- `q₃(t) = plateau(t+5) − plateau(t) + plateau(t−5)`. -/
noncomputable def plateau3 (t : ℝ) : ℝ := plateau (t + 5) - plateau t + plateau (t - 5)

/-- Smoothness of `q₃` (needed only to build the actual plane wave `PlaneWave.spacetime q₃ _`). -/
theorem contDiff_plateau3 : ContDiff ℝ (⊤ : ℕ∞) plateau3 := by
  unfold plateau3
  exact (contDiff_plateau_smooth.comp (contDiff_id.add contDiff_const)).sub contDiff_plateau_smooth
    |>.add (contDiff_plateau_smooth.comp (contDiff_id.sub contDiff_const))

theorem plateau3_zero : plateau3 0 = -1 := by
  unfold plateau3
  simp only [zero_add, zero_sub]
  rw [plateau_eq_zero (u := 5) (by norm_num), plateau_eq_one (u := 0) (by norm_num),
    plateau_eq_zero (u := -5) (by rw [abs_neg]; norm_num)]
  norm_num

/-- Optional zero-total control `q₀(t) = plateau(t) − plateau(t−5)` (contract §4.C). -/
noncomputable def plateauDiff (t : ℝ) : ℝ := plateau t - plateau (t - 5)

end SingularityLab.MatrixODE
