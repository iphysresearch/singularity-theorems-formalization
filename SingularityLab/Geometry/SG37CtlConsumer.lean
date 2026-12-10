import SingularityLab.Geometry.SG37Main
import SingularityLab.Geometry.SG37Ctl

/-!
# SG-37 consumers: the curved plane-wave control obtained **through** the general criterion G26

* `pwChordViaCriterion`: the hypotheses of G26 (`chordUniformCriterion`) are checked on the actual
  `C²` plane wave `Spw` (`b = 2`): null base chord, vanishing first order, second order
  `−2(1/4 + (1 − t/2)²) < 0`, start pairing `−1/2 < 0`; G26 then yields an actual chord surface
  connection.  (The direct control `pwChordWitness` proves the stronger "every `δ`" statement without
  the general theorem; the audit checks that the consumer reaches neither `pwChordWitness` nor
  `future_chordSlice_PW` nor `energy_PW`.)
* `nuF_not_jointC2`: the abstract N4 function is not jointly `C²` at `(0,0)` — derived from G23
  and `noUniformRemainder`: the joint-regularity hypothesis of G23 is load-bearing.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG37Spec

open ContinuousLinearMap Filter Topology Set
open SG31Spec SG32Spec SG33Spec SG34Spec SG35Spec SG36Spec PlaneWave
open Minkowski (E4 ev)

/-- **Consumer through G26.** -/
theorem pwChordViaCriterion : PWChordViaCriterion := by
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  have hnull : ∀ t ∈ Icc (0 : ℝ) 2, chordDensity SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 0 t = 0 :=
    fun t _ => by rw [chordDensity_PW h2]; ring
  have hfirst : ∀ t ∈ Icc (0 : ℝ) 2,
      deriv (fun s => chordDensity SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 s t) 0 = 0 :=
    fun t _ => by rw [chordDensity_fun_PW h2, deriv_sq_mul_zero]
  have hsecond : ∀ t ∈ Icc (0 : ℝ) 2,
      deriv (deriv (fun s => chordDensity SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 s t)) 0 =
        -2 * (1 / 4 + (1 - t / 2) ^ 2) :=
    fun t _ => by rw [chordDensity_fun_PW h2, deriv2_sq_mul]; ring
  have hpair : chordTimePair SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 0 0 = -1 / 2 := by
    rw [chordTimePair_PW h2]; ring
  refine ⟨hnull, hfirst, hsecond, hpair, ?_⟩
  refine chordUniformCriterion SG23Spec.Spw 2 sigPW ellPW 0 (uStd 0) 2 two_pos nullNormal_PW
    (chartAt_source_E4 _ _) (fun t _ => chartAt_target_E4 _ _) hnull hfirst (fun t ht => ?_)
    (by rw [hpair]; norm_num)
  rw [hsecond t ht]
  have : 0 ≤ (1 - t / 2) ^ 2 := sq_nonneg _
  linarith

/-- **N4 consequence through G23**: the abstract function `nuF` is not jointly `C²` at `(0,0)`. -/
theorem nuF_not_jointC2 : ¬ ContDiffAt ℝ 2 (fun p : ℝ × ℝ => nuF p.1 p.2) (0, 0) := by
  intro h00
  obtain ⟨hz, hd1, hd2, hno⟩ := noUniformRemainder
  apply hno
  refine uniformSecondOrderSign nuF 1 zero_le_one (fun t ht => ?_) hz hd1 hd2
  by_cases ht0 : t = 0
  · rw [ht0]; exact h00
  · have hpoly : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => p.1 ^ 2 * (p.1 ^ 2 - p.2)) (0, t) := by
      fun_prop
    refine hpoly.congr_of_eventuallyEq ?_
    have hopen : ∀ᶠ p in 𝓝 ((0 : ℝ), t), p.2 ≠ 0 :=
      continuous_snd.continuousAt.eventually_ne ht0
    filter_upwards [hopen] with p hp
    simp [nuF, hp]

end SG37Spec

end SingularityLab.Geometry
