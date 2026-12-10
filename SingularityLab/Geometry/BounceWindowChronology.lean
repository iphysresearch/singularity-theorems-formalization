import SingularityLab.Geometry.BounceWindowSpacetime

/-!
# Chronology from the actual global time coordinate

The frozen curve class is the actual finite PW concatenation of C¹ pieces.
Derivative positivity is proved on each actual future causal piece and then passed through
the original PW constructors, preserving corners and arbitrary finite piece counts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry.BounceWindow

open Set
open Minkowski (E4)

def timeClock (x : Window) : ℝ := (x : E4) 0

theorem timeClock_lt_of_piece {σ : ℝ → Window} {a b : ℝ}
    (h : LorentzSpacetime.IsPiece spacetime.CCone σ a b) :
    timeClock (σ a) < timeClock (σ b) := by
  have hd : ∀ t ∈ Icc a b,
      HasDerivAt (fun u => (σ u : E4)) (deriv (fun u => (σ u : E4)) t) t := by
    intro t ht
    have h1 := (h.c1 t ht).2
    have hcoord : (fun u => chartAt E4 (σ t) (σ u)) = fun u => (σ u : E4) := by
      funext u
      exact windowChartAt_apply _ _
    rw [hcoord] at h1
    exact (h1.differentiableAt (by norm_num)).hasDerivAt
  have hpos : ∀ t ∈ Icc a b, 0 < deriv (fun u => (σ u : E4)) t 0 := by
    intro t ht
    have hf := (spacetime_isFutureVec_iff (σ t) (vel σ t)).mp (h.cone t ht).2.2
    rwa [spacetime_vel] at hf
  have hdc : ∀ t ∈ Icc a b,
      HasDerivAt (fun u => (σ u : E4) 0) (deriv (fun u => (σ u : E4)) t 0) t :=
    fun t ht => hasDerivAt_pi.1 (hd t ht) 0
  have hmono : StrictMonoOn (fun u => (σ u : E4) 0) (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b)
      (fun t ht => (hdc t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    rw [(hdc t ht').deriv]
    exact hpos t ht'
  exact hmono (left_mem_Icc.mpr h.lt.le) (right_mem_Icc.mpr h.lt.le) h.lt

/-- Global time increases on the full original finite piecewise-C¹ causal curve class. -/
theorem timeClock_lt_of_causalCurve (c : ℝ → Window) (a b : ℝ)
    (h : spacetime.IsCausalCurve c a b) : timeClock (c a) < timeClock (c b) := by
  induction h with
  | piece σ hσ heq =>
    rw [heq (left_mem_Icc.mpr hσ.lt.le), heq (right_mem_Icc.mpr hσ.lt.le)]
    exact timeClock_lt_of_piece hσ
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem spacetime_chron_time_lt {x y : Window} (h : spacetime.Chron x y) :
    timeClock x < timeClock y := by
  obtain ⟨c, a, b, hc, hca, hcb⟩ := h
  have ht := timeClock_lt_of_causalCurve c a b hc.causal
  rwa [hca, hcb] at ht

/-- Actual chronology on this same spacetime; no textbook causal theorem is an input. -/
theorem spacetime_isChronological : spacetime.IsChronological := by
  intro x hx
  exact lt_irrefl (timeClock x) (spacetime_chron_time_lt hx)

end SingularityLab.Geometry.BounceWindow
