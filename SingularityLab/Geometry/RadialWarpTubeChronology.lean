import SingularityLab.Geometry.RadialWarpTubeSpacetime
import SingularityLab.Geometry.RadialWarpChronology

/-! Chronology of the same full-domain Tube spacetime.
The actual cosmic clock strictly increases on every piece of the project's
finite causal curve class; no causal-core or global hyperbolicity hypothesis. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.Tube
open Set
open Minkowski (E4)

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hp : ∀ t, 0 < a t)
variable {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
  (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
  (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j))

theorem timeClock_lt_of_piece
    {σ : ℝ → OpenMetric.Carrier (metric a ha hp Q L hQ hL)} {l r : ℝ}
    (h : LorentzSpacetime.IsPiece (spacetime ha hp hQ hL).CCone σ l r) :
    timeClock (σ l) < timeClock (σ r) := by
  have hd : ∀ t ∈ Icc l r,
      HasDerivAt (fun u => (σ u : E4)) (deriv (fun u => (σ u : E4)) t) t := by
    intro t ht
    have h1 := (h.c1 t ht).2
    have hcoord : (fun u => chartAt E4 (σ t) (σ u)) = fun u => (σ u : E4) := by
      funext u
      exact OpenMetric.chartAt_apply _ _ _
    rw [hcoord] at h1
    exact (h1.differentiableAt (by norm_num)).hasDerivAt
  have hposclock : ∀ t ∈ Icc l r,
      0 < radialU (σ t : E4) (deriv (fun u => (σ u : E4)) t) := by
    intro t ht
    have hc := h.cone t ht
    have hf := (spacetime_future_iff ha hp hQ hL (σ t) hc.1 hc.2.1).mp hc.2.2
    exact hf
  have hdc : ∀ t ∈ Icc l r,
      HasDerivAt (fun u => timeClock (σ u))
        (radialU (σ t : E4) (deriv (fun u => (σ u : E4)) t)) t :=
    fun t ht => cosmicTime_hasDerivAt_comp (hd t ht) (σ t).property
  have hm : StrictMonoOn (fun u => timeClock (σ u)) (Icc l r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc l r)
      (fun t ht => (hdc t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    rw [(hdc t ht').deriv]
    exact hposclock t ht'
  exact hm (left_mem_Icc.mpr h.lt.le) (right_mem_Icc.mpr h.lt.le) h.lt

theorem timeClock_lt_of_causalCurve
    (c : ℝ → OpenMetric.Carrier (metric a ha hp Q L hQ hL)) (l r : ℝ)
    (h : (spacetime ha hp hQ hL).IsCausalCurve c l r) : timeClock (c l) < timeClock (c r) := by
  induction h with
  | piece σ hσ heq =>
    rw [heq (left_mem_Icc.mpr hσ.lt.le), heq (right_mem_Icc.mpr hσ.lt.le)]
    exact timeClock_lt_of_piece ha hp hQ hL hσ
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem spacetime_chron_time_lt
    {x y : OpenMetric.Carrier (metric a ha hp Q L hQ hL)}
    (h : (spacetime ha hp hQ hL).Chron x y) : timeClock x < timeClock y := by
  obtain ⟨c, l, r, hc, hcl, hcr⟩ := h
  have ht := timeClock_lt_of_causalCurve ha hp hQ hL c l r hc.causal
  rwa [hcl, hcr] at ht

theorem spacetime_isChronological : (spacetime ha hp hQ hL).IsChronological := by
  intro x hx
  exact lt_irrefl (timeClock x) (spacetime_chron_time_lt ha hp hQ hL hx)

end SingularityLab.Geometry.RadialWarp.Tube
