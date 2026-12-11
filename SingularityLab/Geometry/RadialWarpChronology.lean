import SingularityLab.Geometry.RadialWarpCurves

/-! Chronology of the same radial background, from the actual derivative of
log(radiusSquare)/2 on every piece of the frozen finite causal curve class. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set
open Minkowski (E4)

noncomputable def timeClock (x : Carrier) : ℝ := cosmicTime (x : E4)

theorem cosmicTime_hasDerivAt_comp {γ : ℝ → E4} {t : ℝ} {V : E4}
    (hγ : HasDerivAt γ V t) (ht : γ t ∈ domain) :
    HasDerivAt (fun s => cosmicTime (γ s)) (radialU (γ t) V) t := by
  have hd : DifferentiableAt ℝ cosmicTime (γ t) :=
    (cosmicTime_contDiffOn.contDiffAt (isOpen_domain.mem_nhds ht)).differentiableAt (by simp)
  have h := hd.hasFDerivAt.comp_hasDerivAt t hγ
  rw [fderiv_cosmicTime ht V] at h
  convert h using 1 <;> first | rfl | simp

theorem spacetime_isFutureVec_iff (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) (x : Carrier) (V : E4) :
    (spacetime a ha hpos).IsFutureVec x V ↔ 0 < radialU (x : E4) V := by
  unfold LorentzSpacetime.IsFutureVec
  rw [spacetime_g, spacetime_timeAt]
  change g a (x : E4) (timeVector (x : E4)) V < 0 ↔ _
  rw [g_radial_left a _ x.property]
  exact neg_lt_zero

variable (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t)

theorem timeClock_lt_of_piece {σ : ℝ → Carrier} {l r : ℝ}
    (h : LorentzSpacetime.IsPiece (spacetime a ha hpos).CCone σ l r) :
    timeClock (σ l) < timeClock (σ r) := by
  have hd : ∀ t ∈ Icc l r,
      HasDerivAt (fun u => (σ u : E4)) (deriv (fun u => (σ u : E4)) t) t := by
    intro t ht
    have h1 := (h.c1 t ht).2
    have hcoord : (fun u => chartAt E4 (σ t) (σ u)) = fun u => (σ u : E4) := by
      funext u
      exact chartAt_apply _ _
    rw [hcoord] at h1
    exact (h1.differentiableAt (by norm_num)).hasDerivAt
  have hposclock : ∀ t ∈ Icc l r, 0 < radialU (σ t : E4) (deriv (fun u => (σ u : E4)) t) := by
    intro t ht
    have hf := (spacetime_isFutureVec_iff a ha hpos (σ t) (vel (E := E4) σ t)).mp (h.cone t ht).2.2
    rwa [spacetime_vel] at hf
  have hdc : ∀ t ∈ Icc l r,
      HasDerivAt (fun u => timeClock (σ u)) (radialU (σ t : E4) (deriv (fun u => (σ u : E4)) t)) t :=
    fun t ht => cosmicTime_hasDerivAt_comp (hd t ht) (σ t).property
  have hm : StrictMonoOn (fun u => timeClock (σ u)) (Icc l r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc l r)
      (fun t ht => (hdc t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    rw [(hdc t ht').deriv]
    exact hposclock t ht'
  exact hm (left_mem_Icc.mpr h.lt.le) (right_mem_Icc.mpr h.lt.le) h.lt

theorem timeClock_lt_of_causalCurve (c : ℝ → Carrier) (l r : ℝ)
    (h : (spacetime a ha hpos).IsCausalCurve c l r) : timeClock (c l) < timeClock (c r) := by
  induction h with
  | piece σ hσ heq =>
    rw [heq (left_mem_Icc.mpr hσ.lt.le), heq (right_mem_Icc.mpr hσ.lt.le)]
    exact timeClock_lt_of_piece a ha hpos hσ
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem spacetime_chron_time_lt {x y : Carrier} (h : (spacetime a ha hpos).Chron x y) :
    timeClock x < timeClock y := by
  obtain ⟨c, l, r, hc, hcl, hcr⟩ := h
  have ht := timeClock_lt_of_causalCurve a ha hpos c l r hc.causal
  rwa [hcl, hcr] at ht

theorem spacetime_isChronological : (spacetime a ha hpos).IsChronological := by
  intro x hx
  exact lt_irrefl (timeClock x) (spacetime_chron_time_lt a ha hpos hx)

end SingularityLab.Geometry.RadialWarp
