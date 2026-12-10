import SingularityLab.Geometry.C2TwoChartFlowVel

/-!
# SG-21 M (controls): the two mandatory negative controls (§6.3)

On the same `TwoChart.S` (`eMinus` chart metric = the SG-17 strict metric):

* `negative_spray`: the **actual** spray `G` has velocity-time component `−a a′ = −3t|t| − 3t⁵`
  along `(t e₀, e₁)`; its derivative `−6|t| − 15t⁴` is not differentiable at `0`; `G` is `C¹` but
  **not `C²`** at `(0, e₁)`.  (No claim that the actual phase flow is not `C²`.)
* `negative_linear`: the linear candidate `L(s,t) = H⁻¹(t e₀ + s B(t) e₁)` has the right central
  curve and the right central first-order field `B e₁`, but its actual time-component geodesic
  residual in `eMinus` is `s² a′/a³ > 0` for `s ≠ 0`, `t > 0`; hence no slice `s ≠ 0` is an actual
  space-time geodesic on any parameter set meeting `(0,1)` (SG-19 chart reading of space-time
  geodesics).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set Manifold

local notation "e0" => (StrictC2.ev 0 : E4)
local notation "e1" => (StrictC2.ev 1 : E4)

/-! ### The actual spray is `C¹` but not `C²` -/

theorem abs_pow_four (t : ℝ) : |t| ^ 3 * |t| = t ^ 4 := by
  rw [show |t| ^ 3 * |t| = (|t| ^ 2) ^ 2 by ring, sq_abs]
  ring

theorem spray_time (t : ℝ) :
    ((S.metric eMinus eMinus_mem).geodesicField (t • e0, e1)).2 0 = -(3 * t * |t|) - 3 * t ^ 5 := by
  have hx : (t • e0) 0 = t := by simp [StrictC2.ev]
  rw [geodesicField_eMinus]
  dsimp only
  simp only [StrictC2.Gam, hx, ev11, Pi.neg_apply, Matrix.cons_val_zero, StrictC2.a, StrictC2.da]
  linear_combination (-3 * t) * abs_pow_four t

theorem hasDerivAt_spray_time (t : ℝ) :
    HasDerivAt (fun r : ℝ => ((S.metric eMinus eMinus_mem).geodesicField (r • e0, e1)).2 0)
      (-(6 * |t|) - 15 * t ^ 4) t := by
  have hf : (fun r : ℝ => ((S.metric eMinus eMinus_mem).geodesicField (r • e0, e1)).2 0) =
      fun r => -(3 * (r * |r|)) - 3 * r ^ 5 := funext fun r => by rw [spray_time]; ring
  rw [hf]
  have h := (((StrictC2.hasDerivAt_mulAbs t).const_mul 3).neg).sub ((hasDerivAt_pow 5 t).const_mul 3)
  refine h.congr_deriv ?_
  push_cast
  ring

theorem not_differentiableAt_sprayDeriv :
    ¬ DifferentiableAt ℝ (fun t : ℝ => -(6 * |t|) - 15 * t ^ 4) 0 := by
  intro hd
  apply not_differentiableAt_abs_zero
  have hp : DifferentiableAt ℝ (fun t : ℝ => 15 * t ^ 4) 0 := by fun_prop
  have h2 := (hd.neg.sub hp).div_const 6
  have heq : (abs : ℝ → ℝ) = fun t => (-(-(6 * |t|) - 15 * t ^ 4) - 15 * t ^ 4) / 6 := by
    funext t; ring
  rw [heq]
  exact h2

theorem zero_mem_eMinus_U : (0 : E4) ∈ (S.metric eMinus eMinus_mem).U := by
  rw [S.domain]; exact zero_mem_eMinus_target

/-- **§6.3 (1) negative control** (full statement). -/
theorem negative_spray :
    (∀ t : ℝ, ((S.metric eMinus eMinus_mem).geodesicField (t • StrictC2.ev 0, StrictC2.ev 1)).2 0 =
      -(3 * t * |t|) - 3 * t ^ 5) ∧
    (∀ t : ℝ, HasDerivAt
      (fun r : ℝ =>
        ((S.metric eMinus eMinus_mem).geodesicField (r • StrictC2.ev 0, StrictC2.ev 1)).2 0)
      (-(6 * |t|) - 15 * t ^ 4) t) ∧
    ¬ DifferentiableAt ℝ (fun t : ℝ => -(6 * |t|) - 15 * t ^ 4) 0 ∧
    ContDiffAt ℝ 1 (S.metric eMinus eMinus_mem).geodesicField (0, StrictC2.ev 1) ∧
    ¬ ContDiffAt ℝ 2 (S.metric eMinus eMinus_mem).geodesicField (0, StrictC2.ev 1) := by
  refine ⟨spray_time, hasDerivAt_spray_time, not_differentiableAt_sprayDeriv,
    (S.metric eMinus eMinus_mem).contDiffAt_geodesicField (q := (0, e1)) zero_mem_eMinus_U, ?_⟩
  intro h2
  set G := (S.metric eMinus eMinus_mem).geodesicField
  have h2' : ContDiffAt ℝ 2 G ((0 : ℝ) • e0, e1) := by rwa [zero_smul]
  have hline : ContDiffAt ℝ 2 (fun r : ℝ => (r • e0, e1)) 0 := by fun_prop
  have hc1 := h2'.comp (0 : ℝ) hline
  have hc2 := contDiffAt_snd.comp (0 : ℝ) hc1
  have hc3 := (contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt.comp (0 : ℝ) hc2
  have hcomp : ContDiffAt ℝ (1 + 1) (fun r : ℝ => (G (r • e0, e1)).2 0) 0 := by
    rw [one_add_one_eq_two]; exact hc3
  have hd1 : ContDiffAt ℝ 1 (deriv fun r : ℝ => (G (r • e0, e1)).2 0) 0 :=
    StrictC2.contDiffAt_deriv_of_succ (n := 1) hcomp
  have hderiv : (deriv fun r : ℝ => (G (r • e0, e1)).2 0) = fun t => -(6 * |t|) - 15 * t ^ 4 :=
    funext fun t => (hasDerivAt_spray_time t).deriv
  rw [hderiv] at hd1
  exact not_differentiableAt_sprayDeriv (hd1.differentiableAt one_ne_zero)

/-! ### The linear candidate is not a geodesic family -/

theorem famL_zero : famL 0 = gamma := by funext t; simp [famL, gamma]

theorem varField_famL (t : ℝ) :
    varField famL t = physField gamma (fun r => Bint r • StrictC2.ev 1) t := by
  have hc : HasDerivAt (fun s : ℝ => t • e0 + (s * Bint t) • e1) (Bint t • e1) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const (Bint t)).smul_const e1).const_add (t • e0)
    simpa using this
  show vel (fun s => H.symm (t • e0 + (s * Bint t) • e1)) 0 = _
  rw [vel_H_symm hc]
  simp [physField, gamma]

theorem eMinus_famL (s t : ℝ) : eMinus (famL s t) = t • e0 + (s * Bint t) • e1 := by
  simp only [famL, eMinus_apply, H_H_symm]

theorem hasDerivAt_famL_read (s τ : ℝ) :
    HasDerivAt (fun τ => eMinus (famL s τ)) (e0 + (s * (StrictC2.a τ ^ 2)⁻¹) • e1) τ := by
  have h := ((hasDerivAt_id τ).smul_const e0).add
    (((hasDerivAt_Bint τ).const_mul s).smul_const e1)
  have hf : (fun τ => eMinus (famL s τ)) = fun τ => τ • e0 + (s * Bint τ) • e1 :=
    funext fun τ => eMinus_famL s τ
  rw [hf]
  exact h.congr_deriv (by simp)

theorem residual (s t : ℝ) :
    (deriv (deriv (fun τ => eMinus (famL s τ))) t +
      (S.metric eMinus eMinus_mem).Γ (eMinus (famL s t)) (deriv (fun τ => eMinus (famL s τ)) t)
        (deriv (fun τ => eMinus (famL s τ)) t)) 0 =
      s ^ 2 * StrictC2.da t / StrictC2.a t ^ 3 := by
  have hd : deriv (fun τ => eMinus (famL s τ)) = fun τ => e0 + (s * (StrictC2.a τ ^ 2)⁻¹) • e1 :=
    funext fun τ => (hasDerivAt_famL_read s τ).deriv
  have hdd : HasDerivAt (fun τ => e0 + (s * (StrictC2.a τ ^ 2)⁻¹) • e1)
      ((s * (-(2 * StrictC2.da t) / StrictC2.a t ^ 3)) • e1) t := by
    simpa using (((hasDerivAt_aInvSq t).const_mul s).smul_const e1).const_add e0
  have hx : (eMinus (famL s t)) 0 = t := by rw [eMinus_famL]; simp [StrictC2.ev]
  rw [hd, hdd.deriv, Γ_eMinus, StrictC2.Γ_eq]
  have ha := (StrictC2.a_pos t).ne'
  simp only [Pi.add_apply, StrictC2.Gam, hx, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
  simp [StrictC2.ev]
  field_simp

theorem residual_pos {s t : ℝ} (hs : s ≠ 0) (ht : 0 < t) :
    0 < s ^ 2 * StrictC2.da t / StrictC2.a t ^ 3 := by
  have hs2 : 0 < s ^ 2 := lt_of_le_of_ne (sq_nonneg s) (Ne.symm (pow_ne_zero 2 hs))
  have hda : 0 < StrictC2.da t := by
    simp only [StrictC2.da]
    have := abs_pos.2 ht.ne'
    positivity
  exact div_pos (mul_pos hs2 hda) (pow_pos (StrictC2.a_pos t) 3)

theorem famL_not_geodesic {s : ℝ} (hs : s ≠ 0) {J : Set ℝ} (hJ : (J ∩ Ioo 0 1).Nonempty) :
    ¬ S.IsSpacetimeGeodesic (famL s) J := by
  intro hg
  obtain ⟨t, htJ, ht0, ht1⟩ := hJ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hg.1 t htJ
  set ε' := min ε (1 - t)
  have hε' : 0 < ε' := lt_min hε (by linarith)
  have hsub : Ioo (t - ε') (t + ε') ⊆ J := fun r hr => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2, min_le_left ε (1 - t)])
  have hse : ∀ r ∈ Ioo (t - ε') (t + ε'), famL s r ∈ eMinus.source := fun r hr => by
    show (H (famL s r)) 0 < 1
    simp only [famL, H_H_symm]
    simp [StrictC2.ev]
    linarith [hr.2, min_le_right ε (1 - t)]
  have hgeo := hg.chart_Ioo S eMinus_mem hε' hsub hse
  have hd := hgeo.hasDerivAt_deriv t ⟨by linarith, by linarith⟩
  have key := residual s t
  rw [hd.deriv, neg_add_cancel] at key
  have hpos := residual_pos hs ht0
  simp at key
  linarith

/-- **§6.3 (2) negative control** (full statement). -/
theorem negative_linear :
    famL 0 = gamma ∧
    (∀ t : ℝ, varField famL t = physField gamma (fun r => Bint r • StrictC2.ev 1) t) ∧
    (∀ s t : ℝ, t < 1 → eMinus (famL s t) = t • StrictC2.ev 0 + (s * Bint t) • StrictC2.ev 1) ∧
    (∀ s t : ℝ, t < 1 →
      (deriv (deriv (fun τ => eMinus (famL s τ))) t +
        (S.metric eMinus eMinus_mem).Γ (eMinus (famL s t)) (deriv (fun τ => eMinus (famL s τ)) t)
          (deriv (fun τ => eMinus (famL s τ)) t)) 0 =
        s ^ 2 * StrictC2.da t / StrictC2.a t ^ 3) ∧
    (∀ s t : ℝ, s ≠ 0 → 0 < t → 0 < s ^ 2 * StrictC2.da t / StrictC2.a t ^ 3) ∧
    (∀ s : ℝ, s ≠ 0 → ∀ J : Set ℝ, (J ∩ Ioo 0 1).Nonempty → ¬ S.IsSpacetimeGeodesic (famL s) J) :=
  ⟨famL_zero, varField_famL, fun s t _ => eMinus_famL s t, fun s t _ => residual s t,
    fun _ _ hs ht => residual_pos hs ht, fun _ hs _ hJ => famL_not_geodesic hs hJ⟩

end TwoChart

end SingularityLab.Geometry
