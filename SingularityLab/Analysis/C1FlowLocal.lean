import SingularityLab.Analysis.C1FlowGronwall
import SingularityLab.Analysis.LinearODE

/-!
# SG-21 B (analysis): local flow of a `C¹` vector field with a common ball and common interval

For an arbitrary `C¹` field `f` on an open `W` of a finite-dimensional real normed space and any
`x₀ ∈ W`, `t₀ : ℝ`, `exists_local_setup` gives radii `r < R` with `closedBall x₀ R ⊆ W`, a bound
`C` for `‖Df‖` on `closedBall x₀ R`, a time `T > 0` and a local flow `α` from **every** initial
point of `closedBall x₀ r` on the **common** interval `[t₀−T, t₀+T]`, with values in
`closedBall x₀ R` and Lipschitz dependence on the initial point (uniform in time).

The flow is Mathlib's Picard–Lindelöf construction (`ODE.FunSpace`, Banach fixed point); the only
addition to Mathlib's `exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith` is that
the values stay in the closed ball (`FunSpace.compProj_mem_closedBall`), which the later
first-variation estimates need.  No metric/geometry object is involved.
-/

namespace SingularityLab.Analysis

open Set Metric Filter Topology Function intervalIntegral MeasureTheory
open scoped NNReal

section PL

open ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E} {tmin tmax : ℝ} {t₀ : Icc tmin tmax} {x₀ : E} {a r L K : ℝ≥0}

/-- Mathlib's local flow, recording also that the values stay in `closedBall x₀ a`. -/
theorem exists_flow_mem_closedBall (hf : IsPicardLindelof f t₀ x₀ a r L K) :
    ∃ α : E → ℝ → E, (∀ x ∈ closedBall x₀ r, α x t₀ = x ∧
      ∀ t ∈ Icc tmin tmax, HasDerivWithinAt (α x) (f t (α x t)) (Icc tmin tmax) t ∧
        α x t ∈ closedBall x₀ a) ∧
      ∃ L' : ℝ≥0, ∀ t ∈ Icc tmin tmax, LipschitzOnWith L' (α · t) (closedBall x₀ r) := by
  classical
  have (x) (hx : x ∈ closedBall x₀ r) := FunSpace.exists_isFixedPt_next hf hx
  choose α hα using this
  set α' := fun (x : E) ↦ if hx : x ∈ closedBall x₀ r then
    α x hx |>.compProj else 0 with hα'
  refine ⟨α', fun x hx ↦ ⟨?_, fun t ht ↦ ⟨?_, ?_⟩⟩, ?_⟩
  · rw [hα']
    beta_reduce
    rw [dif_pos hx, FunSpace.compProj_val, ← hα, FunSpace.next_apply₀]
  · rw [hα']
    beta_reduce
    rw [dif_pos hx, FunSpace.compProj_apply]
    apply hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
      (α x hx |>.continuous_compProj.continuousOn)
      (fun _ ht' ↦ α x hx |>.compProj_mem_closedBall hf.mul_max_le)
      x ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [FunSpace.compProj_of_mem ht', FunSpace.next_apply]
  · rw [hα']
    beta_reduce
    rw [dif_pos hx]
    exact (α x hx).compProj_mem_closedBall hf.mul_max_le
  · obtain ⟨L', h⟩ := FunSpace.exists_forall_closedBall_funSpace_dist_le_mul hf
    refine ⟨L', fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    simp_rw [hα']
    rw [dif_pos hx, dif_pos hy, FunSpace.compProj_apply, FunSpace.compProj_apply,
      ← FunSpace.toContinuousMap_apply_eq_apply, ← FunSpace.toContinuousMap_apply_eq_apply]
    have : Nonempty (Icc tmin tmax) := ⟨t₀⟩
    apply ContinuousMap.dist_le_iff_of_nonempty.mp
    exact h x y hx hy (α x hx) (α y hy) (hα x hx) (hα y hy)

end PL

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Common local flow** of a `C¹` field: common ball `closedBall x₀ r` of initial points, common
interval `[t₀−T, t₀+T]`, values in `closedBall x₀ R ⊆ W`, `‖Df‖ ≤ C` there, Lipschitz dependence
on the initial point. -/
theorem exists_local_setup {f : F → F} {W : Set F} (hW : IsOpen W) (hf : ContDiffOn ℝ 1 f W)
    {x₀ : F} (hx₀ : x₀ ∈ W) (t₀ : ℝ) :
    ∃ R > (0 : ℝ), ∃ r > (0 : ℝ), ∃ T > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      closedBall x₀ R ⊆ W ∧ r < R ∧ (∀ y ∈ closedBall x₀ R, ‖fderiv ℝ f y‖ ≤ C) ∧
      ∃ α : F → ℝ → F, (∀ x ∈ closedBall x₀ r, α x t₀ = x ∧
        ∀ t ∈ Icc (t₀ - T) (t₀ + T),
          HasDerivWithinAt (α x) (f (α x t)) (Icc (t₀ - T) (t₀ + T)) t ∧
            α x t ∈ closedBall x₀ R) ∧
        ∃ L' : ℝ≥0, ∀ t ∈ Icc (t₀ - T) (t₀ + T), LipschitzOnWith L' (α · t) (closedBall x₀ r) := by
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW x₀ hx₀
  set R := ε / 2 with hRdef
  have hR : 0 < R := by positivity
  have hRW : closedBall x₀ R ⊆ W := (closedBall_subset_ball (by linarith)).trans hεW
  have hcpt : IsCompact (closedBall x₀ R) := isCompact_closedBall x₀ R
  have hDf : ContinuousOn (fderiv ℝ f) W := hf.continuousOn_fderiv_of_isOpen hW le_rfl
  obtain ⟨C₀, hC₀⟩ := hcpt.exists_bound_of_continuousOn (hDf.mono hRW)
  obtain ⟨L₀, hL₀⟩ := hcpt.exists_bound_of_continuousOn (hf.continuousOn.mono hRW)
  set C := max C₀ 0
  set L := max L₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hL : 0 ≤ L := le_max_right _ _
  have hCb : ∀ y ∈ closedBall x₀ R, ‖fderiv ℝ f y‖ ≤ C := fun y hy =>
    (hC₀ y hy).trans (le_max_left _ _)
  have hLb : ∀ y ∈ closedBall x₀ R, ‖f y‖ ≤ L := fun y hy => (hL₀ y hy).trans (le_max_left _ _)
  have hlip : LipschitzOnWith (Real.toNNReal C) f (closedBall x₀ R) := by
    refine (convex_closedBall x₀ R).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fderiv ℝ f) (fun y hy => ?_) (fun y hy => ?_)
    · exact ((hf.differentiableOn one_ne_zero y (hRW hy)).differentiableAt
        (hW.mem_nhds (hRW hy))).hasFDerivAt.hasFDerivWithinAt
    · rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hC]
      exact hCb y hy
  set T := R / (2 * (L + 1)) with hTdef
  have hT : 0 < T := by positivity
  have hLT : L * T ≤ R - R / 2 := by
    rw [hTdef]
    have h1 : L / (L + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    calc L * (R / (2 * (L + 1))) = L / (L + 1) * (R / 2) := by field_simp
      _ ≤ 1 * (R / 2) := by gcongr
      _ = R - R / 2 := by ring
  have hPL : IsPicardLindelof (fun _ => f) (tmin := t₀ - T) (tmax := t₀ + T)
      ⟨t₀, by constructor <;> linarith⟩ x₀ ⟨R, hR.le⟩ ⟨R / 2, by positivity⟩ ⟨L, hL⟩
      (Real.toNNReal C) := by
    apply IsPicardLindelof.of_time_independent
    · intro y hy; exact hLb y hy
    · exact hlip
    · have : max (t₀ + T - t₀) (t₀ - (t₀ - T)) = T := by
        rw [show t₀ + T - t₀ = T by ring, show t₀ - (t₀ - T) = T by ring, max_self]
      rw [this]; exact hLT
  obtain ⟨α, hα, L', hL'⟩ := exists_flow_mem_closedBall hPL
  refine ⟨R, hR, R / 2, by positivity, T, hT, C, hC, hRW, by linarith, hCb, α,
    fun x hx => ?_, L', hL'⟩
  obtain ⟨h0, ht⟩ := hα x hx
  exact ⟨h0, ht⟩

end SingularityLab.Analysis
