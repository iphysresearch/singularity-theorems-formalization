import Mathlib

/-!
# SG-02 closeout 3a: the composition (Nemytskii) operator on `C(K, G)`

For a compact space `K`, a finite-dimensional `G` and `g : G → H` smooth on an open `W ⊆ G`, the
operator `nem g : α ↦ g ∘ α` on `C(K, G)` is `C^∞` at every `α` with `α(K) ⊆ W`, with derivative
`h ↦ (τ ↦ Dg(α τ)(h τ))` (`hasFDerivAt_nem`, `contDiffAt_nem`).  This is the analytic input for
the smooth dependence of ODE solutions on parameters and initial data (`FlowSmooth`).
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Analysis

open Set Filter Topology ContinuousLinearMap

universe u

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

section App

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

/-- Pointwise application `C(K, G →L H) × C(K, G) → C(K, H)` as a continuous bilinear map. -/
noncomputable def appL : C(K, G →L[ℝ] H) →L[ℝ] C(K, G) →L[ℝ] C(K, H) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (Φ : C(K, G →L[ℝ] H)) (α : C(K, G)) =>
        (⟨fun τ => Φ τ (α τ), Φ.continuous.clm_apply α.continuous⟩ : C(K, H)))
      (fun Φ₁ Φ₂ α => by ext τ; simp) (fun c Φ α => by ext τ; simp)
      (fun Φ α₁ α₂ => by ext τ; simp) (fun c Φ α => by ext τ; simp))
    1 fun Φ α => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun τ => ?_
      simp only [LinearMap.mk₂_apply, ContinuousMap.coe_mk]
      exact (le_opNorm _ _).trans (mul_le_mul (ContinuousMap.norm_coe_le_norm Φ τ)
        (ContinuousMap.norm_coe_le_norm α τ) (norm_nonneg _) (norm_nonneg Φ))

@[simp] theorem appL_apply (Φ : C(K, G →L[ℝ] H)) (α : C(K, G)) (τ : K) :
    appL Φ α τ = Φ τ (α τ) := rfl

end App

section Nem

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

/-- The composition operator `α ↦ g ∘ α` (junk value `0` when `g ∘ α` is not continuous). -/
noncomputable def nem (g : G → H) (α : C(K, G)) : C(K, H) := by
  classical exact if h : Continuous (fun τ => g (α τ)) then ⟨fun τ => g (α τ), h⟩ else 0

theorem nem_apply {g : G → H} {α : C(K, G)} (h : Continuous fun τ => g (α τ)) (τ : K) :
    nem g α τ = g (α τ) := by
  simp [nem, h]

theorem continuous_comp_of_mapsTo {g : G → H} {W : Set G} (hg : ContinuousOn g W) {α : C(K, G)}
    (hα : ∀ τ, α τ ∈ W) : Continuous fun τ => g (α τ) :=
  hg.comp_continuous α.continuous hα

theorem isOpen_mapsTo {W : Set G} (hW : IsOpen W) : IsOpen {α : C(K, G) | ∀ τ, α τ ∈ W} := by
  have := ContinuousMap.isOpen_setOfPred_mapsTo (X := K) isCompact_univ hW
  convert this using 1
  ext α; simp [MapsTo]

variable [FiniteDimensional ℝ G]

/-- **Derivative of the composition operator.** -/
theorem hasFDerivAt_nem {g : G → H} {W : Set G} (hW : IsOpen W) (hg : ContDiffOn ℝ 1 g W)
    {β : C(K, G)} (hβ : ∀ τ, β τ ∈ W) :
    HasFDerivAt (nem g) (appL (nem (fderiv ℝ g) β)) β := by
  have hDg : ContinuousOn (fderiv ℝ g) W := hg.continuousOn_fderiv_of_isOpen hW le_rfl
  have hgd : ∀ z ∈ W, DifferentiableAt ℝ g z := fun z hz =>
    (hg.differentiableOn one_ne_zero z hz).differentiableAt (hW.mem_nhds hz)
  have hrange : IsCompact (range β) := isCompact_range β.continuous
  obtain ⟨r, hr, hrW⟩ := hrange.exists_cthickening_subset_open hW
    (by rintro _ ⟨τ, rfl⟩; exact hβ τ)
  have hK₁ : IsCompact (Metric.cthickening r (range β)) := hrange.cthickening
  have huc := hK₁.uniformContinuousOn_of_continuous (hDg.mono hrW)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.1 huc c hc
  have hball : Metric.ball (0 : C(K, G)) (min r δ) ∈ 𝓝 0 := Metric.ball_mem_nhds _ (lt_min hr hδ)
  filter_upwards [hball] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hmem : ∀ τ, ∀ z ∈ Metric.closedBall (β τ) ‖h‖, z ∈ Metric.cthickening r (range β) :=
    fun τ z hz => Metric.mem_cthickening_of_dist_le z (β τ) r _ ⟨τ, rfl⟩
      ((Metric.mem_closedBall.1 hz).trans (hh.le.trans (min_le_left _ _)))
  have hβh : ∀ τ, (β + h) τ ∈ W := fun τ => hrW (hmem τ _ (by
    simpa [Metric.mem_closedBall, dist_eq_norm] using ContinuousMap.norm_coe_le_norm h τ))
  have hc1 := continuous_comp_of_mapsTo (hg.continuousOn) hβh
  have hc2 := continuous_comp_of_mapsTo (hg.continuousOn) hβ
  have hc3 := continuous_comp_of_mapsTo hDg hβ
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun τ => ?_
  simp only [ContinuousMap.sub_apply, nem_apply hc1, nem_apply hc2, appL_apply, nem_apply hc3,
    ContinuousMap.add_apply]
  -- mean value inequality for `z ↦ g z - Dg(β τ) z` on the ball of radius `‖h‖`
  set φ : G → H := fun z => g z - fderiv ℝ g (β τ) z
  have hφd : ∀ z ∈ Metric.closedBall (β τ) ‖h‖, DifferentiableAt ℝ φ z := fun z hz =>
    (hgd z (hrW (hmem τ z hz))).sub (fderiv ℝ g (β τ)).differentiableAt
  have hφb : ∀ z ∈ Metric.closedBall (β τ) ‖h‖, ‖fderiv ℝ φ z‖ ≤ c := fun z hz => by
    have : fderiv ℝ φ z = fderiv ℝ g z - fderiv ℝ g (β τ) := by
      simp only [φ]
      rw [fderiv_fun_sub (hgd z (hrW (hmem τ z hz))) (fderiv ℝ g (β τ)).differentiableAt,
        ContinuousLinearMap.fderiv]
    rw [this, ← dist_eq_norm]
    refine (hδc z (hmem τ z hz) (β τ) (hmem τ _ (Metric.mem_closedBall_self (norm_nonneg _)))
      ?_).le
    exact lt_of_le_of_lt (Metric.mem_closedBall.1 hz) (hh.trans_le (min_le_right _ _))
  have hhτ : β τ + h τ ∈ Metric.closedBall (β τ) ‖h‖ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using ContinuousMap.norm_coe_le_norm h τ
  have hmv := (convex_closedBall (β τ) ‖h‖).norm_image_sub_le_of_norm_fderiv_le hφd hφb
    (Metric.mem_closedBall_self (norm_nonneg _)) hhτ
  have : g (β τ + h τ) - g (β τ) - fderiv ℝ g (β τ) (h τ) = φ (β τ + h τ) - φ (β τ) := by
    simp only [φ, map_add]; abel
  rw [this]
  refine hmv.trans ?_
  simp only [add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm h τ) hc.le

end Nem

/-- **Smoothness of the composition operator** (all finite orders, hence `C^∞`). -/
theorem contDiffAt_nem {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {W : Set G} (hW : IsOpen W) :
    ∀ (n : ℕ) {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] {g : G → H},
      ContDiffOn ℝ (⊤ : ℕ∞) g W → ∀ {β : C(K, G)}, (∀ τ, β τ ∈ W) → ContDiffAt ℝ n (nem g) β := by
  intro n
  induction n with
  | zero =>
    intro H _ _ g hg β hβ
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨_, (isOpen_mapsTo hW).mem_nhds hβ, fun α hα =>
      (hasFDerivAt_nem hW (hg.of_le (by exact_mod_cast le_top)) hα).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    intro H _ _ g hg β hβ
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun α => appL (nem (fderiv ℝ g) α), ⟨_, (isOpen_mapsTo hW).mem_nhds hβ,
      fun α hα => hasFDerivAt_nem hW (hg.of_le (by exact_mod_cast le_top)) hα⟩, ?_⟩
    have hD : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ g) W := hg.fderiv_of_isOpen hW (by simp)
    exact appL.contDiff.contDiffAt.comp β (ih hD hβ)

theorem contDiffAt_nem_top {G H : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] {W : Set G}
    (hW : IsOpen W) {g : G → H} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g W) {β : C(K, G)} (hβ : ∀ τ, β τ ∈ W) :
    ContDiffAt ℝ (⊤ : ℕ∞) (nem g) β :=
  contDiffAt_infty.2 fun n => contDiffAt_nem hW n hg hβ

end SingularityLab.Analysis
