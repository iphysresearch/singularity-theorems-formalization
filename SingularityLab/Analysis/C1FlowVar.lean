import SingularityLab.Analysis.C1FlowLocal

/-!
# SG-21 C (analysis): first variation of a local flow — the actual Fréchet derivative in the data

Setting: `f` is `C¹` on an open `W` of a finite-dimensional real normed space `F`.  On the common
box of `exists_local_setup` (`closedBall x₀ r` of initial points, `[t₀−T, t₀+T]`), let
`Y x : ℝ → (F →L F)` solve the linear equation `Y′ = Df(α x t) ∘ Y`, `Y(t₀) = Id` along the
**actual** solution `α x` (continuous coefficients; `LinearODE.exists_linearODE_Icc`).

* `LocalFlowData` bundles the setup (it is an internal hypothesis bundle of this analysis layer,
  never a target or a geometric input).
* `norm_Y_le`: `‖Y x t‖ ≤ e^{CT}`.
* `deriv_estimate`: `‖α y t − α x t − Y x t (y − x)‖ ≤ θ ‖y − x‖` for `‖y − x‖ < δ(θ)`,
  **uniformly in `t`** — Grönwall on the remainder, using only the uniform continuity of `Df` on
  the compact ball (`f ∈ C¹`; no `D²f`).
* `Y_estimate`: `‖Y y t − Y x t‖ ≤ θ` for `‖y − x‖ < δ(θ)`, uniformly in `t`.

These give (in `C1Flow`) that `Y x t` is the actual Fréchet derivative of `y ↦ α y t` at `x`.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Analysis

open Set Metric Filter Topology
open scoped NNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Internal hypothesis bundle: common local flow `α` and its linearization `Y` along `α`. -/
structure LocalFlowData (f : F → F) (W : Set F) (x₀ : F) (t₀ R r T C : ℝ) (α : F → ℝ → F)
    (L' : ℝ≥0) (Y : F → ℝ → F →L[ℝ] F) : Prop where
  isOpen : IsOpen W
  c1 : ContDiffOn ℝ 1 f W
  hR : 0 < R
  hr : 0 < r
  hT : 0 < T
  hC : 0 ≤ C
  hRW : closedBall x₀ R ⊆ W
  hrR : r < R
  hCb : ∀ y ∈ closedBall x₀ R, ‖fderiv ℝ f y‖ ≤ C
  init : ∀ x ∈ closedBall x₀ r, α x t₀ = x
  deriv : ∀ x ∈ closedBall x₀ r, ∀ t ∈ Icc (t₀ - T) (t₀ + T),
    HasDerivWithinAt (α x) (f (α x t)) (Icc (t₀ - T) (t₀ + T)) t
  mem : ∀ x ∈ closedBall x₀ r, ∀ t ∈ Icc (t₀ - T) (t₀ + T), α x t ∈ closedBall x₀ R
  lip : ∀ t ∈ Icc (t₀ - T) (t₀ + T), LipschitzOnWith L' (α · t) (closedBall x₀ r)
  Yinit : ∀ x ∈ closedBall x₀ r, Y x t₀ = ContinuousLinearMap.id ℝ F
  Yderiv : ∀ x ∈ closedBall x₀ r, ∀ t ∈ Icc (t₀ - T) (t₀ + T),
    HasDerivWithinAt (Y x) ((fderiv ℝ f (α x t)).comp (Y x t)) (Icc (t₀ - T) (t₀ + T)) t

/-- Existence of the bundle: the common local flow and its linearization along every solution. -/
theorem exists_localFlowData {f : F → F} {W : Set F} (hW : IsOpen W) (hf : ContDiffOn ℝ 1 f W)
    {x₀ : F} (hx₀ : x₀ ∈ W) (t₀ : ℝ) :
    ∃ (R r T C : ℝ) (α : F → ℝ → F) (L' : ℝ≥0) (Y : F → ℝ → F →L[ℝ] F),
      LocalFlowData f W x₀ t₀ R r T C α L' Y := by
  obtain ⟨R, hR, r, hr, T, hT, C, hC, hRW, hrR, hCb, α, hα, L', hL'⟩ :=
    exists_local_setup hW hf hx₀ t₀
  have hDf : ContinuousOn (fderiv ℝ f) W := hf.continuousOn_fderiv_of_isOpen hW le_rfl
  have ht₀ : t₀ ∈ Icc (t₀ - T) (t₀ + T) := ⟨by linarith, by linarith⟩
  have hY : ∀ x : F, ∃ β : ℝ → F →L[ℝ] F, x ∈ closedBall x₀ r →
      β t₀ = ContinuousLinearMap.id ℝ F ∧ ∀ t ∈ Icc (t₀ - T) (t₀ + T),
        HasDerivWithinAt β ((fderiv ℝ f (α x t)).comp (β t)) (Icc (t₀ - T) (t₀ + T)) t := by
    intro x
    by_cases hx : x ∈ closedBall x₀ r
    · have hcα : ContinuousOn (α x) (Icc (t₀ - T) (t₀ + T)) := fun t ht =>
        ((hα x hx).2 t ht).1.continuousWithinAt
      have hA : ContinuousOn (fun t => ContinuousLinearMap.compL ℝ F F F (fderiv ℝ f (α x t)))
          (Icc (t₀ - T) (t₀ + T)) := by
        refine (ContinuousLinearMap.compL ℝ F F F).continuous.comp_continuousOn ?_
        exact hDf.comp hcα fun t ht => hRW ((hα x hx).2 t ht).2
      obtain ⟨β, hβ0, hβ⟩ := exists_linearODE_Icc hA ht₀ (ContinuousLinearMap.id ℝ F)
      exact ⟨β, fun _ => ⟨hβ0, hβ⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose Y hYp using hY
  exact ⟨R, r, T, C, α, L', Y,
    { isOpen := hW, c1 := hf, hR := hR, hr := hr, hT := hT, hC := hC, hRW := hRW, hrR := hrR,
      hCb := hCb, init := fun x hx => (hα x hx).1,
      deriv := fun x hx t ht => ((hα x hx).2 t ht).1,
      mem := fun x hx t ht => ((hα x hx).2 t ht).2, lip := hL',
      Yinit := fun x hx => (hYp x hx).1, Yderiv := fun x hx => (hYp x hx).2 }⟩

namespace LocalFlowData

variable {f : F → F} {W : Set F} {x₀ : F} {t₀ R r T C : ℝ} {α : F → ℝ → F} {L' : ℝ≥0}
  {Y : F → ℝ → F →L[ℝ] F}

theorem mem_W (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {x : F} (hx : x ∈ closedBall x₀ r)
    {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) : α x t ∈ W :=
  D.hRW (D.mem x hx t ht)

theorem hasFDerivAt_f (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {y : F} (hy : y ∈ W) :
    HasFDerivAt f (fderiv ℝ f y) y :=
  ((D.c1.differentiableOn one_ne_zero y hy).differentiableAt
    (D.isOpen.mem_nhds hy)).hasFDerivAt

/-- `‖Y x t‖ ≤ e^{CT}`. -/
theorem norm_Y_le (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {x : F}
    (hx : x ∈ closedBall x₀ r) {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    ‖Y x t‖ ≤ Real.exp (C * T) := by
  have h := norm_le_sym (r := Y x) (r' := fun s => (fderiv ℝ f (α x s)).comp (Y x s))
    (δ := 1) (η := 0) D.hT.le zero_le_one D.hC le_rfl (D.Yderiv x hx)
    (fun s hs => by
      simp only [add_zero]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (D.hCb _ (D.mem x hx s hs)) (norm_nonneg _)))
    (by rw [D.Yinit x hx]; exact ContinuousLinearMap.norm_id_le) t ht
  simpa using h

/-- Uniform continuity of `Df` on the compact ball. -/
theorem unif_Df (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ > (0 : ℝ), ∀ u ∈ closedBall x₀ R, ∀ v ∈ closedBall x₀ R, dist u v < δ →
      ‖fderiv ℝ f u - fderiv ℝ f v‖ < θ := by
  have hDf : ContinuousOn (fderiv ℝ f) (closedBall x₀ R) :=
    (D.c1.continuousOn_fderiv_of_isOpen D.isOpen le_rfl).mono D.hRW
  have hu := (isCompact_closedBall x₀ R).uniformContinuousOn_of_continuous hDf
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu θ hθ
  exact ⟨δ, hδ, fun u hu v hv huv => by simpa [dist_eq_norm] using h u hu v hv huv⟩

/-- Linearization remainder of `f` on the convex ball: `‖f b − f a − Df(a)(b − a)‖ ≤ θ‖b − a‖`
when `Df` varies by less than `θ` within distance `‖b − a‖` of `a`. -/
theorem remainder_le (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {θ δ : ℝ}
    (hδ : ∀ u ∈ closedBall x₀ R, ∀ v ∈ closedBall x₀ R, dist u v < δ →
      ‖fderiv ℝ f u - fderiv ℝ f v‖ < θ)
    {a b : F} (ha : a ∈ closedBall x₀ R) (hb : b ∈ closedBall x₀ R) (hab : ‖b - a‖ < δ) :
    ‖f b - f a - fderiv ℝ f a (b - a)‖ ≤ θ * ‖b - a‖ := by
  set s := closedBall x₀ R ∩ closedBall a ‖b - a‖
  have hs : Convex ℝ s := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have has : a ∈ s := ⟨ha, mem_closedBall_self (norm_nonneg _)⟩
  have hbs : b ∈ s := ⟨hb, by rw [mem_closedBall, dist_eq_norm]⟩
  refine hs.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f' := fderiv ℝ f)
    (fun w hw => (D.hasFDerivAt_f (D.hRW hw.1)).hasFDerivWithinAt) (fun w hw => ?_) has hbs
  have hw2 : dist w a < δ := lt_of_le_of_lt (mem_closedBall.1 hw.2) hab
  exact (hδ w hw.1 a ha hw2).le

/-- **First-variation estimate**, uniform in time. -/
theorem deriv_estimate (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ > (0 : ℝ), ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r, ‖y - x‖ < δ →
      ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖α y t - α x t - Y x t (y - x)‖ ≤ θ * ‖y - x‖ := by
  set M := ((L' : ℝ) + 1) * (T + 1) * Real.exp (C * T) with hM
  have hMpos : 0 < M :=
    mul_pos (mul_pos (by positivity) (by linarith [D.hT])) (Real.exp_pos _)
  set θ₁ := θ / M
  have hθ₁ : 0 < θ₁ := div_pos hθ hMpos
  obtain ⟨δ₁, hδ₁, hu⟩ := D.unif_Df hθ₁
  refine ⟨δ₁ / ((L' : ℝ) + 1), div_pos hδ₁ (by positivity), fun x hx y hy hxy t ht => ?_⟩
  have hdist : ∀ s ∈ Icc (t₀ - T) (t₀ + T), ‖α y s - α x s‖ ≤ L' * ‖y - x‖ := fun s hs => by
    simpa [dist_eq_norm] using (D.lip s hs).dist_le_mul y hy x hx
  have hsmall : ∀ s ∈ Icc (t₀ - T) (t₀ + T), ‖α y s - α x s‖ < δ₁ := fun s hs => by
    have h1 : (L' : ℝ) * ‖y - x‖ < δ₁ := by
      have hL1 : (0 : ℝ) < L' + 1 := by positivity
      calc (L' : ℝ) * ‖y - x‖ ≤ (L' + 1) * ‖y - x‖ := by
            gcongr; linarith
        _ < (L' + 1) * (δ₁ / (L' + 1)) := by gcongr
        _ = δ₁ := by field_simp
    exact lt_of_le_of_lt (hdist s hs) h1
  set ρ : ℝ → F := fun s => α y s - α x s - Y x s (y - x)
  set ρ' : ℝ → F := fun s => f (α y s) - f (α x s) - fderiv ℝ f (α x s) (Y x s (y - x))
  have hρd : ∀ s ∈ Icc (t₀ - T) (t₀ + T), HasDerivWithinAt ρ (ρ' s) (Icc (t₀ - T) (t₀ + T)) s := by
    intro s hs
    have hY' := (D.Yderiv x hx s hs).clm_apply (hasDerivWithinAt_const s _ (y - x))
    have h := ((D.deriv y hy s hs).sub (D.deriv x hx s hs)).sub hY'
    exact h.congr_deriv (by simp [ρ'])
  have hρb : ∀ s ∈ Icc (t₀ - T) (t₀ + T), ‖ρ' s‖ ≤ C * ‖ρ s‖ + θ₁ * (L' * ‖y - x‖) := by
    intro s hs
    have hsplit : ρ' s = (f (α y s) - f (α x s) - fderiv ℝ f (α x s) (α y s - α x s)) +
        fderiv ℝ f (α x s) (ρ s) := by
      simp only [ρ', ρ, map_sub]; abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖f (α y s) - f (α x s) - fderiv ℝ f (α x s) (α y s - α x s)‖ ≤
        θ₁ * (L' * ‖y - x‖) :=
      (D.remainder_le hu (D.mem x hx s hs) (D.mem y hy s hs) (hsmall s hs)).trans
        (mul_le_mul_of_nonneg_left (hdist s hs) hθ₁.le)
    have h2 : ‖fderiv ℝ f (α x s) (ρ s)‖ ≤ C * ‖ρ s‖ :=
      ((fderiv ℝ f (α x s)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (D.hCb _ (D.mem x hx s hs)) (norm_nonneg _))
    linarith
  have hρ0 : ‖ρ t₀‖ ≤ 0 := by
    simp [ρ, D.init x hx, D.init y hy, D.Yinit x hx]
  have hbound := norm_le_sym (r := ρ) (r' := ρ') D.hT.le le_rfl D.hC
    (by positivity) hρd hρb hρ0 t ht
  calc ‖α y t - α x t - Y x t (y - x)‖ = ‖ρ t‖ := rfl
    _ ≤ (0 + θ₁ * (L' * ‖y - x‖) * T) * Real.exp (C * T) := hbound
    _ ≤ θ * ‖y - x‖ := by
      have hθM : θ₁ * M = θ := div_mul_cancel₀ θ hMpos.ne'
      have hk : (0 + θ₁ * (L' * ‖y - x‖) * T) * Real.exp (C * T) ≤ θ₁ * M * ‖y - x‖ := by
        rw [hM]
        have he := Real.exp_pos (C * T)
        have hn := norm_nonneg (y - x)
        have hL0 : (0 : ℝ) ≤ L' := L'.2
        have hTn := D.hT.le
        nlinarith [mul_nonneg (mul_nonneg hθ₁.le hn) he.le,
          mul_nonneg (mul_nonneg (mul_nonneg hθ₁.le hn) he.le) hL0,
          mul_nonneg (mul_nonneg (mul_nonneg hθ₁.le hn) he.le) hTn,
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hθ₁.le hn) he.le) hTn) hL0]
      rw [hθM] at hk; exact hk

/-- **Continuity of `Y` in the initial point**, uniform in time. -/
theorem Y_estimate (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ > (0 : ℝ), ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r, ‖y - x‖ < δ →
      ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖Y y t - Y x t‖ ≤ θ := by
  set M := (T + 1) * Real.exp (C * T) * Real.exp (C * T) with hM
  have hMpos : 0 < M :=
    mul_pos (mul_pos (by linarith [D.hT]) (Real.exp_pos _)) (Real.exp_pos _)
  set θ₁ := θ / M
  have hθ₁ : 0 < θ₁ := div_pos hθ hMpos
  obtain ⟨δ₁, hδ₁, hu⟩ := D.unif_Df hθ₁
  refine ⟨δ₁ / ((L' : ℝ) + 1), div_pos hδ₁ (by positivity), fun x hx y hy hxy t ht => ?_⟩
  have hsmall : ∀ s ∈ Icc (t₀ - T) (t₀ + T), dist (α y s) (α x s) < δ₁ := fun s hs => by
    have h0 := (D.lip s hs).dist_le_mul y hy x hx
    have h1 : (L' : ℝ) * dist y x < δ₁ := by
      have hL1 : (0 : ℝ) < L' + 1 := by positivity
      rw [dist_eq_norm]
      calc (L' : ℝ) * ‖y - x‖ ≤ (L' + 1) * ‖y - x‖ := by gcongr; linarith
        _ < (L' + 1) * (δ₁ / (L' + 1)) := by gcongr
        _ = δ₁ := by field_simp
    exact lt_of_le_of_lt h0 h1
  set Δ : ℝ → F →L[ℝ] F := fun s => Y y s - Y x s
  set Δ' : ℝ → F →L[ℝ] F := fun s =>
    (fderiv ℝ f (α y s)).comp (Y y s) - (fderiv ℝ f (α x s)).comp (Y x s)
  have hΔd : ∀ s ∈ Icc (t₀ - T) (t₀ + T), HasDerivWithinAt Δ (Δ' s) (Icc (t₀ - T) (t₀ + T)) s :=
    fun s hs => (D.Yderiv y hy s hs).sub (D.Yderiv x hx s hs)
  have hΔb : ∀ s ∈ Icc (t₀ - T) (t₀ + T), ‖Δ' s‖ ≤ C * ‖Δ s‖ + θ₁ * Real.exp (C * T) := by
    intro s hs
    have hsplit : Δ' s = (fderiv ℝ f (α x s)).comp (Δ s) +
        (fderiv ℝ f (α y s) - fderiv ℝ f (α x s)).comp (Y y s) := by
      simp only [Δ', Δ, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(fderiv ℝ f (α x s)).comp (Δ s)‖ ≤ C * ‖Δ s‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (D.hCb _ (D.mem x hx s hs)) (norm_nonneg _))
    have h2 : ‖(fderiv ℝ f (α y s) - fderiv ℝ f (α x s)).comp (Y y s)‖ ≤
        θ₁ * Real.exp (C * T) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hu _ (D.mem y hy s hs) _ (D.mem x hx s hs) (hsmall s hs)).le
          (D.norm_Y_le hy hs) (norm_nonneg _) hθ₁.le)
    linarith
  have hΔ0 : ‖Δ t₀‖ ≤ 0 := by simp [Δ, D.Yinit x hx, D.Yinit y hy]
  have hbound := norm_le_sym (r := Δ) (r' := Δ') D.hT.le le_rfl D.hC
    (by positivity) hΔd hΔb hΔ0 t ht
  calc ‖Y y t - Y x t‖ = ‖Δ t‖ := rfl
    _ ≤ (0 + θ₁ * Real.exp (C * T) * T) * Real.exp (C * T) := hbound
    _ ≤ θ := by
      have hθM : θ₁ * M = θ := div_mul_cancel₀ θ hMpos.ne'
      have he := Real.exp_pos (C * T)
      have hk : (0 + θ₁ * Real.exp (C * T) * T) * Real.exp (C * T) ≤ θ₁ * M := by
        rw [hM]
        nlinarith [mul_pos (mul_pos hθ₁ he) he]
      linarith

end LocalFlowData

end SingularityLab.Analysis
