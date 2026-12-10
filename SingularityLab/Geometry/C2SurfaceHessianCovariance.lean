import SingularityLab.Geometry.C2LocalExpansionRead

/-!
# Actual second jets and surface-reading covariance

The C² second chain rule is proved from a neighborhood equality of first derivatives. Actual
normality removes the tangential term under surface parameter changes; the actual Γ transition
law cancels the second ambient-chart derivative. Consequently the local expansion reading is
ambient-chart invariant and transforms under parameter changes with the actual derivative frame.
Frame independence and the global continuous expansion/uniform margin are not proved here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology Matrix ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem c2_fderiv_fderiv_apply {φ : F → E} {x : F}
    (hφ : ContDiffAt ℝ 2 φ x) (v w : F) :
    fderiv ℝ (fun y => fderiv ℝ φ y w) x v = fderiv ℝ (fderiv ℝ φ) x v w := by
  have hD := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [(hD.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).fderiv]
  simp

/-- Actual C² second chain rule, proved by differentiating a neighborhood equality of first
derivatives. No derivative of a pointwise equality is taken. -/
theorem c2_fderiv_fderiv_comp {f : F → G} {g : G → E} {x : F}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x)) (v w : F) :
    fderiv ℝ (fderiv ℝ (g ∘ f)) x v w =
      fderiv ℝ (fderiv ℝ g) (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) +
        fderiv ℝ g (f x) (fderiv ℝ (fderiv ℝ f) x v w) := by
  have hfg : ContDiffAt ℝ 2 (g ∘ f) x := hg.comp x hf
  have hf1 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hf.eventually (by norm_num)
  have hg1 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 g (f y) :=
    hf.continuousAt.tendsto.eventually (hg.eventually (by norm_num))
  have heq : (fun y => fderiv ℝ (g ∘ f) y w) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ g (f y) (fderiv ℝ f y w)) := by
    filter_upwards [hf1, hg1] with y hyf hyg
    rw [_root_.fderiv_comp y (hyg.differentiableAt (by norm_num)) (hyf.differentiableAt (by norm_num))]
    rfl
  have hDf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h₁ := hDg.hasFDerivAt.comp x (hf.differentiableAt (by norm_num)).hasFDerivAt
  have h₂ := hDf.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have h₃ := h₁.clm_apply h₂
  have hder := h₃.fderiv
  simp only [Function.comp_apply] at hder
  rw [← c2_fderiv_fderiv_apply hfg v w, heq.fderiv_eq, hder]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, _root_.zero_apply, map_zero, zero_add]
  exact add_comm _ _

variable [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E)

theorem surfaceGramRead_congr {φ ψ : (Fin 2 → ℝ) → E} {u : Fin 2 → ℝ}
    (h : φ =ᶠ[𝓝 u] ψ) (b : Fin 2 → Fin 2 → ℝ) :
    M.surfaceGramRead φ b u = M.surfaceGramRead ψ b u := by
  ext i j
  dsimp only [surfaceGramRead]
  rw [h.self_of_nhds, h.fderiv_eq]

theorem surfaceSecondRead_congr {φ ψ : (Fin 2 → ℝ) → E} {u : Fin 2 → ℝ}
    (h : φ =ᶠ[𝓝 u] ψ) (b : Fin 2 → Fin 2 → ℝ) (n : E) :
    M.surfaceSecondRead φ b u n = M.surfaceSecondRead ψ b u n := by
  have hD := h.fderiv (𝕜 := ℝ)
  ext i j
  dsimp only [surfaceSecondRead]
  rw [h.self_of_nhds, h.fderiv_eq, hD.fderiv_eq]

theorem surfaceExpansionRead_congr {φ ψ : (Fin 2 → ℝ) → E} {u : Fin 2 → ℝ}
    (h : φ =ᶠ[𝓝 u] ψ) (b : Fin 2 → Fin 2 → ℝ) (n : E) :
    M.surfaceExpansionRead φ b u n = M.surfaceExpansionRead ψ b u n := by
  simp only [surfaceExpansionRead, M.surfaceGramRead_congr h b, M.surfaceSecondRead_congr h b n]

theorem surfaceGramRead_comp {φ : (Fin 2 → ℝ) → E} {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {u : Fin 2 → ℝ} (hφ : ContDiffAt ℝ 2 φ (f u)) (hf : ContDiffAt ℝ 2 f u)
    (b : Fin 2 → Fin 2 → ℝ) :
    M.surfaceGramRead (φ ∘ f) b u =
      M.surfaceGramRead φ (fun i => fderiv ℝ f u (b i)) (f u) := by
  ext i j
  simp only [surfaceGramRead, Function.comp_apply,
    _root_.fderiv_comp u (hφ.differentiableAt (by norm_num)) (hf.differentiableAt (by norm_num)),
    ContinuousLinearMap.comp_apply]

/-- Parameter changes introduce a tangential Hessian term, killed by actual normality. -/
theorem surfaceSecondRead_comp {φ : (Fin 2 → ℝ) → E} {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {u : Fin 2 → ℝ} (hφ : ContDiffAt ℝ 2 φ (f u)) (hf : ContDiffAt ℝ 2 f u)
    (b : Fin 2 → Fin 2 → ℝ) (n : E)
    (hn : ∀ v, M.g (φ (f u)) n (fderiv ℝ φ (f u) v) = 0) :
    M.surfaceSecondRead (φ ∘ f) b u n =
      M.surfaceSecondRead φ (fun i => fderiv ℝ f u (b i)) (f u) n := by
  ext i j
  simp only [surfaceSecondRead, Function.comp_apply, c2_fderiv_fderiv_comp hf hφ,
    _root_.fderiv_comp u (hφ.differentiableAt (by norm_num)) (hf.differentiableAt (by norm_num)),
    ContinuousLinearMap.comp_apply, map_add, hn, add_zero]

/-- Exact parameter-change identity with the derivative-transformed parameter frame.
Removing that frame change still requires the separate inverse-Gram frame-invariance theorem.
-/
theorem surfaceExpansionRead_comp {φ : (Fin 2 → ℝ) → E} {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {u : Fin 2 → ℝ} (hφ : ContDiffAt ℝ 2 φ (f u)) (hf : ContDiffAt ℝ 2 f u)
    (b : Fin 2 → Fin 2 → ℝ) (n : E)
    (hn : ∀ v, M.g (φ (f u)) n (fderiv ℝ φ (f u) v) = 0) :
    M.surfaceExpansionRead (φ ∘ f) b u n =
      M.surfaceExpansionRead φ (fun i => fderiv ℝ f u (b i)) (f u) n := by
  simp only [surfaceExpansionRead, M.surfaceGramRead_comp hφ hf b,
    M.surfaceSecondRead_comp hφ hf b n hn]

end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

theorem surfaceGramRead_chart {e e' : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    {φ : (Fin 2 → ℝ) → E} {u : Fin 2 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ u) (hy : φ u ∈ (transition e e').source)
    (b : Fin 2 → Fin 2 → ℝ) :
    (S.metric e' he').surfaceGramRead ((transition e e') ∘ φ) b u =
      (S.metric e he).surfaceGramRead φ b u := by
  have hτ := (transition_contDiffAt he he' hy).differentiableAt (by simp)
  ext i j
  simp only [LorentzMetricC2.surfaceGramRead, Function.comp_apply,
    _root_.fderiv_comp u hτ (hφ.differentiableAt (by norm_num)), ContinuousLinearMap.comp_apply]
  have h := congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ =>
    B (fderiv ℝ φ u (b i)) (fderiv ℝ φ u (b j))) (S.compat e he e' he' _ hy)
  exact h.symm

/-- Actual ambient chart covariance of the normal-contracted covariant Hessian. The
non-tensorial second chart derivative cancels by the already proved actual Γ transition law.
-/
theorem surfaceSecondRead_chart {e e' : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    {φ : (Fin 2 → ℝ) → E} {u : Fin 2 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ u) (hy : φ u ∈ (transition e e').source)
    (b : Fin 2 → Fin 2 → ℝ) (n : E) :
    (S.metric e' he').surfaceSecondRead ((transition e e') ∘ φ) b u
        (fderiv ℝ (transition e e') (φ u) n) =
      (S.metric e he).surfaceSecondRead φ b u n := by
  have hτ : ContDiffAt ℝ 2 (transition e e') (φ u) :=
    (transition_contDiffAt he he' hy).of_le
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  ext i j
  have hΓ := S.Γ_transition he he' hy (fderiv ℝ φ u (b i)) (fderiv ℝ φ u (b j))
  have hcov :
      fderiv ℝ (fderiv ℝ ((transition e e') ∘ φ)) u (b i) (b j) +
        (S.metric e' he').Γ (transition e e' (φ u))
          (fderiv ℝ ((transition e e') ∘ φ) u (b i))
          (fderiv ℝ ((transition e e') ∘ φ) u (b j)) =
      fderiv ℝ (transition e e') (φ u)
        (fderiv ℝ (fderiv ℝ φ) u (b i) (b j) +
          (S.metric e he).Γ (φ u) (fderiv ℝ φ u (b i)) (fderiv ℝ φ u (b j))) := by
    rw [c2_fderiv_fderiv_comp hφ hτ,
      _root_.fderiv_comp u (hτ.differentiableAt (by norm_num)) (hφ.differentiableAt (by norm_num))]
    simp only [ContinuousLinearMap.comp_apply]
    rw [map_add, hΓ]
    abel
  simp only [LorentzMetricC2.surfaceSecondRead, Function.comp_apply, hcov]
  have h := congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ => B n
    (fderiv ℝ (fderiv ℝ φ) u (b i) (b j) +
      (S.metric e he).Γ (φ u) (fderiv ℝ φ u (b i)) (fderiv ℝ φ u (b j))))
    (S.compat e he e' he' _ hy)
  exact h.symm

theorem surfaceExpansionRead_chart {e e' : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    {φ : (Fin 2 → ℝ) → E} {u : Fin 2 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ u) (hy : φ u ∈ (transition e e').source)
    (b : Fin 2 → Fin 2 → ℝ) (n : E) :
    (S.metric e' he').surfaceExpansionRead ((transition e e') ∘ φ) b u
        (fderiv ℝ (transition e e') (φ u) n) =
      (S.metric e he).surfaceExpansionRead φ b u n := by
  simp only [LorentzMetricC2.surfaceExpansionRead,
    S.surfaceGramRead_chart he he' hφ hy b, S.surfaceSecondRead_chart he he' hφ hy b n]

end LorentzSpacetimeC2
end SingularityLab.Geometry
