import Mathlib

/-!
# SG-02 B (analysis input): partial derivatives of two-parameter maps

For `F : ℝ × ℝ → X` we use `fderiv ℝ F q (1,0)` (`∂_s`) and `fderiv ℝ F q (0,1)` (`∂_t`).
Slices `τ ↦ F (s,τ)`, `σ ↦ F (σ,t)` have these as genuine derivatives, and mixed partials of a
`C²` (resp. `C³`) map commute (Mathlib's `ContDiffAt.isSymmSndFDerivAt`).
-/

namespace SingularityLab.Analysis

open Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem hasDerivAt_slice_snd {G : ℝ × ℝ → X} {s t : ℝ} (hG : DifferentiableAt ℝ G (s, t)) :
    HasDerivAt (fun τ => G (s, τ)) (fderiv ℝ G (s, t) (0, 1)) t := by
  have hl : HasDerivAt (fun τ : ℝ => (s, τ)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have h := hG.hasFDerivAt.comp_hasDerivAt t hl
  exact h

theorem hasDerivAt_slice_fst {G : ℝ × ℝ → X} {s t : ℝ} (hG : DifferentiableAt ℝ G (s, t)) :
    HasDerivAt (fun σ => G (σ, t)) (fderiv ℝ G (s, t) (1, 0)) s := by
  have hl : HasDerivAt (fun σ : ℝ => (σ, t)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have h := hG.hasFDerivAt.comp_hasDerivAt s hl
  exact h

/-- Derivative of a partial derivative. -/
theorem fderiv_fderiv_apply {F : ℝ × ℝ → X} {q : ℝ × ℝ}
    (hF : DifferentiableAt ℝ (fderiv ℝ F) q) (v w : ℝ × ℝ) :
    fderiv ℝ (fun r => fderiv ℝ F r v) q w = fderiv ℝ (fderiv ℝ F) q w v := by
  have h := hF.hasFDerivAt.clm_apply (hasFDerivAt_const v q)
  rw [h.fderiv]
  simp

theorem differentiableAt_fderiv_apply {F : ℝ × ℝ → X} {q : ℝ × ℝ}
    (hF : DifferentiableAt ℝ (fderiv ℝ F) q) (v : ℝ × ℝ) :
    DifferentiableAt ℝ (fun r => fderiv ℝ F r v) q :=
  hF.clm_apply (differentiableAt_const v)

/-- Derivative of a second partial derivative. -/
theorem fderiv_fderiv_fderiv_apply {F : ℝ × ℝ → X} {q : ℝ × ℝ}
    (hF : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ F)) q) (v w u : ℝ × ℝ) :
    fderiv ℝ (fun r => fderiv ℝ (fderiv ℝ F) r v w) q u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q u v w := by
  have h := (hF.hasFDerivAt.clm_apply (hasFDerivAt_const v q)).clm_apply (hasFDerivAt_const w q)
  rw [h.fderiv]
  simp

theorem differentiableAt_fderiv_fderiv_apply {F : ℝ × ℝ → X} {q : ℝ × ℝ}
    (hF : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ F)) q) (v w : ℝ × ℝ) :
    DifferentiableAt ℝ (fun r => fderiv ℝ (fderiv ℝ F) r v w) q :=
  (hF.clm_apply (differentiableAt_const v)).clm_apply (differentiableAt_const w)

theorem minSmoothness_two_le_three : minSmoothness ℝ 2 ≤ (3 : WithTop ℕ∞) := by
  simp only [minSmoothness_of_isRCLikeNormedField]
  norm_num

/-- Mixed second partials commute for a `C²` map. -/
theorem fderiv_fderiv_symm {F : ℝ × ℝ → X} {q : ℝ × ℝ} {n : WithTop ℕ∞}
    (hF : ContDiffAt ℝ n F q) (hn : 2 ≤ n) (v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ F) q v w = fderiv ℝ (fderiv ℝ F) q w v :=
  hF.isSymmSndFDerivAt (by simpa [minSmoothness_of_isRCLikeNormedField] using hn) v w

/-- Third partials of a `C³` map: swap of the first two slots. -/
theorem fderiv3_symm₁₂ {F : ℝ × ℝ → X} {q : ℝ × ℝ} (hF : ContDiffAt ℝ 3 F q) (u v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q u v w = fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q v u w := by
  have h2 : ContDiffAt ℝ 2 (fderiv ℝ F) q := hF.fderiv_right (by norm_num)
  rw [h2.isSymmSndFDerivAt (by simp) u v]

/-- Third partials of a `C³` map: swap of the last two slots. -/
theorem fderiv3_symm₂₃ {F : ℝ × ℝ → X} {q : ℝ × ℝ} (hF : ContDiffAt ℝ 3 F q) (u v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q u v w = fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q u w v := by
  have hev : ∀ᶠ r in 𝓝 q, ContDiffAt ℝ 3 F r := hF.eventually (by simp)
  have heq : (fun r => fderiv ℝ (fderiv ℝ F) r v w) =ᶠ[𝓝 q]
      (fun r => fderiv ℝ (fderiv ℝ F) r w v) :=
    hev.mono fun r hr => fderiv_fderiv_symm hr (by norm_num) v w
  have hd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ F)) q :=
    (hF.fderiv_right (m := 2) (by norm_num) |>.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by simp)
  have := congrArg (fun L => L u) (heq.fderiv_eq (𝕜 := ℝ))
  rwa [fderiv_fderiv_fderiv_apply hd, fderiv_fderiv_fderiv_apply hd] at this

end SingularityLab.Analysis
