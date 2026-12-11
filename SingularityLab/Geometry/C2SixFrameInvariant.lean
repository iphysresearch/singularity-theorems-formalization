import SingularityLab.Geometry.C2SixFrameCongruence
import SingularityLab.MatrixODE.SixOrthogonalFullMatrix

set_option autoImplicit false
noncomputable section
namespace SingularityLab.Geometry.LorentzSpacetimeC2
open Set Matrix MatrixODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X} {γ : ℝ → X} {D : Set ℝ}
  {l l' : ℝ → E} {e f : Fin 2 → ℝ → E} {t₀ a b : ℝ}

/-- Both actual finite matrices keep their integral definitions on Icc(a,b) subset D. -/
theorem tidalSixMatrix_nullFrame_congruence (hF : S.IsNullFrameAlong γ l e D)
    (hF' : S.IsNullFrameAlong γ l' f D) (hdim : Module.finrank ℝ E = 4)
    (ht₀ : t₀ ∈ D) (hab : a < b) (hsub : Icc a b ⊆ D)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (ω : ℝ) :
    tidalSixMatrix (S.tidalA γ f) χ a b ω =
      (screenSixChange (S.nullFrameOverlap γ e f t₀))ᵀ *
        tidalSixMatrix (S.tidalA γ e) χ a b ω * screenSixChange (S.nullFrameOverlap γ e f t₀) := by
  let T := screenSixChange (S.nullFrameOverlap γ e f t₀)
  have he : (tidalSixMatrix (S.tidalA γ e) χ a b ω)ᵀ =
      tidalSixMatrix (S.tidalA γ e) χ a b ω :=
    tidalSixMatrix_symm (S.tidalA_symm γ e) χ a b ω
  have hf : (tidalSixMatrix (S.tidalA γ f) χ a b ω)ᵀ =
      tidalSixMatrix (S.tidalA γ f) χ a b ω :=
    tidalSixMatrix_symm (S.tidalA_symm γ f) χ a b ω
  apply matrix_eq_of_symmetric_quadratic _ _ hf
  · change (Tᵀ * tidalSixMatrix (S.tidalA γ e) χ a b ω * T)ᵀ =
      Tᵀ * tidalSixMatrix (S.tidalA γ e) χ a b ω * T
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, he, Matrix.mul_assoc]
  · intro c
    rw [matrix_quadratic_congruence]
    exact tidalSixMatrix_nullFrame_quadratic hF hF' hdim ht₀ hab hsub hχ ω c

/-- New c -> old T*c; old d -> new T^T*d, retaining the same actual D and endpoints. -/
theorem tidalSixMatrix_nullFrame_negative_iff (hF : S.IsNullFrameAlong γ l e D)
    (hF' : S.IsNullFrameAlong γ l' f D) (hdim : Module.finrank ℝ E = 4)
    (ht₀ : t₀ ∈ D) (hab : a < b) (hsub : Icc a b ⊆ D)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (ω : ℝ) :
    (∃ c, c ⬝ᵥ (tidalSixMatrix (S.tidalA γ f) χ a b ω *ᵥc) < 0) ↔
      ∃ d, d ⬝ᵥ (tidalSixMatrix (S.tidalA γ e) χ a b ω *ᵥd) < 0 :=
  negative_quadratic_iff_of_transform _ _ (screenSixChange (S.nullFrameOverlap γ e f t₀))
    (screenSixChange_orthogonal (S.nullFrameOverlap γ e f t₀)
      (nullFrameOverlap_transpose_mul hF hF' hdim ht₀)).2
    (fun c => tidalSixMatrix_nullFrame_quadratic hF hF' hdim ht₀ hab hsub hχ ω c)

/-- Consume the transported actual six-matrix certificate in the other real frame. -/
theorem c2_null_pair_of_tidalSixMatrix_neg_after_frame_change
    (hF : S.IsNullFrameAlong γ l e D) (hF' : S.IsNullFrameAlong γ l' f D)
    (hdim : Module.finrank ℝ E = 4) (ht₀ : t₀ ∈ D) (hab : a < b)
    (hsub : Icc a b ⊆ D) {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 0) (ω : ℝ)
    (hneg : ∃ c : TidalSix → ℝ,
      c ⬝ᵥ (tidalSixMatrix (S.tidalA γ e) χ a b ω *ᵥ c) < 0) :
    ∃ t ∈ Ioc a b, S.IsConjugateAlong γ D a t := by
  have hn := (tidalSixMatrix_nullFrame_negative_iff hF hF' hdim ht₀ hab hsub hχ ω).mpr hneg
  exact c2_null_pair_of_tidalSixMatrix_neg hdim hF' hab hsub hχ hχ0 hχ1 ω hn

end SingularityLab.Geometry.LorentzSpacetimeC2
