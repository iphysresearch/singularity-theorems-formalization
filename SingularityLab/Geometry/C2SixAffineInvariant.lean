import SingularityLab.Geometry.C2AffineNullFrame
import SingularityLab.Geometry.C2TidalSixCriterion
import SingularityLab.MatrixODE.TidalSixReflection

/-! The original six integral matrices on actual affine pullbacks. Negative
scales reflect arbitrary smooth cutoffs and use the reversed future orientation.
Conjugacy is reconstructed from the new matrix on the literal original-domain preimage. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.LorentzSpacetimeC2
open Set Matrix MatrixODE SG40Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X} {G : ℝ → X} {D : Set ℝ}
variable {l : ℝ → E} {e : Fin 2 → ℝ → E}

theorem tidalSixMatrix_comp_affine_pos (χ : ℝ → ℝ) {α a b : ℝ}
    (hα : 0 < α) (hab : a < b) (β ω : ℝ) :
    tidalSixMatrix (S.tidalA (fun s => G (α*s+β)) (fun i s => e i (α*s+β))) χ a b ω =
      α • tidalSixMatrix (S.tidalA G e) χ (α*a+β) (α*b+β) ω := by
  have hK : S.tidalA (fun s => G (α*s+β)) (fun i s => e i (α*s+β)) =
      fun s => α^2 • S.tidalA G e (α*s+β) := funext (S.tidalA_comp_affine G e α β)
  rw [hK]
  exact MatrixODE.tidalSixMatrix_comp_affine_pos _ χ hα hab β ω

theorem tidalSixMatrix_comp_affine_neg (hF : S.IsNullFrameAlong G l e D)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {α a b : ℝ}
    (hα : α < 0) (hab : a < b) (β ω : ℝ)
    (hsub : Icc (α*b+β) (α*a+β) ⊆ D) :
    tidalSixMatrix (S.tidalA (fun s => G (α*s+β)) (fun i s => e i (α*s+β)))
        (fun u => χ (1-u)) a b ω =
      |α| • ((harmonicSixChange (tidalHarmonicReflection ω))ᵀ *
        tidalSixMatrix (S.tidalA G e) χ (α*b+β) (α*a+β) ω *
          harmonicSixChange (tidalHarmonicReflection ω)) := by
  have hold : α*b+β < α*a+β := by linarith [mul_lt_mul_of_neg_left hab hα]
  have hK : ContinuousOn (S.tidalA G e) (uIcc (α*b+β) (α*a+β)) := by
    rw [uIcc_of_le hold.le]
    exact (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      S.continuousOn_tidalA hF.geod (fun k t ht => (hF.parallel k t ht).1) i j).mono hsub
  have hA : S.tidalA (fun s => G (α*s+β)) (fun i s => e i (α*s+β)) =
      fun s => α^2 • S.tidalA G e (α*s+β) := funext (S.tidalA_comp_affine G e α β)
  rw [hA]
  exact MatrixODE.tidalSixMatrix_comp_affine_neg hχ hα hab β ω hK (S.tidalA_symm G e)

theorem tidalSixMatrix_affine_pos_negative_iff (χ : ℝ → ℝ) {α a b : ℝ}
    (hα : 0 < α) (hab : a < b) (β ω : ℝ) :
    (∃ c, c ⬝ᵥ (tidalSixMatrix
      (S.tidalA (fun s => G (α*s+β)) (fun i s => e i (α*s+β))) χ a b ω *ᵥ c) < 0) ↔
    ∃ c, c ⬝ᵥ (tidalSixMatrix (S.tidalA G e) χ (α*a+β) (α*b+β) ω *ᵥ c) < 0 := by
  rw [tidalSixMatrix_comp_affine_pos χ hα hab β ω]
  exact negative_quadratic_pos_smul_iff _ hα

theorem tidalSixMatrix_affine_neg_negative_iff (hF : S.IsNullFrameAlong G l e D)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {α a b : ℝ}
    (hα : α < 0) (hab : a < b) (β ω : ℝ)
    (hsub : Icc (α*b+β) (α*a+β) ⊆ D) :
    (∃ c, c ⬝ᵥ (tidalSixMatrix
      (S.tidalA (fun s => G (α*s+β)) (fun i s => e i (α*s+β)))
      (fun u => χ (1-u)) a b ω *ᵥ c) < 0) ↔
    ∃ c, c ⬝ᵥ (tidalSixMatrix (S.tidalA G e) χ (α*b+β) (α*a+β) ω *ᵥ c) < 0 := by
  rw [tidalSixMatrix_comp_affine_neg hF hχ hα hab β ω hsub,
    negative_quadratic_pos_smul_iff _ (abs_pos.mpr hα.ne)]
  exact negative_quadratic_iff_of_transform _ _ _
    (harmonicSixChange_orthogonal _ (tidalHarmonicReflection_transpose_mul ω)).2
    (fun c => matrix_quadratic_congruence _ _ c)

theorem c2_null_pair_of_tidalSixMatrix_neg_after_affine_pos
    (hdim : Module.finrank ℝ E = 4) (hF : S.IsNullFrameAlong G l e D)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 0)
    {α a b : ℝ} (hα : 0 < α) (hab : a < b) (β ω : ℝ)
    (hsub : Icc (α*a+β) (α*b+β) ⊆ D)
    (hneg : ∃ c, c ⬝ᵥ (tidalSixMatrix (S.tidalA G e) χ (α*a+β) (α*b+β) ω *ᵥ c) < 0) :
    ∃ t ∈ Ioc a b, S.IsConjugateAlong (fun s => G (α*s+β))
      ((fun s => α*s+β) ⁻¹' D) a t := by
  have hn := (tidalSixMatrix_affine_pos_negative_iff (S := S) χ hα hab β ω).mpr hneg
  apply c2_null_pair_of_tidalSixMatrix_neg hdim (hF.comp_affine' hα.ne' β) hab
    (fun s hs => hsub ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩) hχ hχ0 hχ1 ω hn

/-- Negative affine scale: actual new Jacobi/conjugacy in revC2, on the original preimage D. -/
theorem c2_null_pair_of_tidalSixMatrix_neg_after_affine_neg
    (hdim : Module.finrank ℝ E = 4) (hF : S.IsNullFrameAlong G l e D)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 0)
    {α a b : ℝ} (hα : α < 0) (hab : a < b) (β ω : ℝ)
    (hsub : Icc (α*b+β) (α*a+β) ⊆ D)
    (hneg : ∃ c, c ⬝ᵥ (tidalSixMatrix (S.tidalA G e) χ (α*b+β) (α*a+β) ω *ᵥ c) < 0) :
    ∃ t ∈ Ioc a b, (revC2 S).IsConjugateAlong (fun s => G (α*s+β))
      ((fun s => α*s+β) ⁻¹' D) a t := by
  have hn := (tidalSixMatrix_affine_neg_negative_iff hF.revC2 hχ hα hab β ω hsub).mpr hneg
  apply c2_null_pair_of_tidalSixMatrix_neg hdim (hF.revC2.comp_affine' hα.ne β) hab
    (fun s hs => hsub ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩)
    (hχ.comp (contDiff_const.sub contDiff_id)) (by simpa using hχ1) (by simpa using hχ0) ω hn

end SingularityLab.Geometry.LorentzSpacetimeC2
