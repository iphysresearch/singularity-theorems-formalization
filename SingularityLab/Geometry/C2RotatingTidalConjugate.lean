import SingularityLab.Geometry.C2TidalSixCriterion
import SingularityLab.MatrixODE.RotatingSixCertificate

/-!
A geometric consumer of the explicit negative six-dimensional certificate.
The only curvature hypothesis identifies the actual Riemann contraction on
this finite segment. It does not supply a Jacobi field or conjugate point.
An actual spacetime realizing this contraction is a separate obligation.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry
open Set Matrix MatrixODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

theorem c2_null_pair_of_rotatingTidal_segment
    (hdim : Module.finrank ℝ E = 4)
    {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E} {e : Fin 2 → ℝ → E}
    (hF : S.IsNullFrameAlong γ l e I)
    (hsub : Icc (-1 : ℝ) (200 * Real.pi + 1) ⊆ I)
    (hK : ∀ t ∈ Icc (-1 : ℝ) (200 * Real.pi + 1), S.tidalA γ e t = rotatingK t) :
    ∃ t ∈ Ioc (-1 : ℝ) (200 * Real.pi + 1), S.IsConjugateAlong γ I (-1) t := by
  have hab : (-1 : ℝ) < 200 * Real.pi + 1 := by linarith [Real.pi_gt_three]
  apply c2_null_pair_of_tidalSixMatrix_neg hdim hF hab hsub
    (tidalUnitRampCutoff_contDiff (200 * Real.pi))
    (tidalUnitRampCutoff_zero (200 * Real.pi))
    (tidalUnitRampCutoff_one (200 * Real.pi)) (2 * (200 * Real.pi + 2))
  have hm : tidalSixMatrix (S.tidalA γ e) (tidalUnitRampCutoff (200 * Real.pi))
      (-1) (200 * Real.pi + 1) (2 * (200 * Real.pi + 2)) =
      tidalSixMatrix rotatingK (tidalUnitRampCutoff (200 * Real.pi))
        (-1) (200 * Real.pi + 1) (2 * (200 * Real.pi + 2)) := by
    ext i j
    unfold tidalSixMatrix finiteTidalMatrix
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab.le] at ht
    dsimp only
    rw [hK t ht]
  exact ⟨rotatingSixCoefficients, hm ▸ rotatingSixMatrix_negative⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
