import SingularityLab.Geometry.C2TidalFrameCovariance
import SingularityLab.MatrixODE.ScreenOrthogonalIndex
import SingularityLab.Geometry.C2TidalScreenLift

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

theorem tidalSixMatrix_nullFrame_quadratic (hF : S.IsNullFrameAlong γ l e D)
    (hF' : S.IsNullFrameAlong γ l' f D) (hdim : Module.finrank ℝ E = 4)
    (ht₀ : t₀ ∈ D) (hab : a < b) (hsub : Icc a b ⊆ D)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (ω : ℝ) (c : TidalSix → ℝ) :
    c ⬝ᵥ (tidalSixMatrix (S.tidalA γ f) χ a b ω *ᵥ c) =
      (screenSixChange (S.nullFrameOverlap γ e f t₀) *ᵥ c) ⬝ᵥ
      (tidalSixMatrix (S.tidalA γ e) χ a b ω *ᵥ
        (screenSixChange (S.nullFrameOverlap γ e f t₀) *ᵥ c)) := by
  let O := S.nullFrameOverlap γ e f t₀
  have hM : tidalSixMatrix (S.tidalA γ f) χ a b ω =
      tidalSixMatrix (fun t => Oᵀ*S.tidalA γ e t*O) χ a b ω := by
    unfold tidalSixMatrix finiteTidalMatrix
    ext i j
    apply intervalIntegral.integral_congr
    intro t ht
    have hm : t ∈ Icc a b := by rwa [uIcc_of_le hab.le] at ht
    dsimp only
    exact congrArg (fun K : Matrix (Fin 2) (Fin 2) ℝ => tidalPair K
      (tidalSixBasis χ a b ω i t) (tidalSixBasis χ a b ω j t)
      (tidalSixBasisPrime χ (deriv χ) a b ω i t)
      (tidalSixBasisPrime χ (deriv χ) a b ω j t))
      (tidalA_nullFrame_const_covariance hF hF' hdim ht₀ (hsub hm))
  have hKI : ContinuousOn (S.tidalA γ e) D :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      S.continuousOn_tidalA hF.geod (fun n t ht => (hF.parallel n t ht).1) i j
  have hKu : ContinuousOn (S.tidalA γ e) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact hKI.mono hsub
  rw [hM]
  exact tidalSixMatrix_orthogonal_quadratic O
    (nullFrameOverlap_transpose_mul hF hF' hdim ht₀) hχ hKu ω c

end SingularityLab.Geometry.LorentzSpacetimeC2
