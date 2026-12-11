import SingularityLab.Geometry.C2FiniteTidalConjugate
import SingularityLab.MatrixODE.TidalHarmonicTests

/-!
The six by six harmonic criterion on an ACTUAL four-dimensional C² null
geodesic. The derivative in the matrix is the actual derivative of the
chosen smooth cutoff. A completely explicit nonzero cutoff is also supplied.
No Jacobi solution or focal point is used to select these six functions.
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

theorem c2_null_pair_of_tidalSixMatrix_neg
    (hdim : Module.finrank ℝ E = 4)
    {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E} {e : Fin 2 → ℝ → E}
    (hF : S.IsNullFrameAlong γ l e I) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ I) {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 0) (ω : ℝ)
    (hneg : ∃ c : TidalSix → ℝ,
      c ⬝ᵥ (tidalSixMatrix (S.tidalA γ e) χ a b ω *ᵥ c) < 0) :
    ∃ t ∈ Ioc a b, S.IsConjugateAlong γ I a t := by
  have hc1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hd : ∀ s, HasDerivAt χ (deriv χ s) s :=
    fun s => (hc1.differentiable (by simp)).differentiableAt.hasDerivAt
  exact c2_null_pair_of_finiteTidalMatrix_neg hdim hF hab hsub
    (fun i t _ => tidalSixBasis_hasDerivAt hd a b ω i t)
    (fun i t _ => (tidalSixBasisPrime_continuous hχ.continuous
      hc1.continuous_deriv_one a b ω i).continuousAt)
    (fun i => tidalSixBasis_left hχ0 a b ω i)
    (fun i => tidalSixBasis_right hχ1 hab ω i) hneg

/-- The cutoff and dimensionless frequency are parameters fixed before
computing any Jacobi solution. δ<1/2 gives a nonempty unit plateau. -/
theorem c2_null_pair_of_prescribedTidalSixMatrix_neg
    (hdim : Module.finrank ℝ E = 4)
    {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E} {e : Fin 2 → ℝ → E}
    (hF : S.IsNullFrameAlong γ l e I) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ I) (δ ω : ℝ) (_hδ : 0 < δ) (_hδ' : δ < 1 / 2)
    (hneg : ∃ c : TidalSix → ℝ,
      c ⬝ᵥ (tidalSixMatrix (S.tidalA γ e) (tidalEndpointCutoff δ) a b ω *ᵥ c) < 0) :
    ∃ t ∈ Ioc a b, S.IsConjugateAlong γ I a t :=
  c2_null_pair_of_tidalSixMatrix_neg hdim hF hab hsub
    (tidalEndpointCutoff_contDiff δ) (tidalEndpointCutoff_zero δ)
    (tidalEndpointCutoff_one δ) ω hneg

end LorentzSpacetimeC2
end SingularityLab.Geometry
