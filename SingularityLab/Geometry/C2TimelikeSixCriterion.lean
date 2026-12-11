import SingularityLab.Geometry.C2FiniteTimelikeTidalConjugate
import SingularityLab.MatrixODE.TidalHarmonicTests

/-! The original six integrals embedded into a genuine three-dimensional timelike normal Jacobi system, without a Riemann-invariant plane assumption. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.MatrixODE
open Matrix Set

def twoIntoThree (v : Fin 2 → ℝ) : Fin 3 → ℝ := ![v 0, v 1, 0]

def principalTwo (K : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => K i.castSucc j.castSucc

@[simp] theorem twoIntoThree_zero : twoIntoThree 0 = 0 := by
  ext i
  fin_cases i <;> simp [twoIntoThree]

theorem continuous_twoIntoThree : Continuous twoIntoThree := by
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [twoIntoThree] <;> fun_prop

/-- The actual componentwise derivative, including the third zero coordinate. -/
theorem hasVDerivAt_twoIntoThree {V : ℝ → Fin 2 → ℝ} {V' : Fin 2 → ℝ} {t : ℝ}
    (hV : HasVDerivAt V V' t) :
    HasVDerivAt (fun s => twoIntoThree (V s)) (twoIntoThree V') t := by
  intro i
  fin_cases i
  · simpa [twoIntoThree] using hV 0
  · simpa [twoIntoThree] using hV 1
  · simpa [twoIntoThree] using hasDerivAt_const t (0 : ℝ)

/-- Actual bilinear density: all mixed third-coordinate terms vanish algebraically. -/
theorem tidalPair_twoIntoThree (K : Matrix (Fin 3) (Fin 3) ℝ)
    (v w p q : Fin 2 → ℝ) :
    tidalPair K (twoIntoThree v) (twoIntoThree w) (twoIntoThree p) (twoIntoThree q) =
      tidalPair (principalTwo K) v w p q := by
  simp [tidalPair, twoIntoThree, principalTwo, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Fin.sum_univ_two, Matrix.of_apply]

/-- Integrate pointwise equality of the ORIGINAL densities, not a redefinition of M. -/
theorem finiteTidalMatrix_twoIntoThree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (φ φ' : ι → ℝ → Fin 2 → ℝ) (a b : ℝ) :
    finiteTidalMatrix K (fun i t => twoIntoThree (φ i t))
      (fun i t => twoIntoThree (φ' i t)) a b =
      finiteTidalMatrix (fun t => principalTwo (K t)) φ φ' a b := by
  ext i j
  exact intervalIntegral.integral_congr fun t _ => tidalPair_twoIntoThree (K t) _ _ _ _

end SingularityLab.MatrixODE

namespace SingularityLab.Geometry.LorentzSpacetimeC2
open Set Matrix MatrixODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

/-- Actual unit TL frame, original γ/I and actual K. No Jacobi/provider input. -/
theorem c2_timelike_pair_of_tidalSixMatrix_principal_neg
    (hdim : Module.finrank ℝ E = 4)
    {γ : ℝ → X} {I : Set ℝ} {e : Fin 3 → ℝ → E}
    (hF : S.IsTimelikeFrameAlong γ e I) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ I) {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 0) (ω : ℝ)
    (hneg : ∃ c : TidalSix → ℝ,
      c ⬝ᵥ (tidalSixMatrix (fun t => principalTwo (S.tidalA γ e t)) χ a b ω *ᵥ c) < 0) :
    ∃ t ∈ Ioc a b, S.IsConjugateAlong γ I a t := by
  have hc1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hd : ∀ s, HasDerivAt χ (deriv χ s) s :=
    fun s => (hc1.differentiable (by simp)).differentiableAt.hasDerivAt
  have hneg3 : ∃ c : TidalSix → ℝ,
      c ⬝ᵥ (finiteTidalMatrix (S.tidalA γ e)
        (fun i t => twoIntoThree (tidalSixBasis χ a b ω i t))
        (fun i t => twoIntoThree (tidalSixBasisPrime χ (deriv χ) a b ω i t)) a b *ᵥ c) < 0 := by
    obtain ⟨c, hc⟩ := hneg
    refine ⟨c, ?_⟩
    rw [finiteTidalMatrix_twoIntoThree]
    exact hc
  exact c2_timelike_pair_of_finiteTidalMatrix_neg hdim hF hab hsub
    (fun i t _ => hasVDerivAt_twoIntoThree (tidalSixBasis_hasDerivAt hd a b ω i t))
    (fun i t _ => continuous_twoIntoThree.continuousAt.comp
      (tidalSixBasisPrime_continuous hχ.continuous hc1.continuous_deriv_one a b ω i).continuousAt)
    (fun i => by rw [tidalSixBasis_left hχ0 a b ω i, twoIntoThree_zero])
    (fun i => by rw [tidalSixBasis_right hχ1 hab ω i, twoIntoThree_zero]) hneg3

end SingularityLab.Geometry.LorentzSpacetimeC2
