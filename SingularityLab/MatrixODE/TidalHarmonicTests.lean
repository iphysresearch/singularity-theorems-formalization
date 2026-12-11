import SingularityLab.MatrixODE.FiniteTidalMatrix
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
Six predetermined tests: two screen coordinate vectors times the scalar
functions 1, cos, sin, with one smooth endpoint cutoff. Frequency and cutoff
are specified in the dimensionless coordinate (t-a)/(b-a), before curvature
or any Jacobi equation is evaluated.
-/
set_option autoImplicit false

namespace SingularityLab.MatrixODE
open Matrix Set

abbrev TidalSix := Fin 3 × Fin 2

theorem tidalSix_card : Fintype.card TidalSix = 6 := by decide

noncomputable def tidalHarmonic (ω : ℝ) (i : Fin 3) (s : ℝ) : ℝ :=
  ![1, Real.cos (ω * s), Real.sin (ω * s)] i

noncomputable def tidalHarmonicPrime (ω : ℝ) (i : Fin 3) (s : ℝ) : ℝ :=
  ![0, -ω * Real.sin (ω * s), ω * Real.cos (ω * s)] i

theorem tidalHarmonic_hasDerivAt (ω : ℝ) (i : Fin 3) (s : ℝ) :
    HasDerivAt (tidalHarmonic ω i) (tidalHarmonicPrime ω i s) s := by
  unfold tidalHarmonic tidalHarmonicPrime
  fin_cases i
  · simpa using hasDerivAt_const s (1 : ℝ)
  · convert (((hasDerivAt_id s).const_mul ω).cos) using 1 <;>
      simp <;> ring
  · convert (((hasDerivAt_id s).const_mul ω).sin) using 1 <;>
      simp <;> ring

theorem tidalHarmonic_contDiff (ω : ℝ) (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (tidalHarmonic ω i) := by
  unfold tidalHarmonic
  fin_cases i <;> dsimp <;> fun_prop

/-- The scale is fixed by the chosen affine interval, not by a Jacobi solution. -/
noncomputable def tidalUnitParameter (a b t : ℝ) : ℝ := (t - a) / (b - a)

/-- One explicit family of smooth endpoint cutoffs. Choose δ>0 in advance. -/
noncomputable def tidalEndpointCutoff (δ s : ℝ) : ℝ :=
  Real.smoothTransition (s / δ) * Real.smoothTransition ((1 - s) / δ)

theorem tidalEndpointCutoff_contDiff (δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (tidalEndpointCutoff δ) := by
  unfold tidalEndpointCutoff
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

@[simp] theorem tidalEndpointCutoff_zero (δ : ℝ) : tidalEndpointCutoff δ 0 = 0 := by
  simp [tidalEndpointCutoff]

@[simp] theorem tidalEndpointCutoff_one (δ : ℝ) : tidalEndpointCutoff δ 1 = 0 := by
  simp [tidalEndpointCutoff]

theorem tidalEndpointCutoff_bounds (δ s : ℝ) :
    0 ≤ tidalEndpointCutoff δ s ∧ tidalEndpointCutoff δ s ≤ 1 := by
  have h₁ := Real.smoothTransition.nonneg (s / δ)
  have h₂ := Real.smoothTransition.nonneg ((1 - s) / δ)
  have h₃ := Real.smoothTransition.le_one (s / δ)
  have h₄ := Real.smoothTransition.le_one ((1 - s) / δ)
  unfold tidalEndpointCutoff
  exact ⟨mul_nonneg h₁ h₂, (mul_le_mul_of_nonneg_right h₃ h₂).trans (by simpa using h₄)⟩

theorem tidalEndpointCutoff_plateau {δ s : ℝ} (hδ : 0 < δ)
    (hs : δ ≤ s ∧ s ≤ 1 - δ) : tidalEndpointCutoff δ s = 1 := by
  unfold tidalEndpointCutoff
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).2 (by linarith)),
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).2 (by linarith)), one_mul]

theorem tidalEndpointCutoff_nonzero {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    tidalEndpointCutoff δ (1 / 2) = 1 :=
  tidalEndpointCutoff_plateau hδ ⟨hδ', by linarith⟩

noncomputable def tidalSixBasis (χ : ℝ → ℝ) (a b ω : ℝ) (i : TidalSix)
    (t : ℝ) : Fin 2 → ℝ :=
  (χ (tidalUnitParameter a b t) * tidalHarmonic ω i.1 (tidalUnitParameter a b t)) •
    Pi.single i.2 1

noncomputable def tidalSixBasisPrime (χ χ' : ℝ → ℝ) (a b ω : ℝ) (i : TidalSix)
    (t : ℝ) : Fin 2 → ℝ :=
  ((χ' (tidalUnitParameter a b t) * tidalHarmonic ω i.1 (tidalUnitParameter a b t) +
    χ (tidalUnitParameter a b t) * tidalHarmonicPrime ω i.1 (tidalUnitParameter a b t)) /
      (b - a)) • Pi.single i.2 1

theorem tidalSixBasis_hasDerivAt {χ χ' : ℝ → ℝ}
    (hχ : ∀ s, HasDerivAt χ (χ' s) s) (a b ω : ℝ) (i : TidalSix) (t : ℝ) :
    HasVDerivAt (tidalSixBasis χ a b ω i) (tidalSixBasisPrime χ χ' a b ω i t) t := by
  unfold tidalSixBasis tidalSixBasisPrime
  have hu : HasDerivAt (tidalUnitParameter a b) ((b - a)⁻¹) t := by
    unfold tidalUnitParameter
    simpa [one_div] using
      ((hasDerivAt_id t).sub_const a).div_const (b - a)
  have h := ((hχ (tidalUnitParameter a b t)).mul
    (tidalHarmonic_hasDerivAt ω i.1 (tidalUnitParameter a b t))).comp t hu
  intro k
  convert h.mul_const ((Pi.single i.2 (1 : ℝ) : Fin 2 → ℝ) k) using 1 <;> rfl

theorem tidalSixBasis_contDiff {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (a b ω : ℝ) (i : TidalSix) :
    ContDiff ℝ (⊤ : ℕ∞) (tidalSixBasis χ a b ω i) := by
  have hu : ContDiff ℝ (⊤ : ℕ∞) (tidalUnitParameter a b) := by
    unfold tidalUnitParameter
    fun_prop
  exact ((hχ.comp hu).mul ((tidalHarmonic_contDiff ω i.1).comp hu)).smul contDiff_const

theorem tidalSixBasis_left {χ : ℝ → ℝ} (hχ : χ 0 = 0) (a b ω : ℝ) (i : TidalSix) :
    tidalSixBasis χ a b ω i a = 0 := by
  simp [tidalSixBasis, tidalUnitParameter, hχ]

theorem tidalSixBasis_right {χ : ℝ → ℝ} (hχ : χ 1 = 0) {a b : ℝ}
    (hab : a < b) (ω : ℝ) (i : TidalSix) : tidalSixBasis χ a b ω i b = 0 := by
  simp [tidalSixBasis, tidalUnitParameter, div_self (sub_ne_zero.mpr hab.ne'), hχ]

theorem tidalSixBasisPrime_continuous {χ χ' : ℝ → ℝ}
    (hχ : Continuous χ) (hχ' : Continuous χ') (a b ω : ℝ) (i : TidalSix) :
    Continuous (tidalSixBasisPrime χ χ' a b ω i) := by
  have hh := (tidalHarmonic_contDiff ω i.1).continuous
  have hp : Continuous (tidalHarmonicPrime ω i.1) := by
    rcases i with ⟨j, k⟩
    unfold tidalHarmonicPrime
    fin_cases j <;> dsimp <;> fun_prop
  unfold tidalSixBasisPrime tidalUnitParameter
  fun_prop

/-- The advertised six by six matrix; all entries are actual finite integrals. -/
noncomputable def tidalSixMatrix (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (χ : ℝ → ℝ) (a b ω : ℝ) : Matrix TidalSix TidalSix ℝ :=
  finiteTidalMatrix K (tidalSixBasis χ a b ω)
    (tidalSixBasisPrime χ (deriv χ) a b ω) a b

theorem tidalSixMatrix_symm {K : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hK : ∀ t, (K t)ᵀ = K t) (χ : ℝ → ℝ) (a b ω : ℝ) :
    (tidalSixMatrix K χ a b ω)ᵀ = tidalSixMatrix K χ a b ω :=
  finiteTidalMatrix_symm hK _ _ _ _

/-- Actual derivative, rather than an independently chosen function. -/
theorem tidalSixMatrix_quadratic {K : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {a b : ℝ}
    (hK : ContinuousOn K (uIcc a b)) (ω : ℝ) (c : TidalSix → ℝ) :
    c ⬝ᵥ (tidalSixMatrix K χ a b ω *ᵥ c) =
      indexForm K (finiteTestField (tidalSixBasis χ a b ω) c)
        (finiteTestField (tidalSixBasisPrime χ (deriv χ) a b ω) c) a b := by
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  exact finiteTidalMatrix_quadratic hK
    (fun i => (tidalSixBasis_contDiff hχ a b ω i).continuous.continuousOn)
    (fun i => (tidalSixBasisPrime_continuous hχ.continuous
      hχ1.continuous_deriv_one a b ω i).continuousOn) c

end SingularityLab.MatrixODE
