import SingularityLab.MatrixODE.ScalarPicone
import SingularityLab.MatrixODE.RotatingTidalProfile

/-!
Fixed parallel screen directions for the rotating profile. Finite-interval
coercivity is first proved for every phase, then for EVERY real unit vector.
This is still the matrix layer; spacetime realization is separate.
-/
set_option autoImplicit false

namespace SingularityLab.MatrixODE
open Matrix Set MeasureTheory intervalIntegral

noncomputable def rotatingFixedPotential (φ t : ℝ) : ℝ :=
  Real.cos (2 * (t - φ)) - 1 / 5

noncomputable def rotatingUnitVector (φ : ℝ) : Fin 2 → ℝ :=
  ![Real.cos φ, Real.sin φ]

theorem rotatingUnitVector_unit (φ : ℝ) : rotatingUnitVector φ ⬝ᵥ rotatingUnitVector φ = 1 := by
  simp [rotatingUnitVector, dotProduct, Fin.sum_univ_two]
  nlinarith [Real.sin_sq_add_cos_sq φ]

theorem rotatingFixedPotential_eq (φ t : ℝ) :
    (rotatingK t *ᵥ rotatingUnitVector φ) ⬝ᵥ rotatingUnitVector φ =
      rotatingFixedPotential φ t := by
  unfold rotatingFixedPotential
  rw [show (2 : ℝ) * (t - φ) = 2 * t - 2 * φ by ring, Real.cos_sub,
    Real.cos_two_mul φ, Real.sin_two_mul φ]
  simp [rotatingK, rotatingD, rotatingUnitVector, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination -(Real.cos (2 * t) + (1 / 5 : ℝ)) * (Real.sin_sq_add_cos_sq φ)

theorem rotatingUnitVector_exhausts {e : Fin 2 → ℝ} (he : e ⬝ᵥ e = 1) :
    ∃ φ : ℝ, e = rotatingUnitVector φ := by
  have he' : e 0 * e 0 + e 1 * e 1 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two] using he
  let z : ℂ := ⟨e 0, e 1⟩
  have hzq : Complex.normSq z = 1 := by
    simpa [Complex.normSq_apply, z] using he'
  have hzn : ‖z‖ = 1 := by rw [Complex.norm_def, hzq, Real.sqrt_one]
  have hzne : z ≠ 0 := by
    intro hz
    simpa [hz] using hzn
  refine ⟨z.arg, ?_⟩
  ext i
  fin_cases i
  · simpa [rotatingUnitVector, hzn, z] using (Complex.cos_arg hzne).symm
  · simpa [rotatingUnitVector, hzn, z] using (Complex.sin_arg z).symm

theorem rotatingFixedPhase_coercive (φ : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {a b : ℝ} (hab : a ≤ b)
    (hfa : f a = 0) (hfb : f b = 0) :
    (2 / 161 : ℝ) * (∫ t in a..b, (f t) ^ 2) ≤
      ∫ t in a..b, (deriv f t) ^ 2 - rotatingFixedPotential φ t * (f t) ^ 2 := by
  have hu : ∀ t, HasDerivAt (fun s => rotatingSupersolution (s - φ))
      (rotatingSupersolutionPrime (t - φ)) t := fun t => by
    simpa [Function.comp_def] using (rotatingSupersolution_hasDerivAt (t - φ)).comp t
      ((hasDerivAt_id t).sub_const φ)
  have hp : ∀ t, HasDerivAt (fun s => rotatingSupersolutionPrime (s - φ))
      (rotatingSupersolutionSecond (t - φ)) t := fun t => by
    simpa [Function.comp_def] using (rotatingSupersolutionPrime_hasDerivAt (t - φ)).comp t
      ((hasDerivAt_id t).sub_const φ)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hq : Continuous (fun t => rotatingSupersolutionSecond (t - φ)) := by
    unfold rotatingSupersolutionSecond
    fun_prop
  have hk : Continuous (rotatingFixedPotential φ) := by
    unfold rotatingFixedPotential
    fun_prop
  refine scalar_index_coercive hu hp
    (fun t => (hf1.differentiable (by simp)).differentiableAt.hasDerivAt)
    (fun t => rotatingSupersolution_pos (t - φ)) hq hk hf1.continuous_deriv_one
    hab hfa hfb ?_
  intro t _
  have hnum : -rotatingSupersolutionSecond (t - φ) -
      rotatingFixedPotential φ t * rotatingSupersolution (t - φ) = rotatingResidual (t - φ) := by
    unfold rotatingFixedPotential rotatingResidual
    ring
  rw [hnum]
  exact rotatingResidual_ratio_lower (t - φ)

/-- Every fixed parallel UNIT direction, not just the two coordinate axes. -/
theorem rotatingFixedUnit_coercive {e : Fin 2 → ℝ} (he : e ⬝ᵥ e = 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {a b : ℝ}
    (hab : a ≤ b) (hfa : f a = 0) (hfb : f b = 0) :
    (2 / 161 : ℝ) * (∫ t in a..b, (f t) ^ 2) ≤
      indexForm rotatingK (fun t => f t • e) (fun t => deriv f t • e) a b := by
  obtain ⟨φ, rfl⟩ := rotatingUnitVector_exhausts he
  have hidx : indexForm rotatingK (fun t => f t • rotatingUnitVector φ)
      (fun t => deriv f t • rotatingUnitVector φ) a b =
      ∫ t in a..b, (deriv f t) ^ 2 - rotatingFixedPotential φ t * (f t) ^ 2 := by
    unfold indexForm
    apply integral_congr
    intro t _
    simp only [indexIntegrand, smul_dotProduct, dotProduct_smul, Matrix.mulVec_smul,
      smul_eq_mul, rotatingUnitVector_unit, rotatingFixedPotential_eq]
    ring
  rw [hidx]
  exact rotatingFixedPhase_coercive φ hf hab hfa hfb

theorem rotatingFixedUnit_nonneg {e : Fin 2 → ℝ} (he : e ⬝ᵥ e = 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {a b : ℝ}
    (hab : a ≤ b) (hfa : f a = 0) (hfb : f b = 0) :
    0 ≤ indexForm rotatingK (fun t => f t • e) (fun t => deriv f t • e) a b := by
  have hsq : 0 ≤ ∫ t in a..b, (f t) ^ 2 := integral_nonneg hab fun t _ => sq_nonneg (f t)
  exact (mul_nonneg (by norm_num) hsq).trans (rotatingFixedUnit_coercive he hf hab hfa hfb)

/-- All C-infinity compactly supported tests on the WHOLE real line. -/
theorem rotatingFixedUnit_fullLine_coercive {e : Fin 2 → ℝ} (he : e ⬝ᵥ e = 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcf : HasCompactSupport f) :
    (2 / 161 : ℝ) * (∫ t : ℝ, (f t) ^ 2) ≤
      ∫ t : ℝ, indexIntegrand (rotatingK t) (f t • e) (deriv f t • e) := by
  obtain ⟨a, ha⟩ := hcf.isCompact.bddBelow
  obtain ⟨b, hb⟩ := hcf.isCompact.bddAbove
  let A : ℝ := a - 1
  let B : ℝ := max a b + 1
  have hAB : A ≤ B := by dsimp [A, B]; linarith [le_max_left a b]
  have hA : A ∉ tsupport f := by
    intro h
    have := ha h
    dsimp [A] at this
    linarith
  have hB : B ∉ tsupport f := by
    intro h
    have := hb h
    dsimp [B] at this
    linarith [le_max_right a b]
  have hs : tsupport f ⊆ Ioc A B := by
    intro t ht
    have h₁ := ha ht
    have h₂ := hb ht
    dsimp [A, B]
    exact ⟨by linarith, by linarith [le_max_right a b]⟩
  have hidx : Function.support (fun t => indexIntegrand (rotatingK t)
      (f t • e) (deriv f t • e)) ⊆ Ioc A B := by
    intro t ht
    apply hs
    by_contra hn
    have h₀ := image_eq_zero_of_notMem_tsupport hn
    have h₁ := deriv_of_notMem_tsupport hn
    apply ht
    simp [indexIntegrand, h₀, h₁]
  have hsq : Function.support (fun t => (f t) ^ 2) ⊆ Ioc A B := by
    intro t ht
    apply hs
    by_contra hn
    apply ht
    simp [image_eq_zero_of_notMem_tsupport hn]
  have hbound := rotatingFixedUnit_coercive he hf hAB
    (image_eq_zero_of_notMem_tsupport hA) (image_eq_zero_of_notMem_tsupport hB)
  unfold indexForm at hbound
  rw [integral_eq_integral_of_support_subset hsq,
    integral_eq_integral_of_support_subset hidx] at hbound
  exact hbound

theorem rotatingFixedUnit_fullLine_nonneg {e : Fin 2 → ℝ} (he : e ⬝ᵥ e = 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcf : HasCompactSupport f) :
    0 ≤ ∫ t : ℝ, indexIntegrand (rotatingK t) (f t • e) (deriv f t • e) := by
  have hsq : 0 ≤ ∫ t : ℝ, (f t) ^ 2 := MeasureTheory.integral_nonneg fun t => sq_nonneg (f t)
  exact (mul_nonneg (by norm_num) hsq).trans (rotatingFixedUnit_fullLine_coercive he hf hcf)

/-- These compactly supported index densities really are integrable. -/
theorem rotatingFixedUnit_integrable (e : Fin 2 → ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcf : HasCompactSupport f) :
    Integrable (fun t => indexIntegrand (rotatingK t) (f t • e) (deriv f t • e)) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hc : HasCompactSupport (fun t => indexIntegrand (rotatingK t)
      (f t • e) (deriv f t • e)) := hcf.mono' (by
    intro t ht
    by_contra hn
    apply ht
    simp [indexIntegrand, image_eq_zero_of_notMem_tsupport hn, deriv_of_notMem_tsupport hn])
  have hf' : Continuous (deriv f) := hf1.continuous_deriv_one
  have hf0 : Continuous f := hf.continuous
  have hk : Continuous rotatingK := by
    unfold rotatingK rotatingD
    fun_prop
  have hg : Continuous (fun t => indexIntegrand (rotatingK t)
      (f t • e) (deriv f t • e)) := by
    unfold indexIntegrand Matrix.mulVec dotProduct
    fun_prop
  exact hg.integrable_of_hasCompactSupport hc

theorem rotatingFixedUnit_fullLine_pos {e : Fin 2 → ℝ} (he : e ⬝ᵥ e = 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcf : HasCompactSupport f)
    (hne : f ≠ 0) :
    0 < ∫ t : ℝ, indexIntegrand (rotatingK t) (f t • e) (deriv f t • e) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  have hs : HasCompactSupport (fun t => (f t) ^ 2) := by
    simpa [Function.comp_def] using
      hcf.comp_left (g := fun y : ℝ => y ^ 2) (by norm_num)
  have hpos : 0 < ∫ t : ℝ, (f t) ^ 2 :=
    (hf.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero hs
      (fun t => sq_nonneg (f t)) (pow_ne_zero 2 hx)
  exact (mul_pos (by norm_num) hpos).trans_le (rotatingFixedUnit_fullLine_coercive he hf hcf)

end SingularityLab.MatrixODE
