import SingularityLab.MatrixODE.TidalHarmonicTests

set_option autoImplicit false
noncomputable section
namespace SingularityLab.MatrixODE
open Matrix Set MeasureTheory intervalIntegral

/-- Equality of the whole dimensionless parameter functions under the affine map. -/
theorem tidalUnitParameter_comp_affine {α a b : ℝ} (hα : α ≠ 0) (hab : a < b)
    (β t : ℝ) :
    tidalUnitParameter (α*a+β) (α*b+β) (α*t+β) = tidalUnitParameter a b t := by
  have hn : b-a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hlen : (α*b+β)-(α*a+β) = α*(b-a) := by ring
  unfold tidalUnitParameter
  rw [hlen]
  field_simp [hα, hn] <;> ring

theorem tidalSixBasis_comp_affine {α a b : ℝ} (hα : α ≠ 0) (hab : a < b)
    (χ : ℝ → ℝ) (β ω : ℝ) (i : TidalSix) (t : ℝ) :
    tidalSixBasis χ a b ω i t =
      tidalSixBasis χ (α*a+β) (α*b+β) ω i (α*t+β) := by
  simp only [tidalSixBasis, tidalUnitParameter_comp_affine hα hab]

theorem tidalSixBasisPrime_comp_affine {α a b : ℝ} (hα : α ≠ 0) (hab : a < b)
    (χ χ' : ℝ → ℝ) (β ω : ℝ) (i : TidalSix) (t : ℝ) :
    tidalSixBasisPrime χ χ' a b ω i t =
      α • tidalSixBasisPrime χ χ' (α*a+β) (α*b+β) ω i (α*t+β) := by
  have hn : b-a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hlen : (α*b+β)-(α*a+β) = α*(b-a) := by ring
  simp only [tidalSixBasisPrime, tidalUnitParameter_comp_affine hα hab, smul_smul]
  congr 1
  rw [hlen]
  field_simp [hα, hn] <;> ring

/-- Constant coefficients are unchanged for positive affine parameter orientation. -/
theorem finiteTestField_six_comp_affine {α a b : ℝ} (hα : α ≠ 0) (hab : a < b)
    (χ : ℝ → ℝ) (β ω : ℝ) (c : TidalSix → ℝ) (t : ℝ) :
    finiteTestField (tidalSixBasis χ a b ω) c t =
      finiteTestField (tidalSixBasis χ (α*a+β) (α*b+β) ω) c (α*t+β) := by
  unfold finiteTestField
  exact Finset.sum_congr rfl fun i _ => congrArg (fun v => c i • v)
    (tidalSixBasis_comp_affine hα hab χ β ω i t)

theorem finiteTestField_six_prime_comp_affine {α a b : ℝ} (hα : α ≠ 0) (hab : a < b)
    (χ χ' : ℝ → ℝ) (β ω : ℝ) (c : TidalSix → ℝ) (t : ℝ) :
    finiteTestField (tidalSixBasisPrime χ χ' a b ω) c t =
      α • finiteTestField (tidalSixBasisPrime χ χ' (α*a+β) (α*b+β) ω) c (α*t+β) := by
  unfold finiteTestField
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [tidalSixBasisPrime_comp_affine hα hab χ χ' β ω i t]
  exact smul_comm _ _ _

variable {d : ℕ}
theorem tidalPair_affine_scale (K : Matrix (Fin d) (Fin d) ℝ)
    (v w p q : Fin d → ℝ) (α : ℝ) :
    tidalPair (α^2 • K) v w (α • p) (α • q) = α^2 * tidalPair K v w p q := by
  simp only [tidalPair, Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

section FiniteMatrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Original integrals and signed old window; α≠0 suffices for this intermediate identity. -/
theorem finiteTidalMatrix_comp_affine
    (K : ℝ → Matrix (Fin d) (Fin d) ℝ) (W P : ι → ℝ → Fin d → ℝ)
    {α : ℝ} (hα : α ≠ 0) (β a b : ℝ) :
    finiteTidalMatrix (fun s => α^2 • K (α*s+β))
      (fun i s => W i (α*s+β)) (fun i s => α • P i (α*s+β)) a b =
      α • finiteTidalMatrix K W P (α*a+β) (α*b+β) := by
  ext i j
  let f : ℝ → ℝ := fun t => tidalPair (K t) (W i t) (W j t) (P i t) (P j t)
  change (∫ t in a..b, tidalPair (α^2 • K (α*t+β))
    (W i (α*t+β)) (W j (α*t+β)) (α • P i (α*t+β)) (α • P j (α*t+β))) =
      α * (∫ t in (α*a+β)..(α*b+β), f t)
  calc
    _ = ∫ t in a..b, α^2 * f (α*t+β) :=
      intervalIntegral.integral_congr fun t _ => tidalPair_affine_scale _ _ _ _ _ α
    _ = α^2 * (∫ t in a..b, f (α*t+β)) :=
      intervalIntegral.integral_const_mul _ _
    _ = α^2 * (α⁻¹ * (∫ t in (α*a+β)..(α*b+β), f t)) := by
      simp only [intervalIntegral.integral_comp_mul_add f hα β, smul_eq_mul]
    _ = _ := by field_simp [hα] <;> ring
end FiniteMatrix

/-- The original matrix integrals with the signed old window. -/
theorem tidalSixMatrix_comp_affine
    (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (χ : ℝ → ℝ)
    {α a b : ℝ} (hα : α ≠ 0) (hab : a < b) (β ω : ℝ) :
    tidalSixMatrix (fun s => α^2 • K (α*s+β)) χ a b ω =
      α • tidalSixMatrix K χ (α*a+β) (α*b+β) ω := by
  have hw : tidalSixBasis χ a b ω =
      fun i s => tidalSixBasis χ (α*a+β) (α*b+β) ω i (α*s+β) := by
    funext i s
    exact tidalSixBasis_comp_affine hα hab χ β ω i s
  have hp : tidalSixBasisPrime χ (deriv χ) a b ω =
      fun i s => α • tidalSixBasisPrime χ (deriv χ) (α*a+β) (α*b+β) ω i (α*s+β) := by
    funext i s
    exact tidalSixBasisPrime_comp_affine hα hab χ (deriv χ) β ω i s
  unfold tidalSixMatrix
  rw [hw, hp]
  exact finiteTidalMatrix_comp_affine K _ _ hα β a b


/-- For positive scales both windows ascend and the scalar factor is |α|=α. -/
theorem tidalSixMatrix_comp_affine_pos
    (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (χ : ℝ → ℝ)
    {α a b : ℝ} (hα : 0 < α) (hab : a < b) (β ω : ℝ) :
    tidalSixMatrix (fun s => α^2 • K (α*s+β)) χ a b ω =
      α • tidalSixMatrix K χ (α*a+β) (α*b+β) ω :=
  tidalSixMatrix_comp_affine K χ hα.ne' hab β ω

end SingularityLab.MatrixODE
