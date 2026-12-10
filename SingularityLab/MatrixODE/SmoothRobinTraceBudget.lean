import SingularityLab.MatrixODE.PlateauBudget
import SingularityLab.MatrixODE.AverageControls

/-! Finite smooth Robin trace tests, with genuine finite integrability and the actual boundary trace. -/

set_option autoImplicit false
noncomputable section
namespace SingularityLab.MatrixODE
open Set Matrix Finset MeasureTheory intervalIntegral

/-- Actual derivative and genuine finite-interval integrability. -/
theorem robinTrace_bump_integrable {ρ : ℝ → ℝ} (hρ : Continuous ρ) (a R : ℝ) :
    IntervalIntegrable (fun t => 2 * (deriv (bumpAt a R) t)^2 -
      ρ t * (bumpAt a R t)^2) volume a (a+2*R) := by
  have hd : deriv (bumpAt a R) = bumpAt' a R :=
    funext fun t => (hasDerivAt_bumpAt a R t).deriv
  rw [hd]
  exact ((continuous_const.mul ((continuous_bumpAt' a R).pow 2)).sub
    (hρ.mul ((continuous_bumpAt a R).pow 2))).intervalIntegrable _ _

/-- Original finite integral equals the EXISTING indexCost; no default-integral shortcut. -/
theorem robinTrace_bump_integral_eq {ρ : ℝ → ℝ} (hρ : Continuous ρ) (a R : ℝ) :
    (∫ t in a..(a+2*R), 2 * (deriv (bumpAt a R) t)^2 -
      ρ t * (bumpAt a R t)^2) = indexCost 2 ρ a R := by
  have heq : (fun t => 2 * (deriv (bumpAt a R) t)^2 - ρ t * (bumpAt a R t)^2) =
      fun t => 2 * (bumpAt' a R t)^2 - (bumpAt a R t)^2 * ρ t := by
    funext t
    rw [(hasDerivAt_bumpAt a R t).deriv]
    ring
  have hI1 : IntervalIntegrable (fun t => (2:ℝ) * (bumpAt' a R t)^2)
      volume a (a+2*R) :=
    (continuous_const.mul ((continuous_bumpAt' a R).pow 2)).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun t => (bumpAt a R t)^2 * ρ t)
      volume a (a+2*R) :=
    (((continuous_bumpAt a R).pow 2).mul hρ).intervalIntegrable _ _
  rw [heq, integral_sub hI1 hI2, intervalIntegral.integral_const_mul, indexCost_two]
  rfl

/-- Every start and every strictly negative contraction admit one finite smooth Robin budget.
Two-sided is the original premise; its forward component alone suffices here. -/
theorem exists_smooth_robin_trace_cutoff {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    (hhalf : TwoSidedHalfPlateauAverage ρ) (a : ℝ) {θ₀ : ℝ} (hθ : θ₀ < 0) :
    ∃ R : ℝ, 0 < R ∧ a < a+2*R ∧ ContDiff ℝ (⊤ : ℕ∞) (bumpAt a R) ∧
      bumpAt a R a = 1 ∧ bumpAt a R (a+2*R) = 0 ∧
      IntervalIntegrable (fun t => 2 * (deriv (bumpAt a R) t)^2 -
        ρ t * (bumpAt a R t)^2) volume a (a+2*R) ∧
      (∫ t in a..(a+2*R), 2 * (deriv (bumpAt a R) t)^2 -
        ρ t * (bumpAt a R t)^2) + θ₀ < 0 := by
  obtain ⟨R, hR, hc⟩ := hhalf.1.plateauFocusingBudget (d := 2) a hθ
  refine ⟨R, hR, by linarith, ?_, bumpAt_eq_one hR (by simp [hR.le]), ?_,
    robinTrace_bump_integrable hρ a R, ?_⟩
  · unfold bumpAt
    exact contDiff_plateau_smooth.comp ((contDiff_id.sub contDiff_const).div_const R)
  · exact bumpAt_eq_zero hR
      (by rw [show a+2*R-a = 2*R by ring, abs_of_pos (by linarith)])
  · rw [robinTrace_bump_integral_eq hρ a R]
    linarith

/-- Exact Robin TRACE negativity selects one of the TWO actual coordinate tests.
Symmetry of B₀ is not needed for this algebra; geometry proves it separately. -/
theorem exists_negative_robin_basis_index {K : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hK : Continuous K) (hhalf : TwoSidedHalfPlateauAverage (fun t => (K t).trace))
    (B₀ : Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ) (hθ : B₀.trace < 0) :
    ∃ R : ℝ, 0 < R ∧ ∃ i : Fin 2,
      indexForm K (fun t => bumpAt a R t • Pi.single i 1)
        (fun t => bumpAt' a R t • Pi.single i 1) a (a+2*R) + B₀ i i < 0 := by
  obtain ⟨R, hR, hc⟩ := hhalf.1.plateauFocusingBudget (d := 2) a hθ
  have hsum : (∑ i : Fin 2,
      (indexForm K (fun t => bumpAt a R t • Pi.single i 1)
        (fun t => bumpAt' a R t • Pi.single i 1) a (a+2*R) + B₀ i i)) < 0 := by
    rw [Finset.sum_add_distrib, sum_indexForm_half_eq_indexCost hR.le hK.continuousOn]
    change indexCost 2 (fun t => (K t).trace) a R + B₀.trace < 0
    linarith
  refine ⟨R, hR, ?_⟩
  by_contra hn
  have hnonneg : ∀ i : Fin 2, 0 ≤ indexForm K (fun t => bumpAt a R t • Pi.single i 1)
      (fun t => bumpAt' a R t • Pi.single i 1) a (a+2*R) + B₀ i i :=
    fun i => le_of_not_gt (fun hi => hn ⟨i, hi⟩)
  have hz := Finset.sum_nonneg (fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) => hnonneg i)
  linarith

end SingularityLab.MatrixODE
