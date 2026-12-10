import SingularityLab.MatrixODE.RotatingFinitePulse

/-!
ALL fixed unit screen directions and ALL smooth compact scalar tests for
the actual finite-pulse profile. Integrability is established independently
of the sign; no zero value of a nonintegrable Bochner integral is used.
-/
set_option autoImplicit false
namespace SingularityLab.MatrixODE
open Matrix Set MeasureTheory

theorem tidalFixedIndex_integrable {d : ℕ} {K : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hK : Continuous K) (e : Fin d → ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcf : HasCompactSupport f) :
    Integrable (fun t => indexIntegrand (K t) (f t • e) (deriv f t • e)) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hc : HasCompactSupport (fun t => indexIntegrand (K t)
      (f t • e) (deriv f t • e)) := hcf.mono' (by
    intro t ht
    by_contra hn
    apply ht
    simp [indexIntegrand, image_eq_zero_of_notMem_tsupport hn, deriv_of_notMem_tsupport hn])
  have hf' : Continuous (deriv f) := hf1.continuous_deriv_one
  have hf0 : Continuous f := hf.continuous
  have hg : Continuous (fun t => indexIntegrand (K t) (f t • e) (deriv f t • e)) := by
    unfold indexIntegrand Matrix.mulVec dotProduct
    fun_prop
  exact hg.integrable_of_hasCompactSupport hc

theorem rotatingPulse_fixed_density (L : ℝ) (e : Fin 2 → ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (t : ℝ) :
    indexIntegrand (rotatingPulseK L t) (f t • e) (deriv f t • e) =
      indexIntegrand (rotatingK t) ((rotatingPulseA L t * f t) • e)
        (deriv (fun s => rotatingPulseA L s * f s) t • e) +
      indexIntegrand 0 ((rotatingPulseB L t * f t) • e)
        (deriv (fun s => rotatingPulseB L s * f s) t • e) :=
  tidalPartition_fixed_density (rotatingK t) e t
    ((rotatingPulseA_contDiff L).differentiable (by simp)).differentiableAt
    ((rotatingPulseB_contDiff L).differentiable (by simp)).differentiableAt
    (hf.differentiable (by simp)).differentiableAt
    (rotatingPulse_partition L t) (rotatingPulse_partition_deriv L t)

theorem rotatingPulse_fixed_integrable (L : ℝ) (e : Fin 2 → ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcf : HasCompactSupport f) :
    Integrable (fun t => indexIntegrand (rotatingPulseK L t) (f t • e) (deriv f t • e)) :=
  tidalFixedIndex_integrable (rotatingPulseK_continuous L) e hf hcf

theorem rotatingPulse_fixed_fullLine_identity (L : ℝ) (e : Fin 2 → ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcf : HasCompactSupport f) :
    (∫ t : ℝ, indexIntegrand (rotatingPulseK L t) (f t • e) (deriv f t • e)) =
      (∫ t : ℝ, indexIntegrand (rotatingK t) ((rotatingPulseA L t * f t) • e)
        (deriv (fun s => rotatingPulseA L s * f s) t • e)) +
      ∫ t : ℝ, indexIntegrand 0 ((rotatingPulseB L t * f t) • e)
        (deriv (fun s => rotatingPulseB L s * f s) t • e) := by
  have hfa := (rotatingPulseA_contDiff L).mul hf
  have hfb := (rotatingPulseB_contDiff L).mul hf
  have hca : HasCompactSupport (fun t => rotatingPulseA L t * f t) := hcf.mul_left
  have hcb : HasCompactSupport (fun t => rotatingPulseB L t * f t) := hcf.mul_left
  have hIa := rotatingFixedUnit_integrable e hfa hca
  have hIb := tidalFixedIndex_integrable (K := fun _ => (0 : Matrix (Fin 2) (Fin 2) ℝ))
    continuous_const e hfb hcb
  calc
    _ = ∫ t : ℝ, (indexIntegrand (rotatingK t) ((rotatingPulseA L t * f t) • e)
        (deriv (fun s => rotatingPulseA L s * f s) t • e) +
      indexIntegrand 0 ((rotatingPulseB L t * f t) • e)
        (deriv (fun s => rotatingPulseB L s * f s) t • e)) :=
      integral_congr_ae (Filter.Eventually.of_forall (rotatingPulse_fixed_density L e hf))
    _ = _ := integral_add hIa hIb

/-- The universal fixed-direction separation survives the finite pulse. -/
theorem rotatingPulse_fixed_fullLine_nonneg (L : ℝ) {e : Fin 2 → ℝ} (he : e ⬝ᵥ e = 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcf : HasCompactSupport f) :
    0 ≤ ∫ t : ℝ, indexIntegrand (rotatingPulseK L t) (f t • e) (deriv f t • e) := by
  rw [rotatingPulse_fixed_fullLine_identity L e hf hcf]
  have hca : HasCompactSupport (fun t => rotatingPulseA L t * f t) := hcf.mul_left
  have hA := rotatingFixedUnit_fullLine_nonneg he ((rotatingPulseA_contDiff L).mul hf) hca
  have hB : 0 ≤ ∫ t : ℝ, indexIntegrand 0 ((rotatingPulseB L t * f t) • e)
      (deriv (fun s => rotatingPulseB L s * f s) t • e) := by
    apply MeasureTheory.integral_nonneg
    intro t
    simp only [indexIntegrand, Matrix.zero_mulVec, zero_dotProduct, sub_zero,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, he, mul_one, mul_zero, Pi.zero_apply]
    nlinarith [sq_nonneg (deriv (fun s => rotatingPulseB L s * f s) t)]
  exact add_nonneg hA hB

/-- All three separation properties concern this one explicitly defined profile.
This is a MATRIX theorem; an actual Lorentzian realization remains separate. -/
theorem rotatingFinitePulse_separation :
    Integrable (fun t => (rotatingPulseK (200 * Real.pi) t).trace) ∧
    (∫ t : ℝ, (rotatingPulseK (200 * Real.pi) t).trace) < 0 ∧
    (∀ (e : Fin 2 → ℝ), e ⬝ᵥ e = 1 → ∀ (f : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      Integrable (fun t => indexIntegrand (rotatingPulseK (200 * Real.pi) t)
        (f t • e) (deriv f t • e)) ∧
      0 ≤ ∫ t : ℝ, indexIntegrand (rotatingPulseK (200 * Real.pi) t)
        (f t • e) (deriv f t • e)) ∧
    rotatingSixCoefficients ⬝ᵥ (tidalSixMatrix (rotatingPulseK (200 * Real.pi))
      (tidalUnitRampCutoff (200 * Real.pi)) (-1) (200 * Real.pi + 1)
      (2 * (200 * Real.pi + 2)) *ᵥ rotatingSixCoefficients) < 0 := by
  refine ⟨rotatingPulse_trace_integrable _, rotatingPulse_trace_total_neg (by positivity),
    ?_, rotatingPulseSixMatrix_negative⟩
  intro e he f hf hcf
  exact ⟨rotatingPulse_fixed_integrable _ e hf hcf,
    rotatingPulse_fixed_fullLine_nonneg _ he hf hcf⟩

end SingularityLab.MatrixODE
