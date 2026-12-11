import SingularityLab
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option pp.fullNames true
#check @SingularityLab.Analysis.IndependentEndRicci.Borde1987RepeatedIntervals
#print axioms SingularityLab.Analysis.IndependentEndRicci.Borde1987RepeatedIntervals
#check @SingularityLab.Analysis.IndependentEndRicci.independentIntegral_uniform_negative_gap
#print axioms SingularityLab.Analysis.IndependentEndRicci.independentIntegral_uniform_negative_gap
#check @SingularityLab.Analysis.IndependentEndRicci.not_Borde1987RepeatedIntervals_of_negative_total
#print axioms SingularityLab.Analysis.IndependentEndRicci.not_Borde1987RepeatedIntervals_of_negative_total
#check @SingularityLab.Analysis.IndependentEndRicci.Borde1987RepeatedFutureIntervals
#print axioms SingularityLab.Analysis.IndependentEndRicci.Borde1987RepeatedFutureIntervals
#check @SingularityLab.Analysis.IndependentEndRicci.Borde1987FocusingOneIntegral
#print axioms SingularityLab.Analysis.IndependentEndRicci.Borde1987FocusingOneIntegral
#check @SingularityLab.Analysis.IndependentEndRicci.Borde1987FocusingThreeA
#print axioms SingularityLab.Analysis.IndependentEndRicci.Borde1987FocusingThreeA
#check @SingularityLab.Analysis.IndependentEndRicci.Borde1987FocusingThreeB
#print axioms SingularityLab.Analysis.IndependentEndRicci.Borde1987FocusingThreeB
#check @SingularityLab.Analysis.IndependentEndRicci.intervalIntegral_neg_of_continuous_neg
#print axioms SingularityLab.Analysis.IndependentEndRicci.intervalIntegral_neg_of_continuous_neg
#check @SingularityLab.Analysis.IndependentEndRicci.prefixIntegral_antitone_of_nonpos
#print axioms SingularityLab.Analysis.IndependentEndRicci.prefixIntegral_antitone_of_nonpos
#check @SingularityLab.Analysis.IndependentEndRicci.not_Borde1987FocusingOneIntegral_of_pointwise_neg
#print axioms SingularityLab.Analysis.IndependentEndRicci.not_Borde1987FocusingOneIntegral_of_pointwise_neg
#check @SingularityLab.Analysis.IndependentEndRicci.not_Borde1987FocusingThreeA_of_pointwise_neg
#print axioms SingularityLab.Analysis.IndependentEndRicci.not_Borde1987FocusingThreeA_of_pointwise_neg
#check @SingularityLab.Analysis.IndependentEndRicci.not_Borde1987FocusingThreeB_of_pointwise_neg
#print axioms SingularityLab.Analysis.IndependentEndRicci.not_Borde1987FocusingThreeB_of_pointwise_neg
#check @SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_uniform_negative_gap
#print axioms SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_uniform_negative_gap
#check @SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_not_Borde1987RepeatedIntervals
#print axioms SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_not_Borde1987RepeatedIntervals
#check @SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.Borde1987CompleteMaximalRepeatedNecessary
#print axioms SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.Borde1987CompleteMaximalRepeatedNecessary
#check @SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.not_Borde1987CompleteMaximalRepeatedNecessary
#print axioms SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.not_Borde1987CompleteMaximalRepeatedNecessary
#check @SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_Borde_failure_and_actual_focusing
#print axioms SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_Borde_failure_and_actual_focusing
#check @SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_oriented_ricci
#print axioms SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_oriented_ricci
#check @SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_all_affine_scales_Ricci_neg
#print axioms SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_all_affine_scales_Ricci_neg
#check @SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_all_affine_scales_geodesic
#print axioms SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_all_affine_scales_geodesic
#check @SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_all_affine_scales_Borde_half_failure
#print axioms SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_all_affine_scales_Borde_half_failure
#check @SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_all_starts_both_orientations_Borde_half_failure
#print axioms SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure.negativeNullLine_all_starts_both_orientations_Borde_half_failure
open Set MeasureTheory
open SingularityLab.Analysis.IndependentEndRicci
open SingularityLab.Geometry.RadialWarp
open SingularityLab.Geometry.RadialWarp.ControlProfile
open SingularityLab.Geometry.RadialWarp.G2Strict
open SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure
attribute [local instance] SingularityLab.Geometry.RadialWarp.G2Strict.carrier_nonempty

example {f : ℝ → ℝ} (hf : Integrable f) (hn : (∫ s : ℝ, f s) < 0) :
    ¬ Borde1987RepeatedIntervals f :=
  not_Borde1987RepeatedIntervals_of_negative_total hf hn

example {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ t, f t < 0) (a : ℝ) :
    ¬ Borde1987FocusingOneIntegral f a :=
  not_Borde1987FocusingOneIntegral_of_pointwise_neg hf hn a

example {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ t, f t < 0) (n : ℝ) :
    ¬ Borde1987FocusingThreeA f n :=
  not_Borde1987FocusingThreeA_of_pointwise_neg hf hn n

example {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ t, f t < 0)
    {n : ℝ} (hnpos : 0 < n) : ¬ Borde1987FocusingThreeB f n :=
  not_Borde1987FocusingThreeB_of_pointwise_neg hf hn hnpos

example : ¬ Borde1987CompleteMaximalRepeatedNecessary :=
  not_Borde1987CompleteMaximalRepeatedNecessary

example : ∃ t ∈ Ioc (9 : ℝ) (pulseLength + 11),
    spacetime.toC2.IsConjugateAlong negativeNullLine univ 9 t :=
  negativeNullLine_Borde_failure_and_actual_focusing.2.2.2.2

example (a σ : ℝ) (hσ : σ = 1 ∨ σ = -1) {n : ℝ} (hn : 0 < n) :
    ¬ Borde1987FocusingOneIntegral
        (spacetime.ricA (fun t => negativeNullLine (σ * t + a))) 0 ∧
    ¬ Borde1987FocusingThreeA
        (spacetime.ricA (fun t => negativeNullLine (σ * t + a))) n ∧
    ¬ Borde1987FocusingThreeB
        (spacetime.ricA (fun t => negativeNullLine (σ * t + a))) n :=
  negativeNullLine_all_starts_both_orientations_Borde_half_failure a σ hσ hn

-- The p.353 global theorem requires NCC separately from its other hypotheses.
example : ¬ spacetime.NullRicciConvergence := not_nullRicciConvergence


example (a α start : ℝ) (hα : α ≠ 0) {n : ℝ} (hn : 0 < n) :
    ¬ Borde1987FocusingOneIntegral
        (spacetime.ricA (fun t => negativeNullLine (α * t + a))) start ∧
    ¬ Borde1987FocusingThreeA
        (spacetime.ricA (fun t => negativeNullLine (α * t + a))) n ∧
    ¬ Borde1987FocusingThreeB
        (spacetime.ricA (fun t => negativeNullLine (α * t + a))) n :=
  negativeNullLine_all_affine_scales_Borde_half_failure a α start hα hn

