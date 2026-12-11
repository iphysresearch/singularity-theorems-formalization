import SingularityLab.Geometry.RadialWarpNullRicci
import SingularityLab.Geometry.RadialWarpCollarRicci
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Exact failure of L¹ Ricci on the actual complete null line of the
bare collar background. It has a negative value and an actual right tail
identically 1. This excludes this background from the requested L¹-negative
null witness; it makes no assertion about a future Q/L perturbation. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set Filter Topology MeasureTheory

noncomputable abbrev collarNullCurve : ℝ → Carrier :=
  completeNullCircle collarWarp collarWarp_contDiff (fun t => (collarWarp_bounds t).1)
noncomputable def collarNullRicci (s : ℝ) : ℝ := collarSpacetime.ricA collarNullCurve s
noncomputable def collarNullTailStart : ℝ :=
  nullAffineClock collarWarp collarWarp_contDiff (fun t => (collarWarp_bounds t).1) 1
noncomputable def collarNullZeroParameter : ℝ :=
  nullAffineClock collarWarp collarWarp_contDiff (fun t => (collarWarp_bounds t).1) 0

theorem collarWarp_eventually_one {t : ℝ} (ht : 1 / 2 < t) :
    collarWarp =ᶠ[𝓝 t] (fun _ => 1) := by
  have hn : ∀ᶠ u : ℝ in 𝓝 t, 1 / 2 < u :=
    (isOpen_lt continuous_const continuous_id).mem_nhds ht
  filter_upwards [hn] with u hu
  apply collarWarp_flat
  nlinarith [sq_nonneg (u - 1 / 2)]

theorem collarWarp_tail_jets {t : ℝ} (ht : 1 / 2 < t) :
    collarWarp t = 1 ∧ deriv collarWarp t = 0 ∧ deriv (deriv collarWarp) t = 0 := by
  have he := collarWarp_eventually_one ht
  refine ⟨he.self_of_nhds, ?_, ?_⟩
  · rw [he.deriv_eq]
    simp
  · rw [he.deriv.deriv_eq]
    simp

theorem collarNullRicci_tail {s : ℝ} (hs : collarNullTailStart ≤ s) : collarNullRicci s = 1 := by
  have ht := nullTime_ge_one_on_tail collarWarp_contDiff (fun t => (collarWarp_bounds t).1) hs
  have hj := collarWarp_tail_jets (lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 1) ht)
  unfold collarNullRicci
  change (spacetime collarWarp collarWarp_contDiff
    (nullWarpPositive (fun t => (collarWarp_bounds t).1))).ricA
      (completeNullCircle collarWarp collarWarp_contDiff (fun t => (collarWarp_bounds t).1)) s = 1
  rw [completeNullCircle_ricA_scalar]
  rcases hj with ⟨hA, hP, hB⟩
  norm_num [hA, hP, hB]

theorem collarNullRicci_zero_parameter : collarNullRicci collarNullZeroParameter = -3 := by
  have ht : nullTime collarWarp collarWarp_contDiff (fun t => (collarWarp_bounds t).1)
      collarNullZeroParameter = 0 :=
    (nullAffineClock collarWarp collarWarp_contDiff (fun t => (collarWarp_bounds t).1)).symm_apply_apply 0
  unfold collarNullRicci
  change (spacetime collarWarp collarWarp_contDiff
    (nullWarpPositive (fun t => (collarWarp_bounds t).1))).ricA
      (completeNullCircle collarWarp collarWarp_contDiff (fun t => (collarWarp_bounds t).1))
        collarNullZeroParameter = -3
  rw [completeNullCircle_ricA_scalar]
  norm_num [ht, collarWarp_zero, collarWarp_deriv_zero, collarWarp_second_zero]

theorem collarNullRicci_not_integrable : ¬ Integrable collarNullRicci volume := by
  intro hi
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ici collarNullTailStart) volume :=
    hi.integrableOn.congr_fun (fun s hs => collarNullRicci_tail hs) measurableSet_Ici
  simpa [MeasureTheory.integrableOn_const_iff] using h1

theorem collarSpacetime_negativeRicciOnCompleteNull :
    P07PlusSpec.P07PlusNegativeRicciOnTestLine collarSpacetime := by
  refine ⟨collarNullCurve, Or.inr ?_, collarNullZeroParameter, ?_⟩
  · exact completeNullCircle_test collarWarp_contDiff (fun t => (collarWarp_bounds t).1)
  · change collarNullRicci collarNullZeroParameter < 0
    rw [collarNullRicci_zero_parameter]
    norm_num

end SingularityLab.Geometry.RadialWarp
