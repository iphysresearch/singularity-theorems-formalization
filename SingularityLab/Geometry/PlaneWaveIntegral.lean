import SingularityLab.Geometry.PlaneWaveControls
import SingularityLab.Geometry.AverageIntegralBridge
import SingularityLab.MatrixODE.PulseControls

/-!
# SG-16 W/A/B (actual plane waves): L¹ along every complete geodesic, `q₃` and `controlQ`

On the actual plane wave `PlaneWave.spacetime q hq` with an integrable smooth profile `q`, the old
`ricA_affine` gives `Ric(G',G')(s) = c² q(c s + b)` along **every** complete geodesic `G`
(not only the axis lines).  `ricA_integrable_total` proves integrability and
`∫_ℝ Ric(G',G') = |c| ∫_ℝ q` in **both** branches: `c = 0` (the integrand is identically `0`) and
`c ≠ 0` (honest affine change of variables `Measure.integral_comp_mul_left` + translation).

**A (`q₃`)**: `plateau3_control` — both L¹ domains, the original `New` (from the general
classification `twoSidedHalf_plateau3` and the old plane-wave bridges), the actual maximal complete
unit timelike `γT` and non-zero null `γN` with `Ric = q₃(0) = −1` at `s = 0`, `¬ RicciConvergence`
read at the point `γN(0)` in the direction `γN'(0)`, and `¬ CausalGeneric` (old parallel null line).

**B (`controlQ`)**: `controlQ_separation` — both L¹ domains, every complete timelike/null total
`= |c|·J ≥ 0`, hence the original `TimelikePlateauAverage` and `NullPlateauAverage` through the
general bridges; but `NullHalfLinePlateauAverage` fails on the actual complete null line `γN`, whose
Ricci contraction is `controlQ` with tail `futurePart · 3 = −J < 0` (limit of the old
`halfQ_controlQ_three`).  `γT`, `γN` are actual maximal complete causal lines, so the separation is
not vacuous; `¬ CausalGeneric` is recorded: these are **not** full-H witnesses and do not close
P-07+.
-/

set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry

namespace PlaneWave

open MeasureTheory Set Filter Topology MatrixODE
open Minkowski (E4)

variable {q : ℝ → ℝ} (hq : ContDiff ℝ (⊤ : ℕ∞) q)

/-! ### Every complete geodesic of a plane wave with integrable profile -/

/-- **Every complete geodesic**: the actual Ricci contraction is `c² q(c s + b)`, integrable, with
total `|c| · total q` (`c = 0` and `c ≠ 0` both covered). -/
theorem ricA_integrable_total (hqi : Integrable q volume) {G : ℝ → E4}
    (hG : (spacetime q hq).IsSpacetimeGeodesic G univ) :
    ∃ c b : ℝ, (∀ s, G s 0 = c * s + b) ∧
      (spacetime q hq).ricA G = (fun s => c ^ 2 * q (c * s + b)) ∧
      Integrable ((spacetime q hq).ricA G) volume ∧
      total ((spacetime q hq).ricA G) = |c| * total q := by
  obtain ⟨c, b, hu, -, hr⟩ := ricA_affine hq hG
  refine ⟨c, b, hu, hr, ?_⟩
  rw [hr]
  by_cases hc : c = 0
  · subst hc
    have h0 : (fun s : ℝ => (0 : ℝ) ^ 2 * q (0 * s + b)) = fun _ => (0 : ℝ) := by
      funext s; simp
    rw [h0, total, abs_zero, zero_mul, integral_zero]
    exact ⟨integrable_zero _ _ _, rfl⟩
  · have hi : Integrable (fun s => q (c * s + b)) volume :=
      (hqi.comp_add_right b).comp_mul_left' hc
    refine ⟨hi.const_mul _, ?_⟩
    have hm := Measure.integral_comp_mul_left (fun x => q (x + b)) c
    rw [total, integral_const_mul, hm, integral_add_right_eq_self (μ := volume) q b, smul_eq_mul,
      total, ← mul_assoc, abs_inv]
    congr 1
    rw [← sq_abs]
    field_simp [abs_ne_zero.2 hc]

/-- Both L¹ domains hold on a plane wave with integrable profile. -/
theorem ricL1 (hqi : Integrable q volume) :
    (spacetime q hq).TimelikeRicL1 ∧ (spacetime q hq).NullRicL1 :=
  ⟨fun _ hG _ => (ricA_integrable_total hq hqi hG).choose_spec.choose_spec.2.2.1,
    fun _ hG _ _ => (ricA_integrable_total hq hqi hG).choose_spec.choose_spec.2.2.1⟩

theorem total_ricA_nonneg (hqi : Integrable q volume) (h : 0 ≤ total q) {G : ℝ → E4}
    (hG : (spacetime q hq).IsSpacetimeGeodesic G univ) :
    0 ≤ total ((spacetime q hq).ricA G) := by
  obtain ⟨c, -, -, -, -, ht⟩ := ricA_integrable_total hq hqi hG
  rw [ht]; exact mul_nonneg (abs_nonneg c) h

/-- Pointwise Ricci convergence fails if the actual null line `γN` sees a negative profile value. -/
theorem not_ricciConvergence_of_neg {t : ℝ} (ht : q t < 0) :
    ¬ (spacetime q hq).RicciConvergence := fun h => by
  have h1 := h (gamN t) (vel gamN t) (gamN_null hq t).1
  change 0 ≤ (spacetime q hq).ricA gamN t at h1
  rw [ricA_gamN] at h1
  linarith

/-! ### A. The three-pulse profile `q₃` -/

theorem plateau3_integrable_ricA {G : ℝ → E4}
    (hG : (spacetime plateau3 contDiff_plateau3).IsSpacetimeGeodesic G univ) :
    Integrable ((spacetime plateau3 contDiff_plateau3).ricA G) volume :=
  (ricA_integrable_total contDiff_plateau3 integrable_plateau3 hG).choose_spec.choose_spec.2.2.1

theorem plateau3_new : (spacetime plateau3 contDiff_plateau3).TimelikePlateauAverage ∧
    (spacetime plateau3 contDiff_plateau3).NullHalfLinePlateauAverage :=
  ⟨timelikePlateauAverage contDiff_plateau3 twoSidedHalf_plateau3,
    nullHalfLinePlateauAverage contDiff_plateau3 twoSidedHalf_plateau3⟩

theorem plateau3_ricA_zero : (spacetime plateau3 contDiff_plateau3).ricA gamT 0 = -1 ∧
    (spacetime plateau3 contDiff_plateau3).ricA gamN 0 = -1 := by
  rw [ricA_gamT, ricA_gamN, plateau3_zero]; exact ⟨rfl, rfl⟩

theorem plateau3_not_ricciConvergence :
    ¬ (spacetime plateau3 contDiff_plateau3).RicciConvergence :=
  not_ricciConvergence_of_neg contDiff_plateau3 (t := 0) (by rw [plateau3_zero]; norm_num)

theorem plateau3_not_causalGeneric : ¬ (spacetime plateau3 contDiff_plateau3).CausalGeneric :=
  not_causalGeneric contDiff_plateau3

/-- **Control A (`q₃`)**: on the same actual plane wave, the L¹ domains, the original `New`, actual
maximal complete unit timelike `γT` / non-zero null `γN` with `Ric = −1` at `s = 0`, `¬ Old`;
and `¬ CausalGeneric` (not a full-H witness). -/
theorem plateau3_control :
    (spacetime plateau3 contDiff_plateau3).TimelikeRicL1 ∧
    (spacetime plateau3 contDiff_plateau3).NullRicL1 ∧
    ((spacetime plateau3 contDiff_plateau3).TimelikePlateauAverage ∧
      (spacetime plateau3 contDiff_plateau3).NullHalfLinePlateauAverage) ∧
    ((spacetime plateau3 contDiff_plateau3).IsMaximalSpacetimeGeodesic gamT univ ∧
      (∀ t, (spacetime plateau3 contDiff_plateau3).TCone (gamT t) (vel gamT t) ∧
        (spacetime plateau3 contDiff_plateau3).gA gamT (vel gamT) (vel gamT) t = -1) ∧
      (spacetime plateau3 contDiff_plateau3).ricA gamT 0 = -1) ∧
    ((spacetime plateau3 contDiff_plateau3).IsMaximalSpacetimeGeodesic gamN univ ∧
      (∀ t, (spacetime plateau3 contDiff_plateau3).CCone (gamN t) (vel gamN t) ∧
        (spacetime plateau3 contDiff_plateau3).gA gamN (vel gamN) (vel gamN) t = 0) ∧
      (spacetime plateau3 contDiff_plateau3).ricA gamN 0 = -1) ∧
    ¬ (spacetime plateau3 contDiff_plateau3).RicciConvergence ∧
    ¬ (spacetime plateau3 contDiff_plateau3).CausalGeneric :=
  ⟨(ricL1 contDiff_plateau3 integrable_plateau3).1, (ricL1 contDiff_plateau3 integrable_plateau3).2,
    plateau3_new,
    ⟨isMaximal_gamT contDiff_plateau3, fun t => ⟨(gamT_timelike contDiff_plateau3 t).1,
      (gamT_timelike contDiff_plateau3 t).2.1⟩, plateau3_ricA_zero.1⟩,
    ⟨isMaximal_gamN contDiff_plateau3, fun t => ⟨(gamN_null contDiff_plateau3 t).1,
      (gamN_null contDiff_plateau3 t).2.1⟩, plateau3_ricA_zero.2⟩,
    plateau3_not_ricciConvergence, plateau3_not_causalGeneric⟩

/-! ### B. The old `controlQ` -/

theorem controlQ_integrable_ricA {G : ℝ → E4}
    (hG : (spacetime controlQ contDiff_controlQ).IsSpacetimeGeodesic G univ) :
    Integrable ((spacetime controlQ contDiff_controlQ).ricA G) volume :=
  (ricA_integrable_total contDiff_controlQ integrable_controlQ hG).choose_spec.choose_spec.2.2.1

theorem controlQ_total_nonneg : 0 ≤ total controlQ := by
  rw [total_controlQ]; exact total_plateau_pos.le

theorem controlQ_ricNonneg : (spacetime controlQ contDiff_controlQ).timelikeRicNonneg ∧
    (spacetime controlQ contDiff_controlQ).nullRicNonneg :=
  ⟨fun _ hG _ => total_ricA_nonneg contDiff_controlQ integrable_controlQ controlQ_total_nonneg hG,
    fun _ hG _ _ => total_ricA_nonneg contDiff_controlQ integrable_controlQ controlQ_total_nonneg hG⟩

/-- The actual full-line conditions, through the general L¹ bridges. -/
theorem controlQ_fullLine : (spacetime controlQ contDiff_controlQ).TimelikePlateauAverage ∧
    (spacetime controlQ contDiff_controlQ).NullPlateauAverage :=
  ⟨(LorentzSpacetime.timelikePlateauAverage_iff_timelikeRicNonneg
      (ricL1 contDiff_controlQ integrable_controlQ).1).2 controlQ_ricNonneg.1,
    (LorentzSpacetime.nullPlateauAverage_iff_nullRicNonneg
      (ricL1 contDiff_controlQ integrable_controlQ).2).2 controlQ_ricNonneg.2⟩

/-- The actual tail of `Ric(γN',γN')` from the start `3` is negative. -/
theorem controlQ_futurePart_ricA_gamN_three :
    futurePart ((spacetime controlQ contDiff_controlQ).ricA gamN) 3 < 0 := by
  rw [show (spacetime controlQ contDiff_controlQ).ricA gamN = controlQ from
    funext (ricA_gamN contDiff_controlQ)]
  exact futurePart_controlQ_three_neg

/-- **The null half-line condition fails on the actual `controlQ` plane wave**, at the actual
complete null line `γN` and the start `3`. -/
theorem controlQ_not_nullHalfLinePlateauAverage :
    ¬ (spacetime controlQ contDiff_controlQ).NullHalfLinePlateauAverage := fun h => by
  have h1 := ((LorentzSpacetime.nullHalfLinePlateauAverage_iff_parts
    (ricL1 contDiff_controlQ integrable_controlQ).2).1 h).2 gamN
    (isMaximal_gamN contDiff_controlQ).1 (fun t => (gamN_null contDiff_controlQ t).1)
    (fun t => (gamN_null contDiff_controlQ t).2.1) 3
  linarith [controlQ_futurePart_ricA_gamN_three]

theorem controlQ_not_causalGeneric : ¬ (spacetime controlQ contDiff_controlQ).CausalGeneric :=
  not_causalGeneric contDiff_controlQ

/-- **Control B (`controlQ`)**: on the same actual plane wave, the L¹ domains, all complete
timelike/null totals non-negative and the original full-line conditions, but not the null
half-line condition; actual maximal complete `γT` (unit timeline) and `γN` (null) exist; and
`¬ CausalGeneric` (not a full-H witness). -/
theorem controlQ_separation :
    (spacetime controlQ contDiff_controlQ).TimelikeRicL1 ∧
    (spacetime controlQ contDiff_controlQ).NullRicL1 ∧
    (spacetime controlQ contDiff_controlQ).timelikeRicNonneg ∧
    (spacetime controlQ contDiff_controlQ).nullRicNonneg ∧
    (spacetime controlQ contDiff_controlQ).TimelikePlateauAverage ∧
    (spacetime controlQ contDiff_controlQ).NullPlateauAverage ∧
    ¬ (spacetime controlQ contDiff_controlQ).NullHalfLinePlateauAverage ∧
    ((spacetime controlQ contDiff_controlQ).IsMaximalSpacetimeGeodesic gamT univ ∧
      ∀ t, (spacetime controlQ contDiff_controlQ).TCone (gamT t) (vel gamT t) ∧
        (spacetime controlQ contDiff_controlQ).gA gamT (vel gamT) (vel gamT) t = -1) ∧
    ((spacetime controlQ contDiff_controlQ).IsMaximalSpacetimeGeodesic gamN univ ∧
      ∀ t, (spacetime controlQ contDiff_controlQ).CCone (gamN t) (vel gamN t) ∧
        (spacetime controlQ contDiff_controlQ).gA gamN (vel gamN) (vel gamN) t = 0) ∧
    ¬ (spacetime controlQ contDiff_controlQ).CausalGeneric :=
  ⟨(ricL1 contDiff_controlQ integrable_controlQ).1, (ricL1 contDiff_controlQ integrable_controlQ).2,
    controlQ_ricNonneg.1, controlQ_ricNonneg.2, controlQ_fullLine.1, controlQ_fullLine.2,
    controlQ_not_nullHalfLinePlateauAverage,
    ⟨isMaximal_gamT contDiff_controlQ, fun t => ⟨(gamT_timelike contDiff_controlQ t).1,
      (gamT_timelike contDiff_controlQ t).2.1⟩⟩,
    ⟨isMaximal_gamN contDiff_controlQ, fun t => ⟨(gamN_null contDiff_controlQ t).1,
      (gamN_null contDiff_controlQ t).2.1⟩⟩,
    controlQ_not_causalGeneric⟩

end PlaneWave

end SingularityLab.Geometry
