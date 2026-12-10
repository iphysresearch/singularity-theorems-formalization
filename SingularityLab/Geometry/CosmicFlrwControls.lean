import SingularityLab.Geometry.CosmicFlrwRigidity
import SingularityLab.Geometry.FlrwCausal

/-!
# SG-14 D: controls and scope

* **Positive control `a ≡ 1`.**  The actual metric reads componentwise as the Minkowski form
  `Minkowski.eta` (`one_g_eq_eta`, proved from both explicit formulas, not by identifying the two
  structures).  The comoving line `G₀` is an actual complete maximal future unit timelike geodesic
  (`one_line`); `New = TimelikePlateauAverage ∧ NullHalfLinePlateauAverage` holds (`one_new`,
  from the actual vanishing Ricci tensor), while the original causal genericity fails
  (`one_not_causalGeneric`).
* **Negative control `a = exp`.**  The actual complete comoving line `G₀` has actual
  `Ric(G₀′, G₀′) ≡ −3` (`exp_ricA_line`).  Independent weighted-integral evidence:
  `Q_{−3}(t₀, R) ≤ −6R` for `R > 0` (`plateauQ_negThree_le`: plateau `= 1` on the centre of length
  `2R`, the outer weight is non-negative), hence `¬ PlateauAverageNonneg (−3)`
  (`not_plateauAverage_negThree`) and `¬ TimelikePlateauAverage` directly (`exp_not_TPA`).  The
  main iff gives the same through `exp_not_const` (`exp_not_TPA_via_iff`).
* **SG-13 scope.**  The SG-13 proper clock `Flrw.clock = −e^{τ}` takes exactly the values
  `(−∞, 0)` (`sg13_clock_range`, from the old `Flrw.clock_neg`), and the SG-13 model has no
  complete future timelike geodesic (old `Flrw.no_complete_future_timelike_geodesic`); its `τ ∈ ℝ`
  is a log-time with lapse `e^{τ}`, not a full-line proper time, so it is not an input of the main
  theorem, whereas every `S_a` has complete comoving lines (`sg13_scope`).  No coordinate
  isomorphism between the two models is claimed.
* `sg14_package`: the summary of the main theorem, the exclusion and the actual comoving lines.
-/

set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry

namespace CosmicFlrw

open ContinuousLinearMap Set MatrixODE
open Minkowski (E4 ev)
open PlaneWave (chartAt_apply vel_eq)
open Flrw (sdot)

/-! ### Positive control `a ≡ 1` -/

/-- The actual metric for `a ≡ 1` reads as the Minkowski form, component by component. -/
theorem one_g_eq_eta (z V W : E4) : g (fun _ => (1 : ℝ)) z V W = Minkowski.eta V W := by
  rw [g_apply, Minkowski.eta_apply]
  simp only [sdot, one_pow, one_mul]
  ring

theorem one_line :
    (spacetime (fun _ => (1 : ℝ)) contDiff_const fun _ => one_pos).IsMaximalSpacetimeGeodesic
        (line 0) univ ∧
      ∀ s, (spacetime (fun _ => (1 : ℝ)) contDiff_const fun _ => one_pos).TCone (line 0 s)
          (vel (line 0) s) ∧
        (spacetime (fun _ => (1 : ℝ)) contDiff_const fun _ => one_pos).gA (line 0) (vel (line 0))
          (vel (line 0)) s = -1 :=
  ⟨line_maximal _ _ 0, line_unit _ _ 0⟩

theorem one_const : ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, (fun _ : ℝ => (1 : ℝ)) t = c :=
  ⟨1, one_pos, fun _ => rfl⟩

/-- **`New` holds for `a ≡ 1`** (actual vanishing Ricci tensor). -/
theorem one_new :
    (spacetime (fun _ => (1 : ℝ)) contDiff_const fun _ => one_pos).TimelikePlateauAverage ∧
      (spacetime (fun _ => (1 : ℝ)) contDiff_const fun _ => one_pos).NullHalfLinePlateauAverage := by
  refine ⟨(timelikePlateauAverage_iff _ _).2 one_const, ?_⟩
  refine LorentzSpacetime.NullRicciConvergence.nullHalfLinePlateauAverage fun x v _ _ => ?_
  rw [met_ricci_eq_zero_of_const _ _ one_const]

/-- **The original causal genericity fails for `a ≡ 1`.** -/
theorem one_not_causalGeneric :
    ¬ (spacetime (fun _ => (1 : ℝ)) contDiff_const fun _ => one_pos).CausalGeneric := fun h =>
  not_TPA_and_causalGeneric _ _ ⟨one_new.1, h⟩

/-! ### Negative control `a = exp` -/

/-- The actual Ricci term along the complete comoving line `G₀` of `a = exp` is `−3`. -/
theorem exp_ricA_line :
    (spacetime Real.exp Real.contDiff_exp Real.exp_pos).ricA (line 0) = fun _ => -3 := by
  funext s
  rw [ricA_line, Real.deriv_exp, Real.deriv_exp, div_self (Real.exp_pos s).ne']
  ring

/-- **Weighted-integral evidence**: `Q_{−3}(t₀, R) ≤ −6R` for `R > 0`. -/
theorem plateauQ_negThree_le (t₀ R : ℝ) (hR : 0 < R) :
    plateauQ (fun _ => (-3 : ℝ)) t₀ R ≤ -6 * R := by
  have hc : Continuous fun t => bumpAt t₀ R t ^ 2 := (continuous_bumpAt t₀ R).pow 2
  have h1 : ∫ t in (t₀ - R)..(t₀ + R), bumpAt t₀ R t ^ 2 = 2 * R := by
    have e : ∫ t in (t₀ - R)..(t₀ + R), bumpAt t₀ R t ^ 2 =
        ∫ _ in (t₀ - R)..(t₀ + R), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith)] at ht
      have h : |t - t₀| ≤ R := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp [bumpAt_eq_one hR h]
    rw [e, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have h2 : ∫ t in (t₀ - R)..(t₀ + R), bumpAt t₀ R t ^ 2 ≤
      ∫ t in (t₀ - 2 * R)..(t₀ + 2 * R), bumpAt t₀ R t ^ 2 :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun t => sq_nonneg _) (hc.intervalIntegrable _ _)
  have h3 : plateauQ (fun _ => (-3 : ℝ)) t₀ R =
      -3 * ∫ t in (t₀ - 2 * R)..(t₀ + 2 * R), bumpAt t₀ R t ^ 2 := by
    rw [plateauQ, intervalIntegral.integral_mul_const]
    ring
  rw [h3]
  linarith

theorem not_plateauAverage_negThree : ¬ PlateauAverageNonneg fun _ => (-3 : ℝ) := fun h => by
  obtain ⟨R₀, hR₀, hR⟩ := h 0 1 one_pos
  have h1 := hR R₀ le_rfl
  have h2 := plateauQ_negThree_le 0 R₀ (by linarith)
  linarith

/-- **Direct failure of the average for `a = exp`** on the actual complete line `G₀`. -/
theorem exp_not_TPA :
    ¬ (spacetime Real.exp Real.contDiff_exp Real.exp_pos).TimelikePlateauAverage := fun h => by
  have h1 := h (line 0) (line_geodesic _ _ 0) fun s => (line_unit _ _ 0 s).1
  rw [exp_ricA_line] at h1
  exact not_plateauAverage_negThree h1

theorem exp_not_const : ¬ ∃ c : ℝ, 0 < c ∧ ∀ t, Real.exp t = c := by
  rintro ⟨c, -, hc⟩
  have h := Real.exp_injective ((hc 0).trans (hc 1).symm)
  norm_num at h

/-- The same failure through the main iff. -/
theorem exp_not_TPA_via_iff :
    ¬ (spacetime Real.exp Real.contDiff_exp Real.exp_pos).TimelikePlateauAverage := fun h =>
  exp_not_const ((timelikePlateauAverage_iff _ _).1 h)

/-! ### SG-13 scope -/

/-- The SG-13 proper clock `T = −e^{τ}` takes exactly the values `(−∞, 0)`. -/
theorem sg13_clock_range : range Flrw.clock = Iio 0 := by
  ext T
  constructor
  · rintro ⟨x, rfl⟩
    exact Flrw.clock_neg x
  · intro hT
    have hT' : T < 0 := hT
    refine ⟨![Real.log (-T), 0, 0, 0], ?_⟩
    simp only [Flrw.clock, Matrix.cons_val_zero]
    rw [Real.exp_log (neg_pos.2 hT'), neg_neg]

theorem sg13_scope :
    range Flrw.clock = Iio 0 ∧
      (¬ ∃ G : ℝ → E4, Flrw.spacetime.IsSpacetimeGeodesic G univ ∧
        ∀ t, Flrw.spacetime.TCone (G t) (vel G t)) ∧
      ∀ (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t),
        ∃ G : ℝ → E4, (spacetime a ha hpos).IsMaximalSpacetimeGeodesic G univ ∧
          ∀ t, (spacetime a ha hpos).TCone (G t) (vel G t) :=
  ⟨sg13_clock_range, Flrw.no_complete_future_timelike_geodesic, fun _ ha hpos =>
    ⟨line 0, line_maximal ha hpos 0, fun t => (line_unit ha hpos 0 t).1⟩⟩

/-! ### Summary -/

/-- **SG-14 summary** for an arbitrary smooth positive scale: the main iff, the exclusion through
the original genericity, and the actual complete comoving test lines with their Ricci bridge. -/
theorem sg14_package {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    ((spacetime a ha hpos).TimelikePlateauAverage ↔ ∃ c : ℝ, 0 < c ∧ ∀ t, a t = c) ∧
      ¬ ((spacetime a ha hpos).TimelikePlateauAverage ∧ (spacetime a ha hpos).CausalGeneric) ∧
      ∀ y : Fin 3 → ℝ, (spacetime a ha hpos).IsMaximalSpacetimeGeodesic (line y) univ ∧
        (∀ s, (spacetime a ha hpos).TCone (line y s) (vel (line y) s) ∧
          (spacetime a ha hpos).gA (line y) (vel (line y)) (vel (line y)) s = -1) ∧
        ∀ s, (spacetime a ha hpos).ricA (line y) s = -3 * (deriv (deriv a) s / a s) :=
  ⟨timelikePlateauAverage_iff ha hpos, not_TPA_and_causalGeneric ha hpos, fun y =>
    ⟨line_maximal ha hpos y, line_unit ha hpos y, ricA_line ha hpos y⟩⟩

end CosmicFlrw

end SingularityLab.Geometry
