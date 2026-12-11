import SingularityLab.Geometry.RadialWarpLiteratureFailures

/-! Borde 1987, printed p.347, Focusing theorem 2: the repeated two-interval
condition, with independent truncation endpoints and its non-strict lower bound.
The source PDF's printed p.347 is physical PDF page 6. This file refutes this
specific sufficient premise, not the existence of conjugate points. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section

namespace SingularityLab.Analysis.IndependentEndRicci
open Set Filter Topology MeasureTheory

/-- Closed intervals of uniformly positive length, arbitrarily far on both sides.
The length bound may depend on epsilon but precedes both location quantifiers.
Every pair of endpoints selected in the two intervals obeys the lower bound. -/
def Borde1987RepeatedIntervals (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧
    ∀ t₁ t₂ : ℝ, t₁ < t₂ →
      ∃ a₁ b₁ a₂ b₂ : ℝ,
        a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧ b₁ < t₁ ∧ t₂ < a₂ ∧
          b ≤ b₁ - a₁ ∧ b ≤ b₂ - a₂ ∧
            ∀ u ∈ Icc a₁ b₁, ∀ v ∈ Icc a₂ b₂, -ε ≤ ∫ s in u..v, f s

/-- A genuine independent-end estimate. All endpoints outside the two cutoffs
give a strictly negative integral; no symmetric-endpoint restriction is used. -/
theorem independentIntegral_uniform_negative_gap {f : ℝ → ℝ}
    (hf : Integrable f) (hneg : (∫ s : ℝ, f s) < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε = -(∫ s : ℝ, f s) / 4 ∧
      ∃ R : ℝ, 0 < R ∧
        ∀ u v : ℝ, u ≤ -R → R ≤ v → (∫ s in u..v, f s) < -ε := by
  let ε : ℝ := -(∫ s : ℝ, f s) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hlim : (∫ s : ℝ, f s) < -ε := by dsimp [ε]; linarith
  have hev : ∀ᶠ p in independentEnds, independentIntegral f p < -ε :=
    (independentIntegral_tendsto hf).eventually (eventually_lt_nhds hlim)
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := Filter.eventually_prod_iff.mp hev
  obtain ⟨a, ha⟩ := Filter.eventually_atBot.mp hpa
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp hpb
  let R : ℝ := max |a| |b| + 1
  have hR : 0 < R := by dsimp [R]; have := abs_nonneg a; linarith [le_max_left |a| |b|]
  refine ⟨ε, hε, rfl, R, hR, ?_⟩
  intro u v hu hv
  have hua : u ≤ a := by
    have hma := le_max_left |a| |b|
    have haa := neg_abs_le a
    dsimp [R] at hu
    linarith
  have hbv : b ≤ v := by
    have hmb := le_max_right |a| |b|
    have hbb := le_abs_self b
    dsimp [R] at hv
    linarith
  exact hp (ha u hua) (hb v hbv)

/-- L1 with negative total contradicts the exact repeated-interval lower bound.
The positive interval-length witness is retained in the predicate; the tail
estimate already defeats every possible pair of nonempty closed intervals. -/
theorem not_Borde1987RepeatedIntervals_of_negative_total {f : ℝ → ℝ}
    (hf : Integrable f) (hneg : (∫ s : ℝ, f s) < 0) :
    ¬ Borde1987RepeatedIntervals f := by
  obtain ⟨ε, hε, _, R, hR, htail⟩ := independentIntegral_uniform_negative_gap hf hneg
  intro h
  obtain ⟨b, _, hloc⟩ := h ε hε
  obtain ⟨a₁, b₁, a₂, b₂, hab₁, hab₂, hb₁, ha₂, _, _, hint⟩ :=
    hloc (-R - 1) (R + 1) (by linarith)
  have hlt := htail b₁ a₂ (by linarith) (by linarith)
  have hge := hint b₁ ⟨hab₁, le_rfl⟩ a₂ ⟨le_rfl, hab₂⟩
  exact (not_le_of_gt hlt) hge

/-- The half-line repeated lower bound. `start` is the integration base and
`location` is the bound on the requested interval's position; Focusing 3(b)
uses different values for these two parameters. -/
def Borde1987RepeatedFutureIntervals (f : ℝ → ℝ)
    (start location lower : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧
    ∀ t' : ℝ, location < t' → ∃ a d : ℝ,
      a ≤ d ∧ t' < a ∧ b ≤ d - a ∧
        ∀ t ∈ Icc a d, lower - ε ≤ ∫ s in start..t, f s

/-- Printed pp.345--346, the integral premise of Focusing theorem 1.
The nonpositive initial expansion and its alternative conclusions are separate. -/
def Borde1987FocusingOneIntegral (f : ℝ → ℝ) (start : ℝ) : Prop :=
  Borde1987RepeatedFutureIntervals f start start 0

/-- Printed pp.351--352, Focusing theorem 3(a), including both clauses. -/
def Borde1987FocusingThreeA (f : ℝ → ℝ) (n : ℝ) : Prop :=
  ∃ t₀ t₁ : ℝ, 0 < t₁ ∧ t₁ ≤ t₀ ∧
    (∀ t ∈ Icc 0 t₁, 0 ≤ ∫ s in t..t₀, f s) ∧
    Borde1987RepeatedFutureIntervals f t₀ t₀ (n / t₁)

/-- Printed p.352, Focusing theorem 3(b). The future interval location is t₁,
the integration base is t₀, and the first threshold is positive n/t₁. -/
def Borde1987FocusingThreeB (f : ℝ → ℝ) (n : ℝ) : Prop :=
  ∃ t₀ t₁ : ℝ, 0 < t₁ ∧ t₁ < t₀ ∧
    (∀ t ∈ Icc 0 t₁, n / t₁ ≤ ∫ s in t..t₀, f s) ∧
    Borde1987RepeatedFutureIntervals f t₀ t₁ 0

theorem intervalIntegral_neg_of_continuous_neg {f : ℝ → ℝ}
    (hf : Continuous f) (hneg : ∀ t, f t < 0) {a b : ℝ} (hab : a < b) :
    (∫ s in a..b, f s) < 0 := by
  have hp := intervalIntegral.intervalIntegral_pos_of_pos
    (hf.neg.intervalIntegrable a b) (fun t => neg_pos.mpr (hneg t)) hab
  change 0 < ∫ s in a..b, -f s at hp
  rw [intervalIntegral.integral_neg] at hp
  linarith

theorem prefixIntegral_antitone_of_nonpos {f : ℝ → ℝ}
    (hf : Continuous f) (hneg : ∀ t, f t ≤ 0) (start a b : ℝ) (hab : a ≤ b) :
    (∫ s in start..b, f s) ≤ ∫ s in start..a, f s := by
  have hp := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab
    (fun t => neg_nonneg.mpr (hneg t))
  rw [intervalIntegral.integral_neg] at hp
  have he : (∫ s in start..a, f s) + (∫ s in a..b, f s) =
      ∫ s in start..b, f s := intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable start a) (hf.intervalIntegrable a b)
  linarith

/-- Each half-line is tested on its own prefix integral. No inference from a
negative whole-line total is used in this result. -/
theorem not_Borde1987FocusingOneIntegral_of_pointwise_neg {f : ℝ → ℝ}
    (hf : Continuous f) (hneg : ∀ t, f t < 0) (start : ℝ) :
    ¬ Borde1987FocusingOneIntegral f start := by
  have hI := intervalIntegral_neg_of_continuous_neg hf hneg
    (show start < start + 1 by linarith)
  let ε : ℝ := -(∫ s in start..start + 1, f s) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  intro h
  obtain ⟨b, _, hloc⟩ := h ε hε
  obtain ⟨a, d, had, hsa, _, hbound⟩ := hloc (start + 1) (by linarith)
  have hle := prefixIntegral_antitone_of_nonpos hf (fun t => (hneg t).le)
    start (start + 1) a hsa.le
  have hlow := hbound a ⟨le_rfl, had⟩
  dsimp [ε] at hlow
  linarith

theorem not_Borde1987FocusingThreeA_of_pointwise_neg {f : ℝ → ℝ}
    (hf : Continuous f) (hneg : ∀ t, f t < 0) (n : ℝ) :
    ¬ Borde1987FocusingThreeA f n := by
  rintro ⟨t₀, t₁, ht₁, ht₀, hprefix, _⟩
  exact (not_le_of_gt (intervalIntegral_neg_of_continuous_neg hf hneg
    (show 0 < t₀ by linarith))) (hprefix 0 ⟨le_rfl, ht₁.le⟩)

theorem not_Borde1987FocusingThreeB_of_pointwise_neg {f : ℝ → ℝ}
    (hf : Continuous f) (hneg : ∀ t, f t < 0) {n : ℝ} (hn : 0 < n) :
    ¬ Borde1987FocusingThreeB f n := by
  rintro ⟨t₀, t₁, ht₁, ht₀, hprefix, _⟩
  have hlt := intervalIntegral_neg_of_continuous_neg hf hneg
    (show 0 < t₀ by linarith)
  have hpos := div_pos hn ht₁
  have hge := hprefix 0 ⟨le_rfl, ht₁.le⟩
  linarith

end SingularityLab.Analysis.IndependentEndRicci

namespace SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure
open Set Filter Topology MeasureTheory Matrix MatrixODE ControlProfile
open Minkowski (E4)
open ControlledTube
open SingularityLab.Analysis.IndependentEndRicci
attribute [local instance] carrier_nonempty

/-- The complete negative null line of the actual G2 spacetime, not the G1 wave. -/
theorem negativeNullLine_uniform_negative_gap :
    ∃ ε : ℝ, 0 < ε ∧ ε = -(∫ s : ℝ, spacetime.ricA negativeNullLine s) / 4 ∧
      ∃ R : ℝ, 0 < R ∧
        ∀ u v : ℝ, u ≤ -R → R ≤ v →
          (∫ s in u..v, spacetime.ricA negativeNullLine s) < -ε :=
  independentIntegral_uniform_negative_gap negativeNullLine_ricci_integrable
    negativeNullLine_totalRicci_negative

theorem negativeNullLine_not_Borde1987RepeatedIntervals :
    ¬ Borde1987RepeatedIntervals (spacetime.ricA negativeNullLine) :=
  not_Borde1987RepeatedIntervals_of_negative_total negativeNullLine_ricci_integrable
    negativeNullLine_totalRicci_negative

/-- A necessary complete-causal subclass of the universal repeated-interval
premise. Genericity belongs to the focusing theorem separately. -/
def Borde1987CompleteMaximalRepeatedNecessary : Prop :=
  ∀ G : ℝ → Carrier, spacetime.IsMaximalSpacetimeGeodesic G univ →
    (∀ t, spacetime.CCone (G t) (vel (E := E4) G t)) →
      Borde1987RepeatedIntervals (spacetime.ricA G)

theorem not_Borde1987CompleteMaximalRepeatedNecessary :
    ¬ Borde1987CompleteMaximalRepeatedNecessary := by
  intro h
  exact negativeNullLine_not_Borde1987RepeatedIntervals
    (h negativeNullLine negativeNullLine_maximal negativeNullLine_test.2.1)

/-- Failure of Borde's sufficient integral premise coexists with a preset
negative six-matrix and actual conjugate points on this very same complete line. -/
theorem negativeNullLine_Borde_failure_and_actual_focusing :
    P07PlusSpec.IsCompleteNullLine spacetime negativeNullLine ∧
    spacetime.IsMaximalSpacetimeGeodesic negativeNullLine univ ∧
    ¬ Borde1987RepeatedIntervals (spacetime.ricA negativeNullLine) ∧
    rotatingSixCoefficients ⬝ᵥ
      (tidalSixMatrix (spacetime.toC2.tidalA negativeNullLine
        (nullScreenField collarWarp collarWarp_contDiff warpLower))
        cutoff 9 (pulseLength + 11) frequency *ᵥ rotatingSixCoefficients) < 0 ∧
    ∃ t ∈ Ioc (9 : ℝ) (pulseLength + 11),
      spacetime.toC2.IsConjugateAlong negativeNullLine univ 9 t :=
  ⟨negativeNullLine_test, negativeNullLine_maximal,
    negativeNullLine_not_Borde1987RepeatedIntervals,
    negativeNullLine_sixMatrix_negative, negativeNullLine_actual_conjugate_pair⟩

/-- Actual Ricci of the translated, oriented affine line. This allows every
base point and both signs; negative speed changes the time direction. -/
theorem negativeNullLine_oriented_ricci (a σ s : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    spacetime.ricA (fun t => negativeNullLine (σ * t + a)) s =
      spacetime.ricA negativeNullLine (σ * s + a) := by
  rw [spacetime.ricA_comp_affine]
  rcases hσ with rfl | rfl <;> norm_num

/-- Every nonzero affine scale, with its actual velocity-square factor. -/
theorem negativeNullLine_all_affine_scales_Ricci_neg (a α : ℝ) (hα : α ≠ 0) (s : ℝ) :
    spacetime.ricA (fun t => negativeNullLine (α * t + a)) s < 0 := by
  rw [spacetime.ricA_comp_affine]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hα)
    (negativeNullLine_pointwise_Ricci_neg (α * s + a))

theorem negativeNullLine_all_affine_scales_geodesic (a α : ℝ) (hα : α ≠ 0) :
    spacetime.IsSpacetimeGeodesic (fun t => negativeNullLine (α * t + a)) univ := by
  simpa using negativeNullLine_test.1.comp_affine spacetime hα a

/-- The half-line tests are also false for every nonzero affine scale, not only
the two unit speeds. `start` is a legal half-line origin in the new parameter. -/
theorem negativeNullLine_all_affine_scales_Borde_half_failure
    (a α start : ℝ) (hα : α ≠ 0) {n : ℝ} (hn : 0 < n) :
    ¬ Borde1987FocusingOneIntegral
        (spacetime.ricA (fun t => negativeNullLine (α * t + a))) start ∧
    ¬ Borde1987FocusingThreeA
        (spacetime.ricA (fun t => negativeNullLine (α * t + a))) n ∧
    ¬ Borde1987FocusingThreeB
        (spacetime.ricA (fun t => negativeNullLine (α * t + a))) n := by
  have hc : Continuous (spacetime.ricA negativeNullLine) :=
    spacetime.continuous_ricA_null negativeNullLine_test.1
      (negativeNullLine_test.2.1 0).1 negativeNullLine_test.2.2
  have he : spacetime.ricA (fun t => negativeNullLine (α * t + a)) =
      fun t => α ^ 2 * spacetime.ricA negativeNullLine (α * t + a) :=
    funext fun t => spacetime.ricA_comp_affine negativeNullLine α a t
  have hf : Continuous (spacetime.ricA (fun t => negativeNullLine (α * t + a))) := by
    rw [he]
    exact continuous_const.mul (hc.comp
      (continuous_const.mul continuous_id |>.add continuous_const))
  have hneg := negativeNullLine_all_affine_scales_Ricci_neg a α hα
  exact ⟨not_Borde1987FocusingOneIntegral_of_pointwise_neg hf hneg start,
    not_Borde1987FocusingThreeA_of_pointwise_neg hf hneg n,
    not_Borde1987FocusingThreeB_of_pointwise_neg hf hneg hn⟩

/-- Every start and both time orientations fail the half-line integral triggers.
Continuity is proved for the actual Ricci and the reparametrization is affine. -/
theorem negativeNullLine_all_starts_both_orientations_Borde_half_failure
    (a σ : ℝ) (hσ : σ = 1 ∨ σ = -1) {n : ℝ} (hn : 0 < n) :
    ¬ Borde1987FocusingOneIntegral
        (spacetime.ricA (fun t => negativeNullLine (σ * t + a))) 0 ∧
    ¬ Borde1987FocusingThreeA
        (spacetime.ricA (fun t => negativeNullLine (σ * t + a))) n ∧
    ¬ Borde1987FocusingThreeB
        (spacetime.ricA (fun t => negativeNullLine (σ * t + a))) n := by
  have hc : Continuous (spacetime.ricA negativeNullLine) :=
    spacetime.continuous_ricA_null negativeNullLine_test.1
      (negativeNullLine_test.2.1 0).1 negativeNullLine_test.2.2
  have he : spacetime.ricA (fun t => negativeNullLine (σ * t + a)) =
      fun t => spacetime.ricA negativeNullLine (σ * t + a) :=
    funext fun t => negativeNullLine_oriented_ricci a σ t hσ
  have hf : Continuous (spacetime.ricA (fun t => negativeNullLine (σ * t + a))) := by
    rw [he]
    exact hc.comp (continuous_const.mul continuous_id |>.add continuous_const)
  have hneg : ∀ t, spacetime.ricA (fun t => negativeNullLine (σ * t + a)) t < 0 := by
    intro t
    rw [he]
    exact negativeNullLine_pointwise_Ricci_neg (σ * t + a)
  exact ⟨not_Borde1987FocusingOneIntegral_of_pointwise_neg hf hneg 0,
    not_Borde1987FocusingThreeA_of_pointwise_neg hf hneg n,
    not_Borde1987FocusingThreeB_of_pointwise_neg hf hneg hn⟩

end SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure
