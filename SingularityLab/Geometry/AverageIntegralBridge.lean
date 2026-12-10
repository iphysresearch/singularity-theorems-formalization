import SingularityLab.Geometry.AverageIntegralDomain
import SingularityLab.Geometry.MatterBudgetHP
import SingularityLab.MatrixODE.AverageIntegralLimit

/-!
# SG-16 B/M (space-time layer): the exact L¹ dictionary for every complete test geodesic

For an **arbitrary** current `S : LorentzSpacetime E X` (no fixed model, no type-I, no global chart)
and the *original* quantifier test families (`IsSpacetimeGeodesic G univ`, future timelike /
non-zero future null velocity):

* `timelikePlateauAverage_iff_timelikeRicNonneg` (on `TimelikeRicL1`):
  `TimelikePlateauAverage ↔ ∀ G, 0 ≤ ∫_ℝ Ric(G',G')` — this is an *averaged timelike convergence*
  reading of the geometric integrand, **not** the matter AWEC `∫ T(u,u)`;
* `nullPlateauAverage_iff_nullRicNonneg` (on `NullRicL1`): the geometric full-line ANEC reading;
* `nullHalfLinePlateauAverage_iff_parts` / `_iff_past_le_total`: every start `a` of every null line;
* `new_iff_ricci_integrals`: on the common L¹ domain, the original
  `New = TimelikePlateauAverage ∧ NullHalfLinePlateauAverage` is exactly
  "all timelike totals ≥ 0 ∧ all null past parts ≥ 0 ∧ all null future parts ≥ 0";
* `ricA_eq_zero_of_nullHalf_of_total_eq_zero`: along a line with the null half-line condition and
  zero total, the **Ricci contraction of that line** vanishes at every parameter (continuity of
  `ricA` from the actual null-frame tool `continuous_ricA_null`).  Nothing is concluded about the
  full tidal matrix, Riemann/Weyl or genericity.

Independent matter, full Einstein equation, `κ > 0`, any `Λ` (the cosmological term drops out of
null contractions, by the old pointwise identity `fluxT_eq_ricA_null_pointwise`):
`integrable_ricA_iff_integrable_fluxT_null`, `setIntegral_ricA_eq_kappa_fluxT_null`,
`nullRicL1_iff_nullFluxL1`, `nullPlateauAverage_iff_matterANEC`,
`nullHalfLinePlateauAverage_iff_matterParts`.  The stress is not defined from Ricci.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open MeasureTheory MatrixODE Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]

namespace LorentzSpacetime

variable {S : LorentzSpacetime E X}

/-! ### Geometric bridges -/

/-- **Timelike full-line bridge** on the timelike L¹ domain. -/
theorem timelikePlateauAverage_iff_timelikeRicNonneg (hL1 : S.TimelikeRicL1) :
    S.TimelikePlateauAverage ↔ S.timelikeRicNonneg :=
  forall_congr' fun G => forall_congr' fun hG => forall_congr' fun hT =>
    plateauAverageNonneg_iff (hL1 G hG hT)

/-- **Null full-line bridge** (geometric ANEC reading) on the null L¹ domain. -/
theorem nullPlateauAverage_iff_nullRicNonneg (hL1 : S.NullRicL1) :
    S.NullPlateauAverage ↔ S.nullRicNonneg :=
  forall_congr' fun G => forall_congr' fun hG => forall_congr' fun hC => forall_congr' fun hn =>
    plateauAverageNonneg_iff (hL1 G hG hC hn)

/-- **Null half-line bridge**: every past and future half-line integral, at every start. -/
theorem nullHalfLinePlateauAverage_iff_parts (hL1 : S.NullRicL1) :
    S.NullHalfLinePlateauAverage ↔ S.nullRicPastNonneg ∧ S.nullRicFutureNonneg := by
  constructor
  · intro h
    exact ⟨fun G hG hC hn a => ((twoSidedHalfPlateauAverage_iff (hL1 G hG hC hn)).1
      (h G hG hC hn) a).1, fun G hG hC hn a => ((twoSidedHalfPlateauAverage_iff
      (hL1 G hG hC hn)).1 (h G hG hC hn) a).2⟩
  · rintro ⟨hp, hf⟩ G hG hC hn
    exact (twoSidedHalfPlateauAverage_iff (hL1 G hG hC hn)).2 fun a =>
      ⟨hp G hG hC hn a, hf G hG hC hn a⟩

/-- **Null half-line bridge, primitive form**: `0 ≤ F_G(a) ≤ I_G` for every line and start. -/
theorem nullHalfLinePlateauAverage_iff_past_le_total (hL1 : S.NullRicL1) :
    S.NullHalfLinePlateauAverage ↔
      ∀ G : ℝ → X, S.IsSpacetimeGeodesic G univ → (∀ t, S.CCone (G t) (vel G t)) →
        (∀ t, S.gA G (vel G) (vel G) t = 0) →
          ∀ a : ℝ, 0 ≤ pastPart (S.ricA G) a ∧ pastPart (S.ricA G) a ≤ total (S.ricA G) :=
  forall_congr' fun G => forall_congr' fun hG => forall_congr' fun hC => forall_congr' fun hn =>
    twoSidedHalfPlateauAverage_iff_past_le_total (hL1 G hG hC hn)

/-- **The original `New` on the common L¹ domain**: all timelike totals, all null past parts and
all null future parts are non-negative. -/
theorem new_iff_ricci_integrals (hTL : S.TimelikeRicL1) (hNL : S.NullRicL1) :
    (S.TimelikePlateauAverage ∧ S.NullHalfLinePlateauAverage) ↔
      (S.timelikeRicNonneg ∧ S.nullRicPastNonneg ∧ S.nullRicFutureNonneg) := by
  rw [timelikePlateauAverage_iff_timelikeRicNonneg hTL, nullHalfLinePlateauAverage_iff_parts hNL]

/-- The null half-line condition implies the null full-line integral condition on the L¹ domain
(the converse fails on an actual space-time: `PlaneWave.controlQ_not_nullHalfLinePlateauAverage`). -/
theorem nullHalf_implies_nullRicNonneg (hNL : S.NullRicL1) :
    S.NullHalfLinePlateauAverage → S.nullRicNonneg := fun h =>
  (nullPlateauAverage_iff_nullRicNonneg hNL).1 h.nullPlateauAverage

/-- **Zero total along one actual null line**: with the null half-line condition and
`∫_ℝ Ric(G',G') = 0`, the Ricci contraction **of this line** vanishes at every parameter.
(No conclusion about the tidal matrix, Riemann, Weyl or genericity.) -/
theorem ricA_eq_zero_of_nullHalf_of_total_eq_zero (h : S.NullHalfLinePlateauAverage)
    {G : ℝ → X} (hG : S.IsSpacetimeGeodesic G univ) (hC : ∀ t, S.CCone (G t) (vel G t))
    (hnull : ∀ t, S.gA G (vel G) (vel G) t = 0) (hi : Integrable (S.ricA G) volume)
    (h0 : total (S.ricA G) = 0) : ∀ t : ℝ, S.ricA G t = 0 :=
  (twoSidedHalfPlateauAverage_iff_eq_zero_of_total_eq_zero
    (continuous_ricA_null hG (hC 0).1 hnull) hi h0).1 (h G hG hC hnull)

/-! ### Independent matter, full Einstein equation, `κ > 0` -/

variable {T : StressTensorField (E := E) (X := X)}

theorem ricA_eq_kappa_fluxT {κ Λ : ℝ} (hefe : S.EinsteinEquation T κ Λ) {G : ℝ → X}
    (hnull : ∀ t, S.gA G (vel G) (vel G) t = 0) :
    S.ricA G = fun t => κ * fluxT T G t :=
  funext fun t => (S.fluxT_eq_ricA_null_pointwise hefe hnull t).symm

/-- Along a null curve, `Ric(G',G')` is integrable iff the independent null flux is. -/
theorem integrable_ricA_iff_integrable_fluxT_null {κ Λ : ℝ} (hκ : 0 < κ)
    (hefe : S.EinsteinEquation T κ Λ) {G : ℝ → X} (hnull : ∀ t, S.gA G (vel G) (vel G) t = 0) :
    Integrable (S.ricA G) volume ↔ Integrable (fluxT T G) volume := by
  rw [ricA_eq_kappa_fluxT hefe hnull]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.2 hκ.ne') _

/-- `∫_s Ric(G',G') = κ ∫_s T(G',G')` on every set `s` (an identity of Bochner integrals; every
judgement below carries an explicit L¹ hypothesis). -/
theorem setIntegral_ricA_eq_kappa_fluxT_null {κ Λ : ℝ} (hefe : S.EinsteinEquation T κ Λ)
    {G : ℝ → X} (hnull : ∀ t, S.gA G (vel G) (vel G) t = 0) (s : Set ℝ) :
    ∫ t in s, S.ricA G t = κ * ∫ t in s, fluxT T G t := by
  rw [ricA_eq_kappa_fluxT hefe hnull, integral_const_mul]

/-- The geometric and matter null L¹ domains coincide (κ > 0). -/
theorem nullRicL1_iff_nullFluxL1 {κ Λ : ℝ} (hκ : 0 < κ) (hefe : S.EinsteinEquation T κ Λ) :
    S.NullRicL1 ↔ S.NullFluxL1 T :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hn =>
    integrable_ricA_iff_integrable_fluxT_null hκ hefe hn

/-- **Matter null ANEC dictionary** (full line, matter L¹ domain, κ > 0, any Λ). -/
theorem nullPlateauAverage_iff_matterANEC {κ Λ : ℝ} (hκ : 0 < κ)
    (hefe : S.EinsteinEquation T κ Λ) (hFL : S.NullFluxL1 T) :
    S.NullPlateauAverage ↔ ∀ G : ℝ → X, S.IsSpacetimeGeodesic G univ →
      (∀ t, S.CCone (G t) (vel G t)) → (∀ t, S.gA G (vel G) (vel G) t = 0) →
        0 ≤ total (fluxT T G) := by
  rw [nullPlateauAverage_iff_nullRicNonneg ((nullRicL1_iff_nullFluxL1 hκ hefe).2 hFL)]
  refine forall_congr' fun G => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun hn => ?_
  have h : ∫ t, S.ricA G t = κ * ∫ t, fluxT T G t := by
    rw [ricA_eq_kappa_fluxT hefe hn, integral_const_mul]
  rw [total, total, h]
  exact ⟨fun h' => nonneg_of_mul_nonneg_right h' hκ, fun h' => mul_nonneg hκ.le h'⟩

/-- **Matter null half-line dictionary**: every past and future matter half-line integral. -/
theorem nullHalfLinePlateauAverage_iff_matterParts {κ Λ : ℝ} (hκ : 0 < κ)
    (hefe : S.EinsteinEquation T κ Λ) (hFL : S.NullFluxL1 T) :
    S.NullHalfLinePlateauAverage ↔ ∀ G : ℝ → X, S.IsSpacetimeGeodesic G univ →
      (∀ t, S.CCone (G t) (vel G t)) → (∀ t, S.gA G (vel G) (vel G) t = 0) →
        ∀ a : ℝ, 0 ≤ pastPart (fluxT T G) a ∧ 0 ≤ futurePart (fluxT T G) a := by
  have hNL := (nullRicL1_iff_nullFluxL1 hκ hefe).2 hFL
  have key : ∀ x : ℝ, 0 ≤ κ * x ↔ 0 ≤ x := fun x =>
    ⟨fun h' => nonneg_of_mul_nonneg_right h' hκ, fun h' => mul_nonneg hκ.le h'⟩
  refine forall_congr' fun G => forall_congr' fun hG => forall_congr' fun hC =>
    forall_congr' fun hn => ?_
  rw [twoSidedHalfPlateauAverage_iff (hNL G hG hC hn)]
  refine forall_congr' fun a => ?_
  rw [pastPart, futurePart, pastPart, futurePart, setIntegral_ricA_eq_kappa_fluxT_null hefe hn,
    setIntegral_ricA_eq_kappa_fluxT_null hefe hn, key, key]

end LorentzSpacetime

end SingularityLab.Geometry
