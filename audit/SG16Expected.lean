import SingularityLab

/-!
# SG-16: the fixed expected types

Each `example` states the **complete** expected type of an SG-16 target and closes it by an
application of the production theorem (exact-type check, not a name check).

Checkpoint discipline: the statements were elaborated as `example … : Prop := …` in
`scratch/sg16_expected_types.lean` (checkpoint C1, commit `07eee86`, 37 entries) and revised once
(R1, before any space-time/matter/plane-wave proof; scalar T/P/Z entries unchanged): the `New`
dictionary needs the null **future** parts (`nullRicFutureNonneg`; a total ≥ 0 does not give it),
the plane-wave L¹ lemma needs `Integrable q`, matter-side domain `NullFluxL1`, null-line
zero-total rigidity added, controlQ total stated as `total plateau` -- 42 entries.  This file is
the mechanical conversion (`scratch/sg16/gen/gen_expected.py`).

The scalar limits/iffs are proved from `Integrable r` alone; the contract's common input
`Continuous r` is kept in the stated types (it is genuinely used only by the zero-total rigidity),
hence `linter.unusedVariables` is off in this file.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology

namespace SingularityLab

namespace SG16Expected

open MatrixODE _root_.SingularityLab.Geometry PlaneWave
open Minkowski (E4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]

/-! ### T: real-parameter limits (contract §2.1) -/

-- ⟶ tendsto_plateauQ
example (r : ℝ → ℝ) (hrc : Continuous r) (hri : Integrable r volume) (a : ℝ) :
    Tendsto (fun R : ℝ => plateauQ r a R) atTop (𝓝 (total r)) :=
  MatrixODE.tendsto_plateauQ hri a

-- ⟶ tendsto_halfQ
example (r : ℝ → ℝ) (hrc : Continuous r) (hri : Integrable r volume) (a : ℝ) :
    Tendsto (fun R : ℝ => halfQ r a R) atTop (𝓝 (futurePart r a)) :=
  MatrixODE.tendsto_halfQ hri a

-- ⟶ tendsto_halfQ_refl
example (r : ℝ → ℝ) (hrc : Continuous r) (hri : Integrable r volume) (a : ℝ) :
    Tendsto (fun R : ℝ => halfQ (fun t => r (-t)) (-a) R) atTop (𝓝 (pastPart r a)) :=
  MatrixODE.tendsto_halfQ_refl hri a

/-! ### P: exact iff classification (contract §2.2) -/

-- ⟶ plateauAverageNonneg_iff
example (r : ℝ → ℝ) (hrc : Continuous r) (hri : Integrable r volume) :
    PlateauAverageNonneg r ↔ 0 ≤ total r :=
  MatrixODE.plateauAverageNonneg_iff hri

-- ⟶ forwardHalfPlateauAverage_iff
example (r : ℝ → ℝ) (hrc : Continuous r) (hri : Integrable r volume) :
    ForwardHalfPlateauAverage r ↔ ∀ a : ℝ, 0 ≤ futurePart r a :=
  MatrixODE.forwardHalfPlateauAverage_iff hri

-- ⟶ twoSidedHalfPlateauAverage_iff
example (r : ℝ → ℝ) (hrc : Continuous r) (hri : Integrable r volume) :
    TwoSidedHalfPlateauAverage r ↔ ∀ a : ℝ, 0 ≤ pastPart r a ∧ 0 ≤ futurePart r a :=
  MatrixODE.twoSidedHalfPlateauAverage_iff hri

-- ⟶ twoSidedHalfPlateauAverage_iff_past_le_total
example (r : ℝ → ℝ) (hrc : Continuous r) (hri : Integrable r volume) :
    TwoSidedHalfPlateauAverage r ↔ ∀ a : ℝ, 0 ≤ pastPart r a ∧ pastPart r a ≤ total r :=
  MatrixODE.twoSidedHalfPlateauAverage_iff_past_le_total hri

/-! ### Z: zero-total rigidity (contract §2.3) -/

-- ⟶ twoSidedHalfPlateauAverage_iff_eq_zero_of_total_eq_zero
example (r : ℝ → ℝ) (hrc : Continuous r) (hri : Integrable r volume) (h0 : total r = 0) :
    TwoSidedHalfPlateauAverage r ↔ ∀ t : ℝ, r t = 0 :=
  MatrixODE.twoSidedHalfPlateauAverage_iff_eq_zero_of_total_eq_zero hrc hri h0

-- ⟶ total_eq_pastPart_add_futurePart
example (r : ℝ → ℝ) (hrc : Continuous r) (hri : Integrable r volume) (a : ℝ) :
    total r = pastPart r a + futurePart r a :=
  MatrixODE.total_eq_pastPart_add_futurePart hri a

/-! ### B: space-time bridges over the common L¹ domain (contract §3) -/

-- ⟶ timelikePlateauAverage_iff_timelikeRicNonneg
example (S : LorentzSpacetime E X) (hL1 : S.TimelikeRicL1) :
    S.TimelikePlateauAverage ↔ S.timelikeRicNonneg :=
  Geometry.LorentzSpacetime.timelikePlateauAverage_iff_timelikeRicNonneg hL1

-- ⟶ nullPlateauAverage_iff_nullRicNonneg
example (S : LorentzSpacetime E X) (hL1 : S.NullRicL1) :
    S.NullPlateauAverage ↔ S.nullRicNonneg :=
  Geometry.LorentzSpacetime.nullPlateauAverage_iff_nullRicNonneg hL1

-- ⟶ nullHalfLinePlateauAverage_iff_parts
example (S : LorentzSpacetime E X) (hL1 : S.NullRicL1) :
    S.NullHalfLinePlateauAverage ↔ S.nullRicPastNonneg ∧ S.nullRicFutureNonneg :=
  Geometry.LorentzSpacetime.nullHalfLinePlateauAverage_iff_parts hL1

-- ⟶ nullHalfLinePlateauAverage_iff_past_le_total
example (S : LorentzSpacetime E X) (hL1 : S.NullRicL1) :
    S.NullHalfLinePlateauAverage ↔
      ∀ G : ℝ → X, S.IsSpacetimeGeodesic G univ → (∀ t, S.CCone (G t) (vel G t)) →
        (∀ t, S.gA G (vel G) (vel G) t = 0) →
          ∀ a : ℝ, 0 ≤ pastPart (S.ricA G) a ∧ pastPart (S.ricA G) a ≤ total (S.ricA G) :=
  Geometry.LorentzSpacetime.nullHalfLinePlateauAverage_iff_past_le_total hL1

-- ⟶ new_iff_ricci_integrals
example (S : LorentzSpacetime E X) (hTL : S.TimelikeRicL1) (hNL : S.NullRicL1) :
    (S.TimelikePlateauAverage ∧ S.NullHalfLinePlateauAverage) ↔
      (S.timelikeRicNonneg ∧ S.nullRicPastNonneg ∧ S.nullRicFutureNonneg) :=
  Geometry.LorentzSpacetime.new_iff_ricci_integrals hTL hNL

-- ⟶ nullHalf_implies_nullRicNonneg
example (S : LorentzSpacetime E X) (hNL : S.NullRicL1) :
    S.NullHalfLinePlateauAverage → S.nullRicNonneg :=
  Geometry.LorentzSpacetime.nullHalf_implies_nullRicNonneg hNL

-- ⟶ ricA_eq_zero_of_nullHalf_of_total_eq_zero  (only the Ricci contraction along this line)
example (S : LorentzSpacetime E X) (h : S.NullHalfLinePlateauAverage) (G : ℝ → X)
    (hG : S.IsSpacetimeGeodesic G univ) (hC : ∀ t, S.CCone (G t) (vel G t))
    (hnull : ∀ t, S.gA G (vel G) (vel G) t = 0) (hi : Integrable (S.ricA G) volume)
    (h0 : total (S.ricA G) = 0) :
    ∀ t : ℝ, S.ricA G t = 0 :=
  Geometry.LorentzSpacetime.ricA_eq_zero_of_nullHalf_of_total_eq_zero h hG hC hnull hi h0

/-! ### M: independent matter, full EFE, κ>0 (contract §3) -/

-- ⟶ integrable_ricA_iff_integrable_fluxT_null
example (S : LorentzSpacetime E X) (T : StressTensorField (E := E) (X := X))
    (κ Λ : ℝ) (hκ : 0 < κ) (hefe : S.EinsteinEquation T κ Λ) (G : ℝ → X)
    (hnull : ∀ t, S.gA G (vel G) (vel G) t = 0) :
    Integrable (S.ricA G) volume ↔ Integrable (LorentzSpacetime.fluxT T G) volume :=
  Geometry.LorentzSpacetime.integrable_ricA_iff_integrable_fluxT_null hκ hefe hnull

-- ⟶ setIntegral_ricA_eq_kappa_fluxT_null
example (S : LorentzSpacetime E X) (T : StressTensorField (E := E) (X := X))
    (κ Λ : ℝ) (hefe : S.EinsteinEquation T κ Λ) (G : ℝ → X)
    (hnull : ∀ t, S.gA G (vel G) (vel G) t = 0) (s : Set ℝ) :
    ∫ t in s, S.ricA G t = κ * ∫ t in s, LorentzSpacetime.fluxT T G t :=
  Geometry.LorentzSpacetime.setIntegral_ricA_eq_kappa_fluxT_null hefe hnull s

-- ⟶ nullRicL1_iff_nullFluxL1
example (S : LorentzSpacetime E X) (T : StressTensorField (E := E) (X := X))
    (κ Λ : ℝ) (hκ : 0 < κ) (hefe : S.EinsteinEquation T κ Λ) :
    S.NullRicL1 ↔ S.NullFluxL1 T :=
  Geometry.LorentzSpacetime.nullRicL1_iff_nullFluxL1 hκ hefe

-- ⟶ nullPlateauAverage_iff_matterANEC
example (S : LorentzSpacetime E X) (T : StressTensorField (E := E) (X := X))
    (κ Λ : ℝ) (hκ : 0 < κ) (hefe : S.EinsteinEquation T κ Λ) (hFL : S.NullFluxL1 T) :
    S.NullPlateauAverage ↔ ∀ G : ℝ → X, S.IsSpacetimeGeodesic G univ →
      (∀ t, S.CCone (G t) (vel G t)) → (∀ t, S.gA G (vel G) (vel G) t = 0) →
        0 ≤ total (LorentzSpacetime.fluxT T G) :=
  Geometry.LorentzSpacetime.nullPlateauAverage_iff_matterANEC hκ hefe hFL

-- ⟶ nullHalfLinePlateauAverage_iff_matterParts
example (S : LorentzSpacetime E X) (T : StressTensorField (E := E) (X := X))
    (κ Λ : ℝ) (hκ : 0 < κ) (hefe : S.EinsteinEquation T κ Λ) (hFL : S.NullFluxL1 T) :
    S.NullHalfLinePlateauAverage ↔ ∀ G : ℝ → X, S.IsSpacetimeGeodesic G univ →
      (∀ t, S.CCone (G t) (vel G t)) → (∀ t, S.gA G (vel G) (vel G) t = 0) →
        ∀ a : ℝ, 0 ≤ pastPart (LorentzSpacetime.fluxT T G) a ∧
          0 ≤ futurePart (LorentzSpacetime.fluxT T G) a :=
  Geometry.LorentzSpacetime.nullHalfLinePlateauAverage_iff_matterParts hκ hefe hFL

/-! ### W: every complete geodesic of an actual plane wave with integrable profile (contract §4) -/

-- ⟶ ricA_integrable_total  (both c = 0 and c ≠ 0)
example {q : ℝ → ℝ} (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqi : Integrable q volume) (G : ℝ → E4)
    (hG : (spacetime q hq).IsSpacetimeGeodesic G univ) :
    ∃ c b : ℝ, (∀ s, G s 0 = c * s + b) ∧
      (spacetime q hq).ricA G = (fun s => c ^ 2 * q (c * s + b)) ∧
      Integrable ((spacetime q hq).ricA G) volume ∧ total ((spacetime q hq).ricA G) = |c| * total q :=
  Geometry.PlaneWave.ricA_integrable_total hq hqi hG

-- ⟶ ricL1
example {q : ℝ → ℝ} (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqi : Integrable q volume) :
    (spacetime q hq).TimelikeRicL1 ∧ (spacetime q hq).NullRicL1 :=
  Geometry.PlaneWave.ricL1 hq hqi

/-! ### A: three-pulse profile and its actual plane wave (contract §4.A) -/

-- ⟶ integrable_plateau3
example :
    Integrable plateau3 volume :=
  MatrixODE.integrable_plateau3

-- ⟶ hasCompactSupport_plateau3
example :
    HasCompactSupport plateau3 :=
  MatrixODE.hasCompactSupport_plateau3

-- ⟶ total_plateau3
example :
    total plateau3 = total plateau ∧ 0 < total plateau :=
  MatrixODE.total_plateau3

-- ⟶ pastPart_plateau3
example (a : ℝ) :
    pastPart plateau3 a = pastPart plateau (a + 5) - pastPart plateau a + pastPart plateau (a - 5) :=
  MatrixODE.pastPart_plateau3 a

-- ⟶ twoSidedHalf_plateau3
example :
    TwoSidedHalfPlateauAverage plateau3 :=
  MatrixODE.twoSidedHalf_plateau3

-- ⟶ plateau3_integrable_ricA
example (G : ℝ → E4) (hG : (spacetime plateau3 contDiff_plateau3).IsSpacetimeGeodesic G univ) :
    Integrable ((spacetime plateau3 contDiff_plateau3).ricA G) volume :=
  Geometry.PlaneWave.plateau3_integrable_ricA hG

-- ⟶ plateau3_new
example :
    (spacetime plateau3 contDiff_plateau3).TimelikePlateauAverage ∧
      (spacetime plateau3 contDiff_plateau3).NullHalfLinePlateauAverage :=
  Geometry.PlaneWave.plateau3_new

-- ⟶ plateau3_ricA_zero
example :
    (spacetime plateau3 contDiff_plateau3).ricA gamT 0 = -1 ∧
      (spacetime plateau3 contDiff_plateau3).ricA gamN 0 = -1 :=
  Geometry.PlaneWave.plateau3_ricA_zero

-- ⟶ plateau3_not_ricciConvergence
example :
    ¬ (spacetime plateau3 contDiff_plateau3).RicciConvergence :=
  Geometry.PlaneWave.plateau3_not_ricciConvergence

-- ⟶ plateau3_not_causalGeneric
example :
    ¬ (spacetime plateau3 contDiff_plateau3).CausalGeneric :=
  Geometry.PlaneWave.plateau3_not_causalGeneric

/-! ### B: old `controlQ` actual full-ANEC but not null-half (contract §4.B) -/

-- ⟶ integrable_controlQ
example :
    Integrable controlQ volume :=
  MatrixODE.integrable_controlQ

-- ⟶ total_controlQ
example :
    total controlQ = total plateau :=
  MatrixODE.total_controlQ

-- ⟶ futurePart_controlQ_three
example :
    futurePart controlQ 3 = -total plateau :=
  MatrixODE.futurePart_controlQ_three

-- ⟶ controlQ_integrable_ricA
example (G : ℝ → E4) (hG : (spacetime controlQ contDiff_controlQ).IsSpacetimeGeodesic G univ) :
    Integrable ((spacetime controlQ contDiff_controlQ).ricA G) volume :=
  Geometry.PlaneWave.controlQ_integrable_ricA hG

-- ⟶ controlQ_ricNonneg
example :
    (spacetime controlQ contDiff_controlQ).timelikeRicNonneg ∧
      (spacetime controlQ contDiff_controlQ).nullRicNonneg :=
  Geometry.PlaneWave.controlQ_ricNonneg

-- ⟶ controlQ_fullLine
example :
    (spacetime controlQ contDiff_controlQ).TimelikePlateauAverage ∧
      (spacetime controlQ contDiff_controlQ).NullPlateauAverage :=
  Geometry.PlaneWave.controlQ_fullLine

-- ⟶ controlQ_futurePart_ricA_gamN_three
example :
    futurePart ((spacetime controlQ contDiff_controlQ).ricA gamN) 3 < 0 :=
  Geometry.PlaneWave.controlQ_futurePart_ricA_gamN_three

-- ⟶ controlQ_not_nullHalfLinePlateauAverage
example :
    ¬ (spacetime controlQ contDiff_controlQ).NullHalfLinePlateauAverage :=
  Geometry.PlaneWave.controlQ_not_nullHalfLinePlateauAverage

-- ⟶ controlQ_not_causalGeneric
example :
    ¬ (spacetime controlQ contDiff_controlQ).CausalGeneric :=
  Geometry.PlaneWave.controlQ_not_causalGeneric

end SG16Expected

end SingularityLab
