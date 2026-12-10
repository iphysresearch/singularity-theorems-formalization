import SingularityLab.Geometry.C2HPGenericAntisym
import SingularityLab.Geometry.C2CausalSmoothBridge
import SingularityLab.Geometry.C2AlongBridge
import SingularityLab.Geometry.P07PlusGoalWitness
import SingularityLab.MatrixODE.HalfLineAverage

/-! Actual C² complete-line scalar averages and actual conjugacy; the frozen smooth baseline enters on the same S.toC2. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry
open Set Matrix MatrixODE SG31Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E = 4)]

namespace LorentzSpacetimeC2
variable (S : LorentzSpacetimeC2 E X)

/-- Exactly the unit complete FUTURE-timelike scalar antecedent needed by WholeLineMix. -/
def C2UnitTimelikePlateauAverage : Prop :=
  ∀ γ : ℝ → X, S.IsSpacetimeGeodesic γ univ →
    (∀ t, S.C2TimelikeAt (γ t) (vel γ t)) →
    (∀ t, S.gA γ (vel γ) (vel γ) t = -1) → PlateauAverageNonneg (S.ricA γ)

/-- The original complete future-null test family, all starts and BOTH half-line directions. -/
def C2NullHalfLinePlateauAverage : Prop :=
  ∀ γ : ℝ → X, S.IsSpacetimeGeodesic γ univ →
    (∀ t, S.C2ConeAt (γ t) (vel γ t)) →
    (∀ t, S.gA γ (vel γ) (vel γ) t = 0) → TwoSidedHalfPlateauAverage (S.ricA γ)

/-- Real continuity of actual Ricci, needed before summing the two half integrals. -/
theorem c2_completeNull_ricA_continuous {γ : ℝ → X}
    (hG : S.IsSpacetimeGeodesic γ univ)
    (hnull : ∀ t, S.gA γ (vel γ) (vel γ) t = 0) (hne : vel (E := E) γ 0 ≠ 0) :
    Continuous (S.ricA γ) := by
  have hdim : Module.finrank ℝ E = 2+1+1 := by norm_num [Fact.out]
  obtain ⟨l₀, e₀, hll, hkl, hke, hle, hee⟩ := S.null_initial_frame hdim γ 0 (hnull 0) hne
  obtain ⟨l, e, hF, _, _, _⟩ :=
    S.transport_nullFrame hG (mem_univ 0) (hnull 0) l₀ e₀ hll hkl hke hle hee
  have htr : (fun t => (S.tidalA γ e t).trace) = S.ricA γ :=
    funext fun t => S.tidalA_trace_null hF hdim (mem_univ t)
  rw [← htr]
  exact (S.continuous_tidalA_univ hG hF.parallel).matrix_trace

theorem c2_null_half_to_full_average {γ : ℝ → X}
    (hG : S.IsSpacetimeGeodesic γ univ)
    (hC : ∀ t, S.C2ConeAt (γ t) (vel γ t))
    (hnull : ∀ t, S.gA γ (vel γ) (vel γ) t = 0)
    (hhalf : TwoSidedHalfPlateauAverage (S.ricA γ)) : PlateauAverageNonneg (S.ricA γ) :=
  hhalf.plateauAverageNonneg_of_continuous (S.c2_completeNull_ricA_continuous hG hnull (hC 0).1)

/-- Actual unit timelike scalar branch with ORIGINAL all-maximal HP genericity. -/
theorem c2_unitTimelike_pair_of_plateau_hpGeneric {γ : ℝ → X}
    (hG : S.IsSpacetimeGeodesic γ univ)
    (hT : ∀ t, S.C2TimelikeAt (γ t) (vel γ t))
    (hunit : ∀ t, S.gA γ (vel γ) (vel γ) t = -1)
    (havg : PlateauAverageNonneg (S.ricA γ)) (hgen : S.C2HPCausalGenericAntisym) :
    ∃ a b : ℝ, a < b ∧ S.IsConjugateAlong γ univ a b := by
  have hC : ∀ t, S.C2ConeAt (γ t) (vel γ t) := fun t =>
    ⟨by intro hz; simpa [hz] using (hT t).1, (hT t).1.le, (hT t).2⟩
  obtain ⟨t, _, ht⟩ := (S.c2_hpCausalGenericAntisym_iff.mp hgen) γ univ
    (S.isMaximal_of_univ hG) (fun t _ => hC t)
  have hdim : Module.finrank ℝ E = 3+1 := by norm_num [Fact.out]
  exact (S.c2ActualTimelikeFocusing 3 hdim γ hG
    (fun t => by rw [hunit t]; norm_num) havg ⟨t, ht⟩).2

/-- Actual null scalar branch; no pointwise null Ricci condition is used. -/
theorem c2_null_pair_of_plateau_hpGeneric {γ : ℝ → X}
    (hG : S.IsSpacetimeGeodesic γ univ)
    (hC : ∀ t, S.C2ConeAt (γ t) (vel γ t))
    (hnull : ∀ t, S.gA γ (vel γ) (vel γ) t = 0)
    (havg : PlateauAverageNonneg (S.ricA γ)) (hgen : S.C2HPCausalGenericAntisym) :
    ∃ a b : ℝ, a < b ∧ S.IsConjugateAlong γ univ a b := by
  obtain ⟨t, _, ht⟩ := (S.c2_hpCausalGenericAntisym_iff.mp hgen) γ univ
    (S.isMaximal_of_univ hG) (fun t _ => hC t)
  have hdim : Module.finrank ℝ E = 2+1+1 := by norm_num [Fact.out]
  obtain ⟨_, a, b, hab, hc, _⟩ := S.c2ActualNullFocusing 2 hdim γ hG hnull
    ⟨0, (hC 0).1⟩ havg ⟨t, ht⟩
  exact ⟨a, b, hab, hc⟩

theorem c2_null_pair_of_halfPlateau_hpGeneric {γ : ℝ → X}
    (hG : S.IsSpacetimeGeodesic γ univ)
    (hC : ∀ t, S.C2ConeAt (γ t) (vel γ t))
    (hnull : ∀ t, S.gA γ (vel γ) (vel γ) t = 0)
    (hhalf : TwoSidedHalfPlateauAverage (S.ricA γ)) (hgen : S.C2HPCausalGenericAntisym) :
    ∃ a b : ℝ, a < b ∧ S.IsConjugateAlong γ univ a b :=
  S.c2_null_pair_of_plateau_hpGeneric hG hC hnull
    (S.c2_null_half_to_full_average hG hC hnull hhalf) hgen

end LorentzSpacetimeC2

namespace LorentzSpacetime
open P07PlusSpec
variable (S : LorentzSpacetime E X)

/-- Same X/atlas/metric/curve/velocity/clock, using actual smooth↔C² geodesic dictionaries. -/
theorem newFixed_toC2_scalarAverageInputs (hnew : NewFixed S) :
    S.toC2.C2UnitTimelikePlateauAverage ∧ S.toC2.C2NullHalfLinePlateauAverage := by
  constructor
  · intro γ hG hT _hunit
    change PlateauAverageNonneg (S.ricA γ)
    apply hnew.1 γ ((S.toC2_isSpacetimeGeodesic_iff γ univ).mp hG)
    intro t
    exact (S.toC2_timelikeVelocity_iff γ t).mp (hT t)
  · intro γ hG hC hnull
    change TwoSidedHalfPlateauAverage (S.ricA γ)
    apply hnew.2 γ ((S.toC2_isSpacetimeGeodesic_iff γ univ).mp hG)
    · intro t
      exact (S.toC2_causalVelocity_iff γ t).mp (hC t)
    · exact hnull

theorem oldFixed_toC2_scalarAverageInputs (hold : OldFixed S) :
    S.toC2.C2UnitTimelikePlateauAverage ∧ S.toC2.C2NullHalfLinePlateauAverage :=
  S.newFixed_toC2_scalarAverageInputs (p07Plus_old_to_new S hold)

end LorentzSpacetime
end SingularityLab.Geometry
