import SingularityLab.Geometry.C2HPComplete
import SingularityLab.Geometry.C2Q3Spec

/-!
# C² HP global causal bridge contract

This module refines the remaining `C2HPGlobalCoreComplete` obligation into the actual Q3 causal
objects: escaping endpoint sequences, finite piecewise-C¹ C² causal curves, compact causal
disconnection, and the strong-causality implication from chronology plus conjugacy.  It supplies a
constructor for the conditional HP core, but no bridge instance is fabricated here.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- A compact set causally disconnects the actual C² curve class. -/
def C2CausalDisconnectionBy (K : Set X) : Prop :=
  ∃ p q : ℕ → X,
    Tendsto p atTop (cocompact X) ∧ Tendsto q atTop (cocompact X) ∧
      (∀ n, S.C2Chron (p n) (q n)) ∧
      ∀ n (c : ℝ → X) (a b : ℝ), S.C2CausalCurveOn c a b →
        c a = p n → c b = q n → ∃ t ∈ Icc a b, c t ∈ K

/-- No compact set causally disconnects the actual C² curve class. -/
def C2NoCompactCausalDisconnection : Prop :=
  ∀ K : Set X, IsCompact K → ¬ S.C2CausalDisconnectionBy K

/-- The global causal obligations needed to derive the complete C² HP core. -/
structure C2HPGlobalBridge : Prop where
  strong_of_chron_conj : S.C2IsChronological → S.C2AllCausalGeodesicsConjugate →
    S.C2StronglyCausal
  future_disconnection : ∀ {Z : Set X}, S.C2StronglyCausal → S.C2IsFutureTrapped Z →
    S.C2CausalDisconnectionBy (S.C2EFut Z)
  past_disconnection : ∀ {Z : Set X}, S.C2StronglyCausal → S.C2IsPastTrapped Z →
    S.C2CausalDisconnectionBy (S.C2EPast Z)
  no_compact_disconnection : S.C2StronglyCausal → S.C2AllCausalGeodesicsConjugate →
    S.C2NoCompactCausalDisconnection
  reconverging_contradiction : ∀ {p : X}, S.C2IsChronological →
    S.C2AllCausalGeodesicsConjugate → S.C2ReconvergingPoint p → False
  compact_spacelike_contradiction : ∀ {Z : Set X}, S.C2IsChronological →
    S.C2AllCausalGeodesicsConjugate → S.C2CompactSpacelikeHypersurfaceLocal Z → False

/-- A concrete bridge supplies the previously conditional complete HP core. -/
theorem C2HPGlobalBridge.toCoreComplete
    (B : S.C2HPGlobalBridge) : S.C2HPGlobalCoreComplete := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro Z hchr hconj hZ
      have hsc := B.strong_of_chron_conj hchr hconj
      have hdisc := B.future_disconnection hsc hZ
      exact (B.no_compact_disconnection hsc hconj (S.C2EFut Z) hZ.2.2.2) hdisc
    · intro Z hchr hconj hZ
      have hsc := B.strong_of_chron_conj hchr hconj
      have hdisc := B.past_disconnection hsc hZ
      exact (B.no_compact_disconnection hsc hconj (S.C2EPast Z) hZ.2.2.2) hdisc
    · exact B.reconverging_contradiction
  · exact B.compact_spacelike_contradiction

/-- Conditional complete C² Hawking--Penrose consumer directly from the Q3 global bridge. -/
theorem c2_hawking_penrose_complete_of_global_bridge
    [Fact (Module.finrank ℝ E = 4)]
    (B : S.C2HPGlobalBridge) (hchr : S.C2IsChronological)
    (hR : S.C2RicciConvergence) (hgen : S.C2CausalGeneric)
    (htrap : S.C2HPTrappingDataComplete) : ¬ S.C2IsCausallyComplete := by
  exact S.c2_hawking_penrose_complete_of_global_core
    (B.toCoreComplete) hchr hR hgen htrap

end LorentzSpacetimeC2

end SingularityLab.Geometry
