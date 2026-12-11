import SingularityLab.Geometry.C2CausalDisconnectionWitness
import SingularityLab.Geometry.C2HPGlobalBridge

/-!
# Witness-level C² Hawking--Penrose bridge

This refines `C2HPGlobalBridge` by requiring the future/past disconnection fields to provide
explicit escaping-sequence witnesses.  Conversion to the predicate-level bridge is proved, but no
escaping sequence, contradiction, or global bridge instance is constructed here.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- HP global obligations with explicit future/past causal-disconnection witnesses. -/
structure C2HPGlobalWitnessBridge where
  strong_of_chron_conj : S.C2IsChronological → S.C2AllCausalGeodesicsConjugate →
    S.C2StronglyCausal
  future_disconnection : ∀ {Z : Set X}, S.C2StronglyCausal → S.C2IsFutureTrapped Z →
    C2CausalDisconnectionWitness (S := S) (S.C2EFut Z)
  past_disconnection : ∀ {Z : Set X}, S.C2StronglyCausal → S.C2IsPastTrapped Z →
    C2CausalDisconnectionWitness (S := S) (S.C2EPast Z)
  no_compact_disconnection : S.C2StronglyCausal → S.C2AllCausalGeodesicsConjugate →
    S.C2NoCompactCausalDisconnection
  reconverging_contradiction : ∀ {p : X}, S.C2IsChronological →
    S.C2AllCausalGeodesicsConjugate → S.C2ReconvergingPoint p → False
  compact_spacelike_contradiction : ∀ {Z : Set X}, S.C2IsChronological →
    S.C2AllCausalGeodesicsConjugate → S.C2CompactSpacelikeHypersurfaceLocal Z → False

theorem C2HPGlobalWitnessBridge.toGlobalBridge
    (B : C2HPGlobalWitnessBridge (S := S)) : S.C2HPGlobalBridge := by
  refine ⟨B.strong_of_chron_conj, ?_, ?_, B.no_compact_disconnection,
    B.reconverging_contradiction, B.compact_spacelike_contradiction⟩
  · intro Z hsc hZ
    exact (B.future_disconnection hsc hZ).toDisconnectionBy
  · intro Z hsc hZ
    exact (B.past_disconnection hsc hZ).toDisconnectionBy

theorem c2_hawking_penrose_complete_of_witness_bridge
    [Fact (Module.finrank ℝ E = 4)]
    (B : C2HPGlobalWitnessBridge (S := S)) (hchr : S.C2IsChronological)
    (hR : S.C2RicciConvergence) (hgen : S.C2CausalGeneric)
    (htrap : S.C2HPTrappingDataComplete) : ¬ S.C2IsCausallyComplete :=
  S.c2_hawking_penrose_complete_of_global_bridge B.toGlobalBridge hchr hR hgen htrap

end LorentzSpacetimeC2

end SingularityLab.Geometry
