import SingularityLab.Geometry.C2TwoSidedDevelopment
import SingularityLab.Geometry.C2NoTwoSidedVertexMaximum
import SingularityLab.Geometry.C2DisconnectionTimeReverse
import SingularityLab.Geometry.C2HP1970Statement

/-!
Actual HP 1970 p.538 causal core. Compact causal disconnection constructs a
single genuine maximal causal geodesic, with actual coinitial/cofinal vertices
and no longer original PW timelike connector. Actual conjugacy contradicts
that property via the already-proved SG30 variation. Future and past trapped
sets both produce that actual disconnection. No global-core provider, affine
completeness, global hyperbolicity or Cauchy hypothesis is an input.
The frozen target declaration is unchanged; its historical OPEN comment does
not record the theorem proved in this module.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- The no-disconnection conclusion is constructed from the original HP causal
hypotheses, using actual near-maximal curves and their actual maximal development. -/
theorem c2_noCompactCausalDisconnection_of_HP
    (hchr : S.C2IsChronological) (hconj : S.C2AllCausalGeodesicsConjugate) :
    S.C2NoCompactCausalDisconnection := by
  intro K hK hdisc
  obtain ⟨G, D, sP, sF, hG, hCD, hP0, hF0, hPa, hFm,
    hP, hF, hcoin, hcof, hno⟩ :=
    c2_twoSided_vertex_maximum_of_disconnection hchr
      (c2_stronglyCausal_of_HP hchr hconj) hK hdisc
  exact hconj.no_twoSided_vertex_maximum hG hCD sP sF hP hF hcoin hcof hno

/-- Future trapped-set branch of the actual p.538 causal contradiction. -/
theorem C2IsFutureTrapped.contradiction_of_HP {Z : Set X}
    (hZ : S.C2IsFutureTrapped Z) (hchr : S.C2IsChronological)
    (hconj : S.C2AllCausalGeodesicsConjugate) : False :=
  c2_noCompactCausalDisconnection_of_HP hchr hconj (S.C2EFut Z)
    hZ.2.2.2 (hZ.causalDisconnection_of_HP hchr hconj)

/-- Past trapped-set branch. Physical time reversal is used only to construct
past disconnection; the conjugate-pair contradiction remains in the original S. -/
theorem C2IsPastTrapped.contradiction_of_HP {Z : Set X}
    (hZ : S.C2IsPastTrapped Z) (hchr : S.C2IsChronological)
    (hconj : S.C2AllCausalGeodesicsConjugate) : False :=
  c2_noCompactCausalDisconnection_of_HP hchr hconj (S.C2EPast Z)
    hZ.2.2.2 (hZ.causalDisconnection hchr (c2_stronglyCausal_of_HP hchr hconj))

/-- The frozen actual C² HP 1970 p.538 target, with precisely its original
chronology, all-maximal-causal conjugacy and future-or-past trapped-set inputs.
The proof establishes the stronger causal result without dimension/connectedness. -/
theorem c2_hp1970_causalCore : S.C2HP1970CausalCoreStatement := by
  intro _ _ hchr hconj htrap
  rcases htrap with ⟨Z, hZ⟩ | ⟨Z, hZ⟩
  · exact hZ.contradiction_of_HP hchr hconj
  · exact hZ.contradiction_of_HP hchr hconj

end LorentzSpacetimeC2
end SingularityLab.Geometry
