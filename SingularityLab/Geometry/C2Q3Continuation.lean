import SingularityLab.Geometry.C2Q3ContinuationSpec

/-!
# Q3 local-to-global continuation bridge

The proof only changes the carrier predicate from an arbitrary `R` to `univ` and then
uses the already proved actual finite-curve transitivity.  It does not construct a limit
curve or a global causal boundary.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

theorem causIn_to_global {R : Set X} {x y : X} (h : S.CausIn R x y) : S.C2Caus x y := by
  change S.CausIn (univ : Set X) x y
  rcases h with rfl | ⟨c, a, b, hc, hca, hcb, hR⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨c, a, b, hc, hca, hcb, fun t ht => mem_univ _⟩

theorem chronIn_to_global {R : Set X} {x y : X} (h : S.ChronIn R x y) : S.C2Chron x y := by
  change S.ChronIn (univ : Set X) x y
  rcases h with ⟨c, a, b, hc, hca, hcb, hR⟩
  exact ⟨c, a, b, hc, hca, hcb, fun t ht => mem_univ _⟩

theorem c2_local_causal_continuation_to_global {R : Set X} {x z : X}
    (h : S.C2LocalCausalContinuation R x z) : S.C2Caus x z := by
  rcases h with ⟨y, hxy, hyz⟩
  exact C2Caus.trans (S := S) (causIn_to_global S hxy) (causIn_to_global S hyz)

theorem c2_local_chronological_continuation_to_global {R : Set X} {x z : X}
    (h : S.C2LocalChronologicalContinuation R x z) : S.C2Chron x z := by
  rcases h with ⟨y, hxy, hyz⟩
  exact C2Chron.trans (S := S) (chronIn_to_global S hxy) (chronIn_to_global S hyz)

/-- The registered Q3 continuation package is proved for the actual finite-piece curve class. -/
theorem c2Q3ContinuationPackage : S.C2Q3ContinuationPackage := by
  constructor
  · intro R x z h
    exact c2_local_causal_continuation_to_global S h
  · intro R x z h
    exact c2_local_chronological_continuation_to_global S h

end LorentzSpacetimeC2

end SingularityLab.Geometry
