import SingularityLab.Geometry.SG24Spec
import SingularityLab.Geometry.C2AlongBridge

/-!
# SG-24 §3: smooth ↔ `C²` point-point conjugacy (same object `S.toC2`)

The new `C²` predicate `LorentzSpacetimeC2.IsConjugateAlong` has literally the content of the
smooth `LorentzSpacetime.IsConjugateAlong`; for the one-way lowering `S.toC2` the two agree item by
item through the existing SG-19/SG-20 dictionaries (`toC2_isSpacetimeGeodesic_iff`,
`toC2_isJacobiAlong_iff`, `toC2_covDA`).  No smooth non-maximality result is used, and no general
SG-24 proof module imports this bridge.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E = 4)]

/-- **SG-24 §3 target**: smooth conjugacy ↔ the new `C²` conjugacy of `S.toC2` (same geodesic,
same Jacobi fields, same covariant derivative). -/
theorem conjugateBridge : SG24Spec.ConjugateBridge (E := E) (X := X) := by
  intro S γ I a b
  simp only [LorentzSpacetime.IsConjugateAlong, LorentzSpacetimeC2.IsConjugateAlong,
    LorentzSpacetime.toC2_isSpacetimeGeodesic_iff, LorentzSpacetime.toC2_isJacobiAlong_iff,
    LorentzSpacetime.toC2_covDA]

end SingularityLab.Geometry
