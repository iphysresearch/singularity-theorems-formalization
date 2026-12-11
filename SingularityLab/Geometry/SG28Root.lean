import SingularityLab.Geometry.SG28Shrink

/-!
# SG-28 main root: the complete local corner comparison on the frozen SG-27 data

`localCornerComparison` assembles the five SG-28 blocks at one common `ρ, κ, ro, ri, Φ` coming
from the frozen SG-27 root `localComparisonAt_exists`:

* `SpliceProps` — the actual splice of two causal pieces with a common join;
* `CornerStrictProps` / `CornerEqualityProps` — the actual §4 strict corner comparison and the
  necessary equality rigidity;
* `RadialChainProps` — the §6 direct consumption of the two actual radial curves;
* `CornerShrinkProps` — the §6a internal shortening at an arbitrary actual corner.

Every block is proved on the same data; no block is stated as a hypothesis of another.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec
  SG28Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2


/-- **Main root** (contract §3, §4, §6, §6a): every actual `C²` space-time, atlas chart and point
carries one common `ρ, κ, ro, ri, Φ` on which the actual splice, the strict corner comparison, the
necessary equality condition, the two-radial chain and the internal shortening at an arbitrary
corner all hold. -/
theorem localCornerComparison (S : LorentzSpacetimeC2 E X) : LocalCornerComparison S := by
  intro e he p hp
  obtain ⟨ρ, κ, ro, ri, Φ, hLC⟩ := localComparisonAt_exists S e he hp
  have hdata : LocalCausalDataProps S e he p ρ κ ro ri Φ := hLC.1
  have hPWC : PWCausalCompareProps S e he (e p) ro Φ := hLC.2.2.2.2.2.1
  have hRM : RadialMaxProps S e he (e p) ro ri Φ := hLC.2.2.2.2.2.2.2.2
  exact ⟨ρ, κ, ro, ri, Φ, hLC, spliceProps S,
    cornerStrictProps (S := S) (e := e) (he := he) (p := p) (ρ := ρ) (κ := κ) (ro := ro)
      (ri := ri) (Φ := Φ) hdata hPWC hRM,
    cornerEqualityProps (S := S) (e := e) (he := he) (p := p) (ρ := ρ) (κ := κ) (ro := ro)
      (ri := ri) (Φ := Φ) hdata hPWC,
    radialChainProps (S := S) (e := e) (he := he) (p := p) (ρ := ρ) (κ := κ) (ro := ro)
      (ri := ri) (Φ := Φ) hdata hPWC hRM,
    shrinkProps S⟩

end LorentzSpacetimeC2


end SingularityLab.Geometry
