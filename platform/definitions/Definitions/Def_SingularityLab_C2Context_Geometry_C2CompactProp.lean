import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_C2CompactBase




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]



variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]



namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) (e₀ : OpenPartialHomeomorph X E) (t₀ : ℝ)

/-- (Construction) **the compact-segment family**: the maximal space-time geodesic with initial
point `e₀.symm z.1` and `e₀`-velocity `z.2` at `t₀`. -/
noncomputable def famC (z : E × E) : ℝ → X :=
  S.maxGeo (e₀.symm z.1) (trD e₀ (chartAt E (e₀.symm z.1)) (e₀.symm z.1) z.2) t₀





variable {S e₀ t₀}



























end LorentzSpacetimeC2

end SingularityLab.Geometry
