import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_C2CompactProp




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]





namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

























/-- The chart time field read in the preferred chart at `x`. -/
noncomputable def timeVecC2 (x : X) : E :=
  S.timeField (chartAt E x) (chart_mem_atlas E x) (chartAt E x x)

/-- Future-directed vector at `x` (preferred chart): `g(T, v) < 0`. -/
def IsFutureVecC2 (x : X) (v : E) : Prop :=
  (S.met x).g (chartAt E x x) (S.timeVecC2 x) v < 0

/-- `σ` is an actual `C¹` future-directed timelike curve on `[a,b]`. -/
def IsFutureTimelikeC1On (σ : ℝ → X) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ContinuousAt σ t ∧ ContDiffAt ℝ 1 (fun r => chartAt E (σ t) (σ r)) t ∧
    S.gA σ (vel σ) (vel σ) t < 0 ∧ S.IsFutureVecC2 (σ t) (vel σ t)

end LorentzSpacetimeC2

end SingularityLab.Geometry
