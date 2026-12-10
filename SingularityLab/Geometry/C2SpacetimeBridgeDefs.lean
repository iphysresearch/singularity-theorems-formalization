import SingularityLab.Geometry.C2SpacetimeDefs

/-!
# SG-19 (input construction): one-way lowering of a smooth space-time to the `C²` layer

`LorentzSpacetime.toC2` keeps the same `X`, the same atlas, the same chart metric fields (only their
`C^∞` regularity is lowered to `C²` by `LorentzMetric.toC2`), the same overlap compatibility (the
algebraic `pullForm` of the smooth layer and of SG-18 are the same formula) and the same time
orientation.  There is no map in the other direction: an arbitrary `LorentzSpacetimeC2` is never
turned into a smooth space-time.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E = 4)]

/-- **One-way bridge** (smooth ⇒ `C²`): same atlas, same chart metric fields lowered to `C²`,
same compatibility and time orientation. -/
noncomputable def LorentzSpacetime.toC2 (S : LorentzSpacetime E X) : LorentzSpacetimeC2 E X where
  metric e he := (S.metric e he).toC2
  domain e he := S.domain e he
  compat e he e' he' y hy := S.compat e he e' he' y hy
  timeField := S.timeField
  timeField_timelike := S.timeField_timelike
  timeField_cont := S.timeField_cont
  timeField_compat := S.timeField_compat

end SingularityLab.Geometry
