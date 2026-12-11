import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_C2AlongDefs




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E)





end LorentzMetricC2







variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]





/-- The actual variation field of a two-parameter family `F s t`: `J(t) = vel (s ↦ F s t) 0`. -/
noncomputable def varField (F : ℝ → ℝ → X) (t : ℝ) : E :=
  vel (fun s => F s t) 0

end SingularityLab.Geometry
