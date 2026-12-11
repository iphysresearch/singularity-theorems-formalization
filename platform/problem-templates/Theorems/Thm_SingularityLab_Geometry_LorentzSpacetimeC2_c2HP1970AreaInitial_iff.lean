import Mathlib
import Definitions.Def_SingularityLab_Geometry_C2HP1970AreaInitial
import Definitions.Def_SingularityLab_C2Context_Geometry_C2HP1970Statement
import Definitions.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
open Set Filter Topology
open SingularityLab.Geometry
open SingularityLab.Geometry.LorentzSpacetimeC2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

theorem SingularityLab.Geometry.LorentzSpacetimeC2.c2HP1970AreaInitial_iff (hdim : Module.finrank ℝ E = 4) :
    S.C2HP1970AreaInitial ↔ S.C2HP1970Initial := by sorry
