import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_C2HPCurveEndpointDictionary
import Definitions.Def_SingularityLab_C2Context_Geometry_C2HPDefs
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

theorem SingularityLab.Geometry.LorentzSpacetimeC2.c2_hp1970_causalCore_primaryCurves (hconn : ConnectedSpace X)
    (hdim : Module.finrank ℝ E = 4) (hchr : S.C2HPIsChronological)
    (hconj : S.C2AllCausalGeodesicsConjugate)
    (htrap : (∃ Z : Set X, S.C2HPIsFutureTrapped Z) ∨
      (∃ Z : Set X, S.C2HPIsPastTrapped Z)) : False := by sorry
