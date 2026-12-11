import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_C2HP1970Statement
import Definitions.Def_SingularityLab_C2Context_Geometry_C2DirectionSphereBundle



set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- The actual normalized tangent-direction bundle is Hausdorff. Points over different bases
are separated by projection; points over one base are separated in one actual local product. -/
instance c2DirectionSphereTotalSpace_t2Space :
    T2Space (C2DirectionSphereTotalSpace (E := E) (X := X)) := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro q r hqr
  by_cases hp : q.proj = r.proj
  · let e : atlas E X := ⟨chartAt E q.proj, chart_mem_atlas E _⟩
    let T := (c2DirectionSphereLocalTriv e).toOpenPartialHomeomorph
    have hq : q ∈ T.source := mem_chart_source E _
    have hr : r ∈ T.source := by change r.proj ∈ (chartAt E q.proj).source; rw [← hp]; exact mem_chart_source E _
    have hne : T q ≠ T r := fun h => hqr (T.injOn hq hr h)
    exact (T.continuousAt hq).tendsto.disjoint (disjoint_nhds_nhds.mpr hne) (T.continuousAt hr)
  · exact ((c2DirectionSphereCore (E := E) (X := X)).continuous_proj.continuousAt).tendsto.disjoint
      (disjoint_nhds_nhds.mpr hp)
      ((c2DirectionSphereCore (E := E) (X := X)).continuous_proj.continuousAt)

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}



end LorentzSpacetimeC2
end SingularityLab.Geometry
