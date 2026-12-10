import SingularityLab.Geometry.NegativeCausalRicciOpen
import SingularityLab.Geometry.RadialWarpControlledAxisBlend
import SingularityLab.Geometry.RadialWarpControlledSliceRicci

/-! The actual open negative-causal-Ricci region of the fixed metric. Its
nonemptiness and whole axis/slice membership are proved, rather than assumed.
No global geodesic or future Good/gates hypothesis is asserted here. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.ControlledTube
open Set
open Minkowski (E4)

def good : Set E4 :=
  {z | z ∈ metric.U ∧ ∀ v : E4, v ≠ 0 → metric.g z v v ≤ 0 → metric.ricci z v v < 0}

theorem isOpen_good : IsOpen good := metric.isOpen_strictNegativeCausalRicciRegion

theorem good_subset_domain : good ⊆ domain := fun _ hz => hz.1

theorem axis_mem_good (t φ : ℝ) : nullCirclePoint t φ ∈ good :=
  ⟨nullCirclePoint_mem_domain t φ, fun V hV hc => metric_axis_ricci_neg t φ V hV hc⟩

theorem unitSliceCoords_subset_good : unitSliceCoords ⊆ good := by
  intro z hz
  let x : OpenMetric.Carrier metric := ⟨z, unitSliceCoords_subset_domain hz⟩
  refine ⟨x.property, ?_⟩
  intro V hV hc
  exact metric_unitSlice_ricci_neg (x := x) hz V hV hc

theorem good_nonempty : good.Nonempty := ⟨nullCirclePoint 0 0, axis_mem_good 0 0⟩

theorem nullCircleCoords_mem_good (s : ℝ) :
    nullCircleCoords collarWarp collarWarp_contDiff (fun t => (collarWarp_bounds t).1) s ∈ good :=
  axis_mem_good _ _

end SingularityLab.Geometry.RadialWarp.ControlledTube
