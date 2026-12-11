import SingularityLab.Geometry.RadialWarpControlledRestriction
import SingularityLab.Geometry.RadialWarpTubeSphereGraph

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.ControlledTube.RestrictedSlice
open Set Filter Topology SphereChart
open Minkowski (E4 ev)

variable (V : Set E4) (hV : IsOpen V) (hVG : V ⊆ good)
variable (hSlice : unitSliceCoords ⊆ V)

abbrev Carrier := OpenMetric.Carrier (restrictedMetric V hV hVG)

def anchor : Carrier V hV hVG := ⟨ev 0, hSlice (radiusSquare_ev 0)⟩

include hSlice in
theorem carrier_nonempty_of_slice : Nonempty (Carrier V hV hVG) :=
  ⟨anchor V hV hVG hSlice⟩

/-- Coordinates are total, without requiring ALL rawGraph values to lie in V. -/
def graphCoordinates (j : Fin 4) (q : ℝ) (u : E3) : E4 := by
  classical
  exact if u ∈ D then rawGraph j q u else ev 0

theorem graphCoordinates_eq_of_mem (j : Fin 4) (q : ℝ) {u : E3} (hu : u ∈ D) :
    graphCoordinates j q u = rawGraph j q u := by simp only [graphCoordinates, if_pos hu]

include hSlice in
theorem graphCoordinates_mem_V (j : Fin 4) (q : ℝ) (hq : q^2 = 1) (u : E3) :
    graphCoordinates j q u ∈ V := by
  by_cases hu : u ∈ D
  · rw [graphCoordinates_eq_of_mem j q hu]
    exact hSlice (rawGraph_hemisphere j hq hu).1
  · simp only [graphCoordinates, if_neg hu]
    exact hSlice (radiusSquare_ev 0)

def graph (j : Fin 4) (q : ℝ) (hq : q^2 = 1) (u : E3) : Carrier V hV hVG :=
  ⟨graphCoordinates j q u, graphCoordinates_mem_V V hSlice j q hq u⟩

@[simp] theorem graph_coordinates (j : Fin 4) (q : ℝ) (hq : q^2 = 1) (u : E3) :
    (graph V hV hVG hSlice j q hq u : E4) = graphCoordinates j q u := rfl

theorem graph_val_of_mem (j : Fin 4) (q : ℝ) (hq : q^2 = 1) {u : E3} (hu : u ∈ D) :
    (graph V hV hVG hSlice j q hq u : E4) = rawGraph j q u :=
  graphCoordinates_eq_of_mem j q hu

/-- Real neighborhood equality, before taking any derivative. -/
theorem graph_val_germ (j : Fin 4) (q : ℝ) (hq : q^2 = 1) {u : E3} (hu : u ∈ D) :
    (fun v => (graph V hV hVG hSlice j q hq v : E4)) =ᶠ[𝓝 u] rawGraph j q := by
  filter_upwards [D_isOpen.mem_nhds hu] with v hv
  exact graph_val_of_mem V hV hVG hSlice j q hq hv

theorem graph_val_contDiffAt_two (j : Fin 4) (q : ℝ) (hq : q^2 = 1)
    {u : E3} (hu : u ∈ D) :
    ContDiffAt ℝ 2 (fun v => (graph V hV hVG hSlice j q hq v : E4)) u :=
  (rawGraph_contDiffAt_two j q hu).congr_of_eventuallyEq
    (graph_val_germ V hV hVG hSlice j q hq hu)

theorem graph_val_fderiv (j : Fin 4) (q : ℝ) (hq : q^2 = 1) {u : E3} (hu : u ∈ D) :
    fderiv ℝ (fun v => (graph V hV hVG hSlice j q hq v : E4)) u =
      fderiv ℝ (rawGraph j q) u :=
  (graph_val_germ V hV hVG hSlice j q hq hu).fderiv_eq

theorem graph_val_fderiv_injective (j : Fin 4) (q : ℝ) (hq : q^2 = 1)
    {u : E3} (hu : u ∈ D) :
    Function.Injective (fderiv ℝ (fun v => (graph V hV hVG hSlice j q hq v : E4)) u) := by
  rw [graph_val_fderiv V hV hVG hSlice j q hq hu]
  exact rawGraph_fderiv_injective j q hu

theorem graph_val_radialU_fderiv (j : Fin 4) (q : ℝ) (hq : q^2 = 1)
    {u : E3} (hu : u ∈ D) :
    ∀ w, radialU (graph V hV hVG hSlice j q hq u : E4)
      (fderiv ℝ (fun v => (graph V hV hVG hSlice j q hq v : E4)) u w) = 0 := by
  rw [graph_val_of_mem V hV hVG hSlice j q hq hu,
    graph_val_fderiv V hV hVG hSlice j q hq hu]
  exact rawGraph_radialU_fderiv_eq_zero j hq hu

theorem graph_continuousOn (j : Fin 4) (q : ℝ) (hq : q^2 = 1) :
    ContinuousOn (graph V hV hVG hSlice j q hq) D := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun u : D => graph V hV hVG hSlice j q hq (u : E3))
  have he : (fun u : D => graph V hV hVG hSlice j q hq (u : E3)) =
      (fun u : D => (⟨rawGraph j q (u : E3),
        hSlice (rawGraph_hemisphere j hq u.property).1⟩ : Carrier V hV hVG)) := by
    funext u
    apply Subtype.ext
    exact graph_val_of_mem V hV hVG hSlice j q hq u.property
  rw [he]
  exact ((rawGraph_continuous j q).comp continuous_subtype_val).subtype_mk _

theorem graph_isEmbedding (j : Fin 4) (q : ℝ) (hq : q^2 = 1) :
    IsEmbedding (fun u : D => graph V hV hVG hSlice j q hq (u : E3)) := by
  apply isEmbedding_restrict_of_continuous_retraction
    (p := fun x : Carrier V hV hVG => freeProjection j (x : E4))
    (graph_continuousOn V hV hVG hSlice j q hq)
    ((freeProjection_contDiff j).continuous.comp continuous_subtype_val)
  intro u hu
  rw [graph_val_of_mem V hV hVG hSlice j q hq hu]
  exact freeProjection_rawGraph j q u

variable [Nonempty (Carrier V hV hVG)]

/-- This is the new actual atlas; no chart is transported from the old carrier. -/
theorem surfRead_eq (σ : E3 → Carrier V hV hVG) (u₀ : E3) :
    SG32Spec.surfRead (E := E4) σ u₀ = fun u => (σ u : E4) := by
  funext u
  exact OpenMetric.chartAt_apply _ _ _

theorem surfTan_eq (σ : E3 → Carrier V hV hVG) (u₀ w : E3) :
    SG32Spec.surfTan σ u₀ w = fderiv ℝ (fun u => (σ u : E4)) u₀ w := by
  unfold SG32Spec.surfTan
  rw [surfRead_eq V hV hVG]

theorem gBase_eq (σ : E3 → Carrier V hV hVG) (u₀ : E3) :
    SG32Spec.gBase (restrictedSpacetime V hV hVG).toC2 σ u₀ = metric.g (σ u₀ : E4) := rfl

/-- Generic reader consumes only actual coordinates/DF; graph lemmas eliminate these later. -/
theorem spacelikeAt_of_coordinates (σ : E3 → Carrier V hV hVG) (u₀ : E3)
    (hc : ContDiffAt ℝ 2 (fun u => (σ u : E4)) u₀)
    (hinj : Function.Injective (fderiv ℝ (fun u => (σ u : E4)) u₀))
    (hperp : ∀ w, radialU (σ u₀ : E4) (fderiv ℝ (fun u => (σ u : E4)) u₀ w) = 0) :
    (restrictedSpacetime V hV hVG).toC2.C2SpacelikeHypersurfaceAt σ u₀ := by
  refine ⟨?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun u => by
      rw [OpenMetric.chartAt_eq, OpenMetric.chart_source]
      exact mem_univ (σ u)
  · rw [surfRead_eq V hV hVG]
    exact hc
  · intro w hw
    rw [gBase_eq V hV hVG, surfTan_eq V hV hVG]
    apply Tube.metricField_pos_of_radialU_zero collarWarp collarWarp_pos Q L
      (hVG (σ u₀).property).1 ?_ (hperp w)
    intro hz
    exact hw (hinj (by simpa only [map_zero] using hz))

theorem graph_spacelikeAt (j : Fin 4) (q : ℝ) (hq : q^2 = 1)
    {u : E3} (hu : u ∈ D) :
    (restrictedSpacetime V hV hVG).toC2.C2SpacelikeHypersurfaceAt
      (graph V hV hVG hSlice j q hq) u := by
  apply spacelikeAt_of_coordinates V hV hVG (graph V hV hVG hSlice j q hq) u
  · exact graph_val_contDiffAt_two V hV hVG hSlice j q hq hu
  · exact graph_val_fderiv_injective V hV hVG hSlice j q hq hu
  · exact graph_val_radialU_fderiv V hV hVG hSlice j q hq hu

end SingularityLab.Geometry.RadialWarp.ControlledTube.RestrictedSlice
