import SingularityLab.Geometry.RadialWarpRestrictedSphereGraph

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.ControlledTube.RestrictedSlice
open Set Filter Topology SphereChart
open Minkowski (E4 ev)

variable (V : Set E4) (hV : IsOpen V) (hVG : V ⊆ good)
variable (hSlice : unitSliceCoords ⊆ V)
variable [Nonempty (Carrier V hV hVG)]

def unitSlice : Set (Carrier V hV hVG) := {x | radiusSquare (x : E4) = 1}

include hSlice in
theorem unitSlice_image :
    (Subtype.val : Carrier V hV hVG → E4) '' unitSlice V hV hVG = unitSliceCoords := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hz
    exact ⟨⟨z, hSlice hz⟩, hz, rfl⟩

include hSlice in
theorem unitSlice_isCompact : IsCompact (unitSlice V hV hVG) := by
  apply (OpenMetric.val_isOpenEmbedding (restrictedMetric V hV hVG)).isEmbedding.isCompact_iff.mpr
  rw [unitSlice_image V hV hVG hSlice]
  exact unitSliceCoords_isCompact

include hSlice in
theorem unitSlice_isClosed : IsClosed (unitSlice V hV hVG) :=
  (unitSlice_isCompact V hV hVG hSlice).isClosed

include hSlice in
theorem unitSlice_nonempty : (unitSlice V hV hVG).Nonempty :=
  ⟨anchor V hV hVG hSlice, radiusSquare_ev 0⟩

include hSlice in
/-- This is the whole W=0 circle on the new slice, not only a point or hemisphere. -/
theorem unitSlice_angular_circle (u v : ℝ) (huv : u^2+v^2 = 1) :
    ∃ x : Carrier V hV hVG,
      x ∈ unitSlice V hV hVG ∧ (x : E4) = ![0,0,u,v] := by
  have hR : radiusSquare (![0,0,u,v] : E4) = 1 := by
    simp [radiusSquare, Fin.sum_univ_four, huv]
  exact ⟨⟨![0,0,u,v], hSlice hR⟩, hR, rfl⟩

def graphHemisphere (j : Fin 4) (q : ℝ) : Set (Carrier V hV hVG) :=
  {x | 0 < q * (x : E4) j}

theorem graphHemisphere_isOpen (j : Fin 4) (q : ℝ) :
    IsOpen (graphHemisphere V hV hVG j q) := by
  have hc : Continuous (fun x : Carrier V hV hVG => (x : E4) j) :=
    (continuous_apply j).comp continuous_subtype_val
  exact isOpen_lt continuous_const (continuous_const.mul hc)

/-- Exact image in the NEW carrier; fallback values outside D play no role. -/
theorem graph_image (j : Fin 4) (q : ℝ) (hq : q^2 = 1) :
    graph V hV hVG hSlice j q hq '' D =
      unitSlice V hV hVG ∩ graphHemisphere V hV hVG j q := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    change radiusSquare (graph V hV hVG hSlice j q hq u : E4) = 1 ∧
      0 < q * (graph V hV hVG hSlice j q hq u : E4) j
    rw [graph_val_of_mem V hV hVG hSlice j q hq hu]
    exact rawGraph_hemisphere j hq hu
  · intro hx
    have hi := hemisphere_inverse j hq hx.1 hx.2
    refine ⟨freeProjection j (x : E4), hi.1, ?_⟩
    apply Subtype.ext
    rw [graph_val_of_mem V hV hVG hSlice j q hq hi.1]
    exact hi.2

def graph_chart (j : Fin 4) (q : ℝ) (hq : q^2 = 1)
    {u₀ : E3} (hu₀ : u₀ ∈ D) :
    C2EmbeddedCarrierChart (unitSlice V hV hVG) (graph V hV hVG hSlice j q hq) u₀ where
  parameterDomain := D
  parameterOpen := D_isOpen
  base_mem := hu₀
  ambientDomain := graphHemisphere V hV hVG j q
  ambientOpen := graphHemisphere_isOpen V hV hVG j q
  point_mem := by
    change 0 < q * (graph V hV hVG hSlice j q hq u₀ : E4) j
    rw [graph_val_of_mem V hV hVG hSlice j q hq hu₀]
    exact (rawGraph_hemisphere j hq hu₀).2
  embedding := graph_isEmbedding V hV hVG hSlice j q hq
  image_eq := graph_image V hV hVG hSlice j q hq

/-- The same new spacetime receives the explicitly constructed complete slice. -/
def embeddedUnitSlice :
    (restrictedSpacetime V hV hVG).toC2.C2EmbeddedCompactSpacelikeHypersurface where
  carrier := unitSlice V hV hVG
  nonempty := unitSlice_nonempty V hV hVG hSlice
  compact := unitSlice_isCompact V hV hVG hSlice
  closed := unitSlice_isClosed V hV hVG hSlice
  local_spacelike := by
    intro x hx
    have hj : ∃ j : Fin 4, (x : E4) j ≠ 0 := by
      classical
      by_contra hh
      push_neg at hh
      have hz : radiusSquare (x : E4) = 0 := by simp [radiusSquare, hh]
      have hr : radiusSquare (x : E4) = 1 := hx
      linarith
    obtain ⟨j, hj⟩ := hj
    let q : ℝ := if 0 < (x : E4) j then 1 else -1
    have hq : q^2 = 1 := by dsimp [q]; split <;> norm_num
    have hsign : 0 < q * (x : E4) j := by
      by_cases hpj : 0 < (x : E4) j
      · simpa only [q, if_pos hpj, one_mul] using hpj
      · have hn : (x : E4) j < 0 := lt_of_le_of_ne (le_of_not_gt hpj) hj
        simpa only [q, if_neg hpj, neg_one_mul] using neg_pos.mpr hn
    have hi := hemisphere_inverse j hq (show radiusSquare (x : E4) = 1 from hx) hsign
    refine ⟨graph V hV hVG hSlice j q hq, freeProjection j (x : E4), ?_,
      graph_spacelikeAt V hV hVG hSlice j q hq hi.1,
      ⟨graph_chart V hV hVG hSlice j q hq hi.1⟩⟩
    apply Subtype.ext
    rw [graph_val_of_mem V hV hVG hSlice j q hq hi.1]
    exact hi.2

include hSlice in
theorem restrictedSpacetime_HPInitial : (restrictedSpacetime V hV hVG).toC2.C2HP1970Initial :=
  Or.inr (Or.inr ⟨embeddedUnitSlice V hV hVG hSlice⟩)

/-- For the specific open Good domain, hSigma is a previously proved inclusion. -/
def negativeRegionEmbeddedUnitSlice :
    negativeRegionSpacetime.toC2.C2EmbeddedCompactSpacelikeHypersurface :=
  embeddedUnitSlice good isOpen_good subset_rfl unitSliceCoords_subset_good

theorem negativeRegionSpacetime_HPInitial : negativeRegionSpacetime.toC2.C2HP1970Initial :=
  Or.inr (Or.inr ⟨negativeRegionEmbeddedUnitSlice⟩)

end SingularityLab.Geometry.RadialWarp.ControlledTube.RestrictedSlice
