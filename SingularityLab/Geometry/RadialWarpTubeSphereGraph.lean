import SingularityLab.Geometry.RadialWarpTubeHypersurfaceRead
import SingularityLab.Geometry.SphereRawDifferential

/-! Actual hemisphere charts of the compact slice in the same Tube carrier.
All coordinate maps, exact images, derivatives and embeddings are constructed.
No embedded-hypersurface or regularity provider is an input. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.Tube
open Set Filter Topology
open SphereChart
open Minkowski (E4)

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hp : ∀ t, 0 < a t)
variable {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
  (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
  (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j))

theorem sphereGraph_mem_U (j : Fin 4) (q : ℝ) (hq : q ^ 2 = 1) (u : E3) :
    rawGraph j q u ∈ (metric a ha hp Q L hQ hL).U := rawGraph_mem_domain j hq u

noncomputable def sphereGraph (j : Fin 4) (q : ℝ) (hq : q ^ 2 = 1) (u : E3) :
    OpenMetric.Carrier (metric a ha hp Q L hQ hL) :=
  ⟨rawGraph j q u, sphereGraph_mem_U ha hp hQ hL j q hq u⟩

theorem sphereGraph_coordinates (j : Fin 4) (q : ℝ) (hq : q ^ 2 = 1) :
    (fun u => (sphereGraph ha hp hQ hL j q hq u : E4)) = rawGraph j q := rfl

theorem sphereGraph_continuous (j : Fin 4) (q : ℝ) (hq : q ^ 2 = 1) :
    Continuous (sphereGraph ha hp hQ hL j q hq) :=
  (rawGraph_continuous j q).subtype_mk _

def graphHemisphere (j : Fin 4) (q : ℝ) : Set (OpenMetric.Carrier (metric a ha hp Q L hQ hL)) :=
  {x | 0 < q * (x : E4) j}

theorem graphHemisphere_isOpen (j : Fin 4) (q : ℝ) :
    IsOpen (graphHemisphere ha hp hQ hL j q) := by
  have hc : Continuous (fun x : OpenMetric.Carrier (metric a ha hp Q L hQ hL) => (x : E4) j) :=
    (continuous_apply j).comp continuous_subtype_val
  exact isOpen_lt continuous_const (continuous_const.mul hc)

theorem sphereGraph_isEmbedding (j : Fin 4) (q : ℝ) (hq : q ^ 2 = 1) :
    IsEmbedding (fun u : D => sphereGraph ha hp hQ hL j q hq (u : E3)) := by
  apply isEmbedding_restrict_of_continuous_retraction
    (p := fun x : OpenMetric.Carrier (metric a ha hp Q L hQ hL) => freeProjection j (x : E4))
    (sphereGraph_continuous ha hp hQ hL j q hq).continuousOn
    ((freeProjection_contDiff j).continuous.comp continuous_subtype_val)
  intro u _
  exact freeProjection_rawGraph j q u

theorem sphereGraph_image (j : Fin 4) (q : ℝ) (hq : q ^ 2 = 1) :
    sphereGraph ha hp hQ hL j q hq '' D =
      unitSlice ha hp hQ hL ∩ graphHemisphere ha hp hQ hL j q := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact rawGraph_hemisphere j hq hu
  · intro hx
    have hi := hemisphere_inverse j hq hx.1 hx.2
    refine ⟨freeProjection j (x : E4), hi.1, ?_⟩
    apply Subtype.ext
    exact hi.2

theorem sphereGraph_spacelikeAt (j : Fin 4) (q : ℝ) (hq : q ^ 2 = 1)
    {u : E3} (hu : u ∈ D) :
    (spacetime ha hp hQ hL).toC2.C2SpacelikeHypersurfaceAt (sphereGraph ha hp hQ hL j q hq) u := by
  apply c2_spacelikeHypersurfaceAt_of_coordinates ha hp hQ hL (sphereGraph ha hp hQ hL j q hq) u
  · change ContDiffAt ℝ 2 (rawGraph j q) u
    exact rawGraph_contDiffAt_two j q hu
  · change Function.Injective (fderiv ℝ (rawGraph j q) u)
    exact rawGraph_fderiv_injective j q hu
  · change ∀ w, radialU (rawGraph j q u) (fderiv ℝ (rawGraph j q) u w) = 0
    exact rawGraph_radialU_fderiv_eq_zero j hq hu

noncomputable def sphereGraph_chart (j : Fin 4) (q : ℝ) (hq : q ^ 2 = 1)
    {u₀ : E3} (hu₀ : u₀ ∈ D) :
    C2EmbeddedCarrierChart (unitSlice ha hp hQ hL) (sphereGraph ha hp hQ hL j q hq) u₀ where
  parameterDomain := D
  parameterOpen := D_isOpen
  base_mem := hu₀
  ambientDomain := graphHemisphere ha hp hQ hL j q
  ambientOpen := graphHemisphere_isOpen ha hp hQ hL j q
  point_mem := (rawGraph_hemisphere j hq hu₀).2
  embedding := sphereGraph_isEmbedding ha hp hQ hL j q hq
  image_eq := sphereGraph_image ha hp hQ hL j q hq

/-- The complete compact embedded spacelike hypersurface uses this same slice. -/
noncomputable def embeddedUnitSlice :
    (spacetime ha hp hQ hL).toC2.C2EmbeddedCompactSpacelikeHypersurface where
  carrier := unitSlice ha hp hQ hL
  nonempty := unitSlice_nonempty ha hp hQ hL
  compact := unitSlice_isCompact ha hp hQ hL
  closed := unitSlice_isClosed ha hp hQ hL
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
    have hq : q ^ 2 = 1 := by
      dsimp [q]
      split <;> norm_num
    have hsign : 0 < q * (x : E4) j := by
      by_cases hpj : 0 < (x : E4) j
      · simpa only [q, if_pos hpj, one_mul] using hpj
      · have hn : (x : E4) j < 0 := lt_of_le_of_ne (le_of_not_gt hpj) hj
        simpa only [q, if_neg hpj, neg_one_mul] using neg_pos.mpr hn
    have hi := hemisphere_inverse j hq (show radiusSquare (x : E4) = 1 from hx) hsign
    refine ⟨sphereGraph ha hp hQ hL j q hq, freeProjection j (x : E4), ?_,
      sphereGraph_spacelikeAt ha hp hQ hL j q hq hi.1, ⟨sphereGraph_chart ha hp hQ hL j q hq hi.1⟩⟩
    apply Subtype.ext
    exact hi.2

theorem spacetime_compactEmbeddedHypersurface :
    Nonempty (spacetime ha hp hQ hL).toC2.C2EmbeddedCompactSpacelikeHypersurface :=
  ⟨embeddedUnitSlice ha hp hQ hL⟩

theorem spacetime_HPInitial : (spacetime ha hp hQ hL).toC2.C2HP1970Initial :=
  Or.inr (Or.inr (spacetime_compactEmbeddedHypersurface ha hp hQ hL))

end SingularityLab.Geometry.RadialWarp.Tube
