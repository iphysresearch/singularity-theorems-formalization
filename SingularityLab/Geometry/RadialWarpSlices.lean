import SingularityLab.Geometry.RadialWarpSpacetime

/-! Actual compact radius-one carrier. This establishes compactness and
positivity on its radial-orthogonal planes; the actual embedded-hypersurface
charts and curvature of a later perturbed spacetime are separate obligations. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set Metric Topology
open Minkowski (E4 ev)

/-- The Euclidean radius-one locus in the original coordinate space. -/
def unitSliceCoords : Set E4 := {z | radiusSquare z = 1}
/-- The same locus in the actual punctured carrier, not an unrelated witness. -/
def unitSlice : Set Carrier := {x | radiusSquare (x : E4) = 1}

theorem radiusSquare_ev (i : Fin 4) : radiusSquare (ev i) = 1 := by
  classical
  simp [radiusSquare, ev, Pi.single_apply]
theorem unitSliceCoords_subset_domain : unitSliceCoords ⊆ domain := by
  intro z hz
  change 0 < radiusSquare z
  rw [show radiusSquare z = 1 from hz]
  norm_num
theorem unitSliceCoords_isClosed : IsClosed unitSliceCoords :=
  isClosed_eq radiusSquare_contDiff.continuous continuous_const

theorem unitSliceCoords_norm_le {z : E4} (hz : z ∈ unitSliceCoords) : ‖z‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  have hsq : z i ^ 2 ≤ 1 := by
    have h := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) =>
      sq_nonneg (z j)) (Finset.mem_univ i)
    change z i ^ 2 ≤ radiusSquare z at h
    rwa [show radiusSquare z = 1 from hz] at h
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

theorem unitSliceCoords_isCompact : IsCompact unitSliceCoords := by
  apply (isCompact_closedBall (0 : E4) 1).of_isClosed_subset unitSliceCoords_isClosed
  intro z hz
  simpa [mem_closedBall, dist_eq_norm] using unitSliceCoords_norm_le hz

theorem unitSlice_image : (Subtype.val : Carrier → E4) '' unitSlice = unitSliceCoords := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hz
    exact ⟨⟨z, unitSliceCoords_subset_domain hz⟩, hz, rfl⟩
theorem unitSlice_isCompact : IsCompact unitSlice := by
  apply val_isOpenEmbedding.isEmbedding.isCompact_iff.mpr
  rw [unitSlice_image]
  exact unitSliceCoords_isCompact
theorem unitSlice_isClosed : IsClosed unitSlice := unitSlice_isCompact.isClosed
theorem unitSlice_nonempty : unitSlice.Nonempty := by
  refine ⟨point, ?_⟩
  exact radiusSquare_ev 0

theorem unitSlice_cosmicTime {x : Carrier} (hx : x ∈ unitSlice) : cosmicTime (x : E4) = 0 := by
  simp [cosmicTime, show radiusSquare (x : E4) = 1 from hx]

/-- Positivity of the actual metric on the actual slice's radial-orthogonal plane.
This statement does not replace the later proof of embedded slice charts. -/
theorem unitSlice_spacelike_plane (a : ℝ → ℝ) (hpos : ∀ t, 0 < a t)
    {x : Carrier} (hx : x ∈ unitSlice) {V : E4} (hV : V ≠ 0)
    (hperp : edot (x : E4) V = 0) : 0 < g a (x : E4) V V := by
  apply g_pos_of_perp_radial a (x : E4) x.property (hpos _) V _ hV
  rw [g_radial_left a (x : E4) x.property, hperp]
  simp

end SingularityLab.Geometry.RadialWarp
