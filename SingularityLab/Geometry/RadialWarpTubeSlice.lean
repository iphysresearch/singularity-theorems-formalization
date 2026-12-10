import SingularityLab.Geometry.RadialWarpTubeSpacetime
import SingularityLab.Geometry.RadialWarpSlices

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.Tube
open Set Metric Topology Filter ContinuousLinearMap
open Minkowski (E4 ev)

/-- Actual positive metric on the cosmic-time-orthogonal plane, throughout R>0. -/
theorem metricField_pos_of_radialU_zero (a : ℝ → ℝ) (hp : ∀ t, 0 < a t)
    (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) {z : E4} (hz : z ∈ domain)
    {V : E4} (hV : V ≠ 0) (hU : radialU z V = 0) :
    0 < metricField a Q L z V V := by
  by_cases hW : z ∈ angularDomain
  · have hs := weighted_amplitude_bounds a Q L hz
    have hP := DoubleNullUpdate.positiveRemainder_pos
      (A := cutoff a Q L z * quadraticAmplitude a Q z)
      (B := cutoff a Q L z * quadraticAmplitude a L z)
      (isLorentzian_g a z hz (hp _)) (g_time_time a z hz)
      (angularSpaceVector_unit a hW (hp _).ne') (angularSpaceVector_perp_time a hz)
      hs.1 hs.2 hV
    have hu0 : DoubleNullUpdate.timeCoordinate (g a z) (timeVector z) V = 0 := by
      simpa only [DoubleNullUpdate.timeCoordinate, g_radial_left a z hz, neg_neg, radialU] using hU
    have hId := DoubleNullUpdate.self_eq_positiveRemainder
      (A := cutoff a Q L z * quadraticAmplitude a Q z)
      (B := cutoff a Q L z * quadraticAmplitude a L z)
      (g_symm a z) (g_time_time a z hz) (angularSpaceVector_unit a hW (hp _).ne')
      (angularSpaceVector_perp_time a hz) V
    simp only [hu0, mul_zero, zero_mul, add_zero] at hId
    rw [metricField_eq_updated a Q L hW (hp _).ne', hId]
    exact hP
  · rw [metricField_eq_g_of_not_angular a Q L hz hW]
    apply g_pos_of_perp_radial a z hz (hp _) V _ hV
    rw [g_radial_left a z hz]
    change -radialU z V = 0
    rw [hU, neg_zero]

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hp : ∀ t, 0 < a t)
variable {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
  (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
  (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j))

/-- The actual radius-one locus in this constructed Tube metric's own open carrier. -/
def unitSlice : Set (OpenMetric.Carrier (metric a ha hp Q L hQ hL)) :=
  {x | radiusSquare (x : E4) = 1}

theorem unitSlice_image :
    (Subtype.val : OpenMetric.Carrier (metric a ha hp Q L hQ hL) → E4) '' unitSlice ha hp hQ hL =
      unitSliceCoords := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hz
    exact ⟨⟨z, unitSliceCoords_subset_domain hz⟩, hz, rfl⟩

theorem unitSlice_isCompact : IsCompact (unitSlice ha hp hQ hL) := by
  apply (OpenMetric.val_isOpenEmbedding (metric a ha hp Q L hQ hL)).isEmbedding.isCompact_iff.mpr
  rw [unitSlice_image]
  exact unitSliceCoords_isCompact

theorem unitSlice_isClosed : IsClosed (unitSlice ha hp hQ hL) :=
  (unitSlice_isCompact ha hp hQ hL).isClosed

theorem unitSlice_nonempty : (unitSlice ha hp hQ hL).Nonempty := by
  refine ⟨⟨ev 0, unitSliceCoords_subset_domain (radiusSquare_ev 0)⟩, ?_⟩
  exact radiusSquare_ev 0

/-- Every point of the whole formerly omitted W=0 circle is retained in the same actual carrier. -/
theorem unitSlice_angular_circle (u v : ℝ) (huv : u^2 + v^2 = 1) :
    ∃ x : OpenMetric.Carrier (metric a ha hp Q L hQ hL),
      x ∈ unitSlice ha hp hQ hL ∧ (x : E4) = ![0, 0, u, v] := by
  have hR : radiusSquare (![0, 0, u, v] : E4) = 1 := by
    simp [radiusSquare, Fin.sum_univ_four, huv]
  exact ⟨⟨![0, 0, u, v], unitSliceCoords_subset_domain hR⟩, hR, rfl⟩

theorem unitSlice_cosmicTime {x : OpenMetric.Carrier (metric a ha hp Q L hQ hL)}
    (hx : x ∈ unitSlice ha hp hQ hL) : cosmicTime (x : E4) = 0 := by
  simp [cosmicTime, show radiusSquare (x : E4) = 1 from hx]

/-- Positive actual metric on the explicit radial-orthogonal plane; no embedded-chart claim. -/
theorem unitSlice_positive_plane {x : OpenMetric.Carrier (metric a ha hp Q L hQ hL)}
    (hx : x ∈ unitSlice ha hp hQ hL) {V : E4} (hV : V ≠ 0) (hperp : radialU (x : E4) V = 0) :
    0 < (metric a ha hp Q L hQ hL).g (x : E4) V V :=
  metricField_pos_of_radialU_zero a hp Q L x.property hV hperp

theorem unitSlice_positive_plane_edot {x : OpenMetric.Carrier (metric a ha hp Q L hQ hL)}
    (hx : x ∈ unitSlice ha hp hQ hL) {V : E4} (hV : V ≠ 0) (hperp : edot (x : E4) V = 0) :
    0 < (metric a ha hp Q L hQ hL).g (x : E4) V V := by
  apply unitSlice_positive_plane ha hp hQ hL hx hV
  simp [radialU, hperp]

theorem unitSlice_spacetime_positive_plane {x : OpenMetric.Carrier (metric a ha hp Q L hQ hL)}
    (hx : x ∈ unitSlice ha hp hQ hL) {V : E4} (hV : V ≠ 0) (hperp : radialU (x : E4) V = 0) :
    0 < ((spacetime ha hp hQ hL).met x).g (chartAt E4 x x) V V :=
  metricField_pos_of_radialU_zero a hp Q L x.property hV hperp

end SingularityLab.Geometry.RadialWarp.Tube
