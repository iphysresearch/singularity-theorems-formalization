import SingularityLab.Geometry.RadialWarpLocalQuadraticSpacetime
import SingularityLab.Geometry.C2TidalSixCriterion

/-! Full parallel null frames on the same constructed local spacetime and curve.
Only the actual first metric jet is used to transfer the connection; the actual
second jet determines the new tidal matrix. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set Matrix
open Minkowski (E4)

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t)
variable {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
  (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
  (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j))

theorem completeQuadraticNull_gA (V W : ℝ → E4) (s : ℝ) :
    (quadraticLocalSpacetime ha (nullWarpPositive hlower) hQ hL).gA
      (completeQuadraticNull ha hQ hL hlower) V W s =
      (spacetime a ha (nullWarpPositive hlower)).gA (completeNullCircle a ha hlower) V W s := by
  rw [quadraticLocalSpacetime, OpenMetric.spacetime_gA]
  change (quadraticLocalMetric a ha (nullWarpPositive hlower) Q L hQ hL).g
    (nullCircleCoords a ha hlower s) (V s) (W s) = _
  rw [(quadraticLocalMetric_null_firstJet ha hlower hQ hL s).1]
  rfl

theorem completeQuadraticNull_covDA (V : ℝ → E4) (s : ℝ) :
    (quadraticLocalSpacetime ha (nullWarpPositive hlower) hQ hL).covDA
      (completeQuadraticNull ha hQ hL hlower) V s =
      (spacetime a ha (nullWarpPositive hlower)).covDA (completeNullCircle a ha hlower) V s := by
  rw [quadraticLocalSpacetime, OpenMetric.spacetime_covDA, covDA_coordinate]
  change deriv V s + (quadraticLocalMetric a ha (nullWarpPositive hlower) Q L hQ hL).Γ
    (nullCircleCoords a ha hlower s) (deriv (nullCircleCoords a ha hlower) s) (V s) = _
  rw [LorentzMetric.Γ_eq_of_firstJet
    (quadraticLocalMetric_null_firstJet ha hlower hQ hL s).1
    (quadraticLocalMetric_null_firstJet ha hlower hQ hL s).2]
  rfl

theorem completeQuadraticNull_parallelAt_iff (V : ℝ → E4) (s : ℝ) :
    (quadraticLocalSpacetime ha (nullWarpPositive hlower) hQ hL).ParallelAt
      (completeQuadraticNull ha hQ hL hlower) V s ↔
      (spacetime a ha (nullWarpPositive hlower)).ParallelAt
        (completeNullCircle a ha hlower) V s := by
  unfold LorentzSpacetime.ParallelAt
  rw [OpenMetric.chartAt_eq, OpenMetric.rep_chart_id, chartAt_eq, rep_chart_id,
    completeQuadraticNull_covDA]

theorem completeQuadraticNull_nullFrame :
    (quadraticLocalSpacetime ha (nullWarpPositive hlower) hQ hL).IsNullFrameAlong
      (completeQuadraticNull ha hQ hL hlower) (nullCompanionField a ha hlower)
      (nullScreenField a ha hlower) univ := by
  have hF := completeNullCircle_nullFrame ha hlower
  have hv : vel (E := E4) (completeQuadraticNull ha hQ hL hlower) =
      vel (E := E4) (completeNullCircle a ha hlower) := by
    funext s
    rw [completeQuadraticNull_vel, completeNullCircle_vel]
  refine ⟨completeQuadraticNull_isSpacetimeGeodesic ha hQ hL hlower,
    fun s hs => (completeQuadraticNull_parallelAt_iff ha hlower hQ hL _ s).mpr (hF.parallel_l s hs),
    fun i s hs => (completeQuadraticNull_parallelAt_iff ha hlower hQ hL _ s).mpr (hF.parallel i s hs),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [completeQuadraticNull_gA, hv]
    exact hF.null s hs
  · intro s hs
    rw [completeQuadraticNull_gA]
    exact hF.null_l s hs
  · intro s hs
    rw [completeQuadraticNull_gA, hv]
    exact hF.cross s hs
  · intro s hs i
    rw [completeQuadraticNull_gA, hv]
    exact hF.perp_k s hs i
  · intro s hs i
    rw [completeQuadraticNull_gA]
    exact hF.perp_l s hs i
  · intro s hs i j
    rw [completeQuadraticNull_gA]
    exact hF.orthonormal s hs i j

theorem completeQuadraticNull_tidalA (s : ℝ) :
    (quadraticLocalSpacetime ha (nullWarpPositive hlower) hQ hL).tidalA
      (completeQuadraticNull ha hQ hL hlower) (nullScreenField a ha hlower) s =
      nullPointTidalScalar a (nullTime a ha hlower s) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (2 * a (nullTime a ha hlower s) ^ 2)⁻¹ •
          (Q (nullTime a ha hlower s) + (Q (nullTime a ha hlower s)).transpose) := by
  have h := quadraticLocalMetric_tidal ha (nullWarpPositive hlower) hQ hL
    (nullTime a ha hlower s) (nullAngle a ha hlower s)
  convert h using 1
  ext i j
  simp only [LorentzSpacetime.tidalA, LorentzSpacetime.gA, LorentzSpacetime.riemA,
    quadraticLocalSpacetime, OpenMetric.spacetime_met, OpenMetric.chartAt_apply,
    completeQuadraticNull_val, completeQuadraticNull_vel, nullCircleVelocity_eq_pointK,
    nullScreenField, nullCircleCoords, quadraticPointTidal] <;> rfl

theorem completeQuadraticNull_ricA_trace (s : ℝ) :
    (quadraticLocalSpacetime ha (nullWarpPositive hlower) hQ hL).ricA
      (completeQuadraticNull ha hQ hL hlower) s =
      ((quadraticLocalSpacetime ha (nullWarpPositive hlower) hQ hL).tidalA
        (completeQuadraticNull ha hQ hL hlower) (nullScreenField a ha hlower) s).trace := by
  symm
  exact (quadraticLocalSpacetime ha (nullWarpPositive hlower) hQ hL).tidalA_trace_null
    (completeQuadraticNull_nullFrame ha hlower hQ hL) (by simpa using Minkowski.finrank_E4) (mem_univ s)

theorem c2_completeQuadraticNull_nullFrame :
    (quadraticLocalSpacetime ha (nullWarpPositive hlower) hQ hL).toC2.IsNullFrameAlong
      (completeQuadraticNull ha hQ hL hlower) (nullCompanionField a ha hlower)
      (nullScreenField a ha hlower) univ :=
  ((quadraticLocalSpacetime ha (nullWarpPositive hlower) hQ hL).toC2_nullFrame_iff _ _ _ _).mpr
    (completeQuadraticNull_nullFrame ha hlower hQ hL)

theorem c2_completeQuadraticNull_tidalA (s : ℝ) :
    (quadraticLocalSpacetime ha (nullWarpPositive hlower) hQ hL).toC2.tidalA
      (completeQuadraticNull ha hQ hL hlower) (nullScreenField a ha hlower) s =
      nullPointTidalScalar a (nullTime a ha hlower s) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (2 * a (nullTime a ha hlower s) ^ 2)⁻¹ •
          (Q (nullTime a ha hlower s) + (Q (nullTime a ha hlower s)).transpose) :=
  completeQuadraticNull_tidalA ha hlower hQ hL s

/-- The preset matrix is evaluated on the actual curvature of this same curve.
Its negative direction is a transparent finite-dimensional control hypothesis. -/
theorem completeQuadraticNull_conjugate_of_prescribed_matrix_neg
    {u v : ℝ} (huv : u < v) (δ ω : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hneg : ∃ c : MatrixODE.TidalSix → ℝ, c ⬝ᵥ
      (MatrixODE.tidalSixMatrix
        (fun s => nullPointTidalScalar a (nullTime a ha hlower s) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (2 * a (nullTime a ha hlower s) ^ 2)⁻¹ •
            (Q (nullTime a ha hlower s) + (Q (nullTime a ha hlower s)).transpose))
        (MatrixODE.tidalEndpointCutoff δ) u v ω *ᵥ c) < 0) :
    ∃ t ∈ Ioc u v,
      (quadraticLocalSpacetime ha (nullWarpPositive hlower) hQ hL).toC2.IsConjugateAlong
        (completeQuadraticNull ha hQ hL hlower) univ u t := by
  have hK := funext (c2_completeQuadraticNull_tidalA ha hlower hQ hL)
  rw [← hK] at hneg
  exact LorentzSpacetimeC2.c2_null_pair_of_prescribedTidalSixMatrix_neg
    Minkowski.finrank_E4 (c2_completeQuadraticNull_nullFrame ha hlower hQ hL) huv
    (subset_univ _) δ ω hδ hδ' hneg

end SingularityLab.Geometry.RadialWarp
