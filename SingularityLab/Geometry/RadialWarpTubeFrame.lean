import SingularityLab.Geometry.RadialWarpTubeNull
import SingularityLab.Geometry.C2TidalSixCriterion

/-! Full parallel null frames on the same constructed full-domain spacetime and curve.
Only the actual first metric jet is used to transfer the connection; the actual
second jet determines the new tidal matrix. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.Tube
open Set Matrix
open Minkowski (E4)

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t)
variable {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
  (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
  (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j))

theorem completeNull_gA (V W : ℝ → E4) (s : ℝ) :
    (spacetime ha (nullWarpPositive hlower) hQ hL).gA
      (completeNull ha hlower hQ hL) V W s =
      (RadialWarp.spacetime a ha (nullWarpPositive hlower)).gA (completeNullCircle a ha hlower) V W s := by
  rw [spacetime, OpenMetric.spacetime_gA]
  change (metric a ha (nullWarpPositive hlower) Q L hQ hL).g
    (nullCircleCoords a ha hlower s) (V s) (W s) = _
  rw [(metric_null_firstJet ha hlower hQ hL s).1]
  rfl

theorem completeNull_covDA (V : ℝ → E4) (s : ℝ) :
    (spacetime ha (nullWarpPositive hlower) hQ hL).covDA
      (completeNull ha hlower hQ hL) V s =
      (RadialWarp.spacetime a ha (nullWarpPositive hlower)).covDA (completeNullCircle a ha hlower) V s := by
  rw [spacetime, OpenMetric.spacetime_covDA, covDA_coordinate]
  change deriv V s + (metric a ha (nullWarpPositive hlower) Q L hQ hL).Γ
    (nullCircleCoords a ha hlower s) (deriv (nullCircleCoords a ha hlower) s) (V s) = _
  rw [LorentzMetric.Γ_eq_of_firstJet
    (metric_null_firstJet ha hlower hQ hL s).1
    (metric_null_firstJet ha hlower hQ hL s).2]
  rfl

theorem completeNull_parallelAt_iff (V : ℝ → E4) (s : ℝ) :
    (spacetime ha (nullWarpPositive hlower) hQ hL).ParallelAt
      (completeNull ha hlower hQ hL) V s ↔
      (RadialWarp.spacetime a ha (nullWarpPositive hlower)).ParallelAt
        (completeNullCircle a ha hlower) V s := by
  unfold LorentzSpacetime.ParallelAt
  simp only [OpenMetric.chartAt_eq, OpenMetric.rep_chart_id, RadialWarp.chartAt_eq,
    RadialWarp.rep_chart_id, completeNull_covDA]

theorem completeNull_nullFrame :
    (spacetime ha (nullWarpPositive hlower) hQ hL).IsNullFrameAlong
      (completeNull ha hlower hQ hL) (nullCompanionField a ha hlower)
      (nullScreenField a ha hlower) univ := by
  have hF := completeNullCircle_nullFrame ha hlower
  have hv : vel (E := E4) (completeNull ha hlower hQ hL) =
      vel (E := E4) (completeNullCircle a ha hlower) := by
    funext s
    rw [completeNull_vel, completeNullCircle_vel]
  refine ⟨completeNull_isSpacetimeGeodesic ha hlower hQ hL,
    fun s hs => (completeNull_parallelAt_iff ha hlower hQ hL _ s).mpr (hF.parallel_l s hs),
    fun i s hs => (completeNull_parallelAt_iff ha hlower hQ hL _ s).mpr (hF.parallel i s hs),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [completeNull_gA, hv]
    exact hF.null s hs
  · intro s hs
    rw [completeNull_gA]
    exact hF.null_l s hs
  · intro s hs
    rw [completeNull_gA, hv]
    exact hF.cross s hs
  · intro s hs i
    rw [completeNull_gA, hv]
    exact hF.perp_k s hs i
  · intro s hs i
    rw [completeNull_gA]
    exact hF.perp_l s hs i
  · intro s hs i j
    rw [completeNull_gA]
    exact hF.orthonormal s hs i j

theorem completeNull_tidalA (s : ℝ) :
    (spacetime ha (nullWarpPositive hlower) hQ hL).tidalA
      (completeNull ha hlower hQ hL) (nullScreenField a ha hlower) s =
      nullPointTidalScalar a (nullTime a ha hlower s) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (2 * a (nullTime a ha hlower s) ^ 2)⁻¹ •
          (Q (nullTime a ha hlower s) + (Q (nullTime a ha hlower s)).transpose) := by
  have h := metric_tidal ha (nullWarpPositive hlower) hQ hL
    (nullTime a ha hlower s) (nullAngle a ha hlower s)
  convert h using 1
  ext i j
  simp only [LorentzSpacetime.tidalA, LorentzSpacetime.gA, LorentzSpacetime.riemA,
    spacetime, OpenMetric.spacetime_met, OpenMetric.chartAt_apply,
    completeNull_val, completeNull_vel, nullCircleVelocity_eq_pointK,
    nullScreenField, nullCircleCoords, quadraticPointTidal] <;> rfl

theorem completeNull_ricA_trace (s : ℝ) :
    (spacetime ha (nullWarpPositive hlower) hQ hL).ricA
      (completeNull ha hlower hQ hL) s =
      ((spacetime ha (nullWarpPositive hlower) hQ hL).tidalA
        (completeNull ha hlower hQ hL) (nullScreenField a ha hlower) s).trace := by
  symm
  exact (spacetime ha (nullWarpPositive hlower) hQ hL).tidalA_trace_null
    (completeNull_nullFrame ha hlower hQ hL) (by simpa using Minkowski.finrank_E4) (mem_univ s)

theorem c2_completeNull_nullFrame :
    (spacetime ha (nullWarpPositive hlower) hQ hL).toC2.IsNullFrameAlong
      (completeNull ha hlower hQ hL) (nullCompanionField a ha hlower)
      (nullScreenField a ha hlower) univ :=
  ((spacetime ha (nullWarpPositive hlower) hQ hL).toC2_nullFrame_iff _ _ _ _).mpr
    (completeNull_nullFrame ha hlower hQ hL)

theorem c2_completeNull_tidalA (s : ℝ) :
    (spacetime ha (nullWarpPositive hlower) hQ hL).toC2.tidalA
      (completeNull ha hlower hQ hL) (nullScreenField a ha hlower) s =
      nullPointTidalScalar a (nullTime a ha hlower s) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (2 * a (nullTime a ha hlower s) ^ 2)⁻¹ •
          (Q (nullTime a ha hlower s) + (Q (nullTime a ha hlower s)).transpose) :=
  completeNull_tidalA ha hlower hQ hL s

/-- The preset matrix is evaluated on the actual curvature of this same curve.
Its negative direction is a transparent finite-dimensional control hypothesis. -/
theorem completeNull_conjugate_of_prescribed_matrix_neg
    {u v : ℝ} (huv : u < v) (δ ω : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hneg : ∃ c : MatrixODE.TidalSix → ℝ, c ⬝ᵥ
      (MatrixODE.tidalSixMatrix
        (fun s => nullPointTidalScalar a (nullTime a ha hlower s) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (2 * a (nullTime a ha hlower s) ^ 2)⁻¹ •
            (Q (nullTime a ha hlower s) + (Q (nullTime a ha hlower s)).transpose))
        (MatrixODE.tidalEndpointCutoff δ) u v ω *ᵥ c) < 0) :
    ∃ t ∈ Ioc u v,
      (spacetime ha (nullWarpPositive hlower) hQ hL).toC2.IsConjugateAlong
        (completeNull ha hlower hQ hL) univ u t := by
  have hK := funext (c2_completeNull_tidalA ha hlower hQ hL)
  rw [← hK] at hneg
  exact LorentzSpacetimeC2.c2_null_pair_of_prescribedTidalSixMatrix_neg
    Minkowski.finrank_E4 (c2_completeNull_nullFrame ha hlower hQ hL) huv
    (subset_univ _) δ ω hδ hδ' hneg

end SingularityLab.Geometry.RadialWarp.Tube
