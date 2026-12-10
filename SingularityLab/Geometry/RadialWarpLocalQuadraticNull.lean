import SingularityLab.Geometry.RadialWarpLocalQuadraticMetric
import SingularityLab.Geometry.MetricJetAlong

/-! A genuine global affine null curve in the explicitly constructed local metric.
Its actual interval is proved to be univ by constructing the entire curve inside U.
No assertion is made about arbitrary maximal domains or the final G2 spacetime. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set Filter Topology
open Minkowski (E4)

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t)
variable {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
  (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
  (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j))

theorem quadraticLocalMetric_null_firstJet (s : ℝ) :
    (quadraticLocalMetric a ha (nullWarpPositive hlower) Q L hQ hL).g (nullCircleCoords a ha hlower s) =
      (metric a ha (nullWarpPositive hlower)).g (nullCircleCoords a ha hlower s) ∧
    fderiv ℝ (quadraticLocalMetric a ha (nullWarpPositive hlower) Q L hQ hL).g (nullCircleCoords a ha hlower s) =
      fderiv ℝ (metric a ha (nullWarpPositive hlower)).g (nullCircleCoords a ha hlower s) :=
  quadraticMetric_firstJet ha (nullWarpPositive hlower) hQ hL _
    (nullTime a ha hlower s) (nullAngle a ha hlower s) Filter.EventuallyEq.rfl

theorem quadraticLocalMetric_null_maximal :
    (quadraticLocalMetric a ha (nullWarpPositive hlower) Q L hQ hL).IsMaximalGeodesic
      (nullCircleCoords a ha hlower) univ := by
  exact LorentzMetric.isMaximalGeodesic_univ_of_firstJet
    (M := metric a ha (nullWarpPositive hlower))
    (N := quadraticLocalMetric a ha (nullWarpPositive hlower) Q L hQ hL)
    (isGeodesic_nullCircleCoords ha hlower)
    (fun s => nullCirclePoint_mem_quadraticDomain a Q L (nullTime a ha hlower s) (nullAngle a ha hlower s))
    (fun s => (quadraticLocalMetric_null_firstJet ha hlower hQ hL s).1)
    (fun s => (quadraticLocalMetric_null_firstJet ha hlower hQ hL s).2)

theorem quadraticLocalMetric_null_norm (s : ℝ) :
    (quadraticLocalMetric a ha (nullWarpPositive hlower) Q L hQ hL).g (nullCircleCoords a ha hlower s)
      (deriv (nullCircleCoords a ha hlower) s) (deriv (nullCircleCoords a ha hlower) s) = 0 := by
  rw [(quadraticLocalMetric_null_firstJet ha hlower hQ hL s).1, nullCircleCoords_deriv]
  exact nullCircleCoords_norm ha hlower s

theorem quadraticLocalMetric_null_velocity_ne_zero (s : ℝ) :
    deriv (nullCircleCoords a ha hlower) s ≠ 0 := by
  rw [nullCircleCoords_deriv]
  have h := completeNullCircle_vel_ne_zero ha hlower s
  rwa [completeNullCircle_vel] at h

theorem quadraticLocalMetric_null_future (s : ℝ) :
    (quadraticLocalMetric a ha (nullWarpPositive hlower) Q L hQ hL).g (nullCircleCoords a ha hlower s)
      (timeVector (nullCircleCoords a ha hlower s)) (deriv (nullCircleCoords a ha hlower) s) < 0 := by
  rw [(quadraticLocalMetric_null_firstJet ha hlower hQ hL s).1, nullCircleCoords_deriv]
  change g a (nullCircleCoords a ha hlower s) (timeVector (nullCircleCoords a ha hlower s))
    (nullCircleVelocity a ha hlower s) < 0
  rw [g_radial_left a _ (nullCircleCoords_mem_domain ha hlower s)]
  change -radialU (nullCirclePoint _ _) (nullCircleVector _ _ _ _) < 0
  rw [nullCircleVector_radialU]
  linarith [nullTimeSpeed_pos ha hlower s]

theorem quadraticLocalMetric_ricci_on_null (s : ℝ) :
    (quadraticLocalMetric a ha (nullWarpPositive hlower) Q L hQ hL).ricci (nullCircleCoords a ha hlower s)
      (deriv (nullCircleCoords a ha hlower) s) (deriv (nullCircleCoords a ha hlower) s) =
      2 * nullPointTidalScalar a (nullTime a ha hlower s) +
        (Q (nullTime a ha hlower s)).trace / a (nullTime a ha hlower s) ^ 2 := by
  rw [nullCircleCoords_deriv, nullCircleVelocity_eq_pointK]
  exact quadraticLocalMetric_ricci_null ha (nullWarpPositive hlower) hQ hL _ _

end SingularityLab.Geometry.RadialWarp
