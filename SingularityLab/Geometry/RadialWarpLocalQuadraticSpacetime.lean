import SingularityLab.Geometry.OpenMetricCoordinates
import SingularityLab.Geometry.RadialWarpLocalQuadraticNull
import SingularityLab.Geometry.RadialWarpQuadraticRicciAll

/-! The actual local quadratic spacetime and its complete central null test.
The carrier is the new metric's own open domain, not the bare radial carrier.
This angular domain excludes the poles; no global G2 hypotheses are asserted. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set Filter Topology Manifold
open Minkowski (E4)

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hp : ∀ t, 0 < a t)
variable {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
  (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
  (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j))

instance quadraticLocalCarrierNonempty :
    Nonempty (OpenMetric.Carrier (quadraticLocalMetric a ha hp Q L hQ hL)) :=
  ⟨⟨nullCirclePoint 0 0, nullCirclePoint_mem_quadraticDomain a Q L 0 0⟩⟩

theorem quadraticLocalMetric_time_timelike {z : E4}
    (hz : z ∈ (quadraticLocalMetric a ha hp Q L hQ hL).U) :
    (quadraticLocalMetric a ha hp Q L hQ hL).g z (timeVector z) (timeVector z) < 0 := by
  change quadraticMetricField a Q L z (timeVector z) (timeVector z) < 0
  change z ∈ quadraticDomain a Q L at hz
  rw [quadraticMetricField_eq_updated a Q L hz.1 (hp _).ne',
    DoubleNullUpdate.updated_time_self (g_symm a z)
      (g_time_time a z (angularDomain_subset_domain hz.1))
      (angularSpaceVector_perp_time a (angularDomain_subset_domain hz.1))]
  linarith [hz.2.1]

theorem quadraticLocalMetric_time_cont :
    ContinuousOn timeVector (quadraticLocalMetric a ha hp Q L hQ hL).U :=
  continuous_id.continuousOn

noncomputable def quadraticLocalSpacetime :
    LorentzSpacetime E4 (OpenMetric.Carrier (quadraticLocalMetric a ha hp Q L hQ hL)) :=
  OpenMetric.spacetime (quadraticLocalMetric a ha hp Q L hQ hL) timeVector
    (quadraticLocalMetric_time_cont ha hp hQ hL)
    (fun _ hz => quadraticLocalMetric_time_timelike ha hp hQ hL hz)

theorem quadraticLocalMetric_ricci_all (t φ : ℝ) (v : E4) :
    (quadraticLocalMetric a ha hp Q L hQ hL).ricci (nullCirclePoint t φ) v v -
      (metric a ha hp).ricci (nullCirclePoint t φ) v v =
      (Q t).trace * (doubleNullPlus a (nullCirclePoint t φ) v) ^ 2 +
        (L t).trace * (doubleNullMinus a (nullCirclePoint t φ) v) ^ 2 :=
  quadraticMetric_ricci_all ha hp hQ hL _ t φ
    (nullCirclePoint_mem_quadraticDomain a Q L t φ) Filter.EventuallyEq.rfl v

variable (hlower : ∀ t, 1 ≤ a t)

noncomputable def completeQuadraticNull (s : ℝ) :
    OpenMetric.Carrier (quadraticLocalMetric a ha (nullWarpPositive hlower) Q L hQ hL) :=
  ⟨nullCircleCoords a ha hlower s, nullCirclePoint_mem_quadraticDomain a Q L
    (nullTime a ha hlower s) (nullAngle a ha hlower s)⟩

theorem completeQuadraticNull_val (s : ℝ) :
    (completeQuadraticNull ha hQ hL hlower s : E4) = nullCircleCoords a ha hlower s := rfl

theorem completeQuadraticNull_isSpacetimeGeodesic :
    (quadraticLocalSpacetime ha (nullWarpPositive hlower) hQ hL).IsSpacetimeGeodesic
      (completeQuadraticNull ha hQ hL hlower) univ :=
  (OpenMetric.spacetime_geodesic_iff _ _ _ _).mpr
    (quadraticLocalMetric_null_maximal ha hlower hQ hL).1

theorem completeQuadraticNull_isMaximal :
    (quadraticLocalSpacetime ha (nullWarpPositive hlower) hQ hL).IsMaximalSpacetimeGeodesic
      (completeQuadraticNull ha hQ hL hlower) univ :=
  ⟨completeQuadraticNull_isSpacetimeGeodesic ha hQ hL hlower, fun _ _ _ _ _ => subset_univ _⟩

theorem completeQuadraticNull_vel (s : ℝ) :
    vel (E := E4) (completeQuadraticNull ha hQ hL hlower) s = nullCircleVelocity a ha hlower s :=
  nullCircleCoords_deriv ha hlower s

theorem completeQuadraticNull_norm (s : ℝ) :
    (quadraticLocalSpacetime ha (nullWarpPositive hlower) hQ hL).gA
      (completeQuadraticNull ha hQ hL hlower)
      (vel (E := E4) (completeQuadraticNull ha hQ hL hlower))
      (vel (E := E4) (completeQuadraticNull ha hQ hL hlower)) s = 0 :=
  quadraticLocalMetric_null_norm ha hlower hQ hL s

theorem completeQuadraticNull_future (s : ℝ) :
    (quadraticLocalSpacetime ha (nullWarpPositive hlower) hQ hL).IsFutureVec
      (completeQuadraticNull ha hQ hL hlower s)
      (vel (E := E4) (completeQuadraticNull ha hQ hL hlower) s) :=
  quadraticLocalMetric_null_future ha hlower hQ hL s

theorem completeQuadraticNull_vel_ne_zero (s : ℝ) :
    vel (E := E4) (completeQuadraticNull ha hQ hL hlower) s ≠ 0 :=
  quadraticLocalMetric_null_velocity_ne_zero ha hlower s

theorem completeQuadraticNull_cCone (s : ℝ) :
    (quadraticLocalSpacetime ha (nullWarpPositive hlower) hQ hL).CCone
      (completeQuadraticNull ha hQ hL hlower s)
      (vel (E := E4) (completeQuadraticNull ha hQ hL hlower) s) := by
  refine ⟨completeQuadraticNull_vel_ne_zero ha hQ hL hlower s, ?_,
    completeQuadraticNull_future ha hQ hL hlower s⟩
  change (quadraticLocalSpacetime ha (nullWarpPositive hlower) hQ hL).gA
    (completeQuadraticNull ha hQ hL hlower)
    (vel (E := E4) (completeQuadraticNull ha hQ hL hlower))
    (vel (E := E4) (completeQuadraticNull ha hQ hL hlower)) s ≤ 0
  exact le_of_eq (completeQuadraticNull_norm ha hQ hL hlower s)

theorem completeQuadraticNull_test :
    P07PlusSpec.IsCompleteNullLine (quadraticLocalSpacetime ha (nullWarpPositive hlower) hQ hL)
      (completeQuadraticNull ha hQ hL hlower) :=
  ⟨completeQuadraticNull_isSpacetimeGeodesic ha hQ hL hlower,
    completeQuadraticNull_cCone ha hQ hL hlower, completeQuadraticNull_norm ha hQ hL hlower⟩

theorem quadraticLocalSpacetime_nonemptyNull :
    P07PlusSpec.P07PlusNonemptyNull (quadraticLocalSpacetime ha (nullWarpPositive hlower) hQ hL) :=
  ⟨completeQuadraticNull ha hQ hL hlower, completeQuadraticNull_test ha hQ hL hlower⟩

theorem completeQuadraticNull_ricA (s : ℝ) :
    (quadraticLocalSpacetime ha (nullWarpPositive hlower) hQ hL).ricA
      (completeQuadraticNull ha hQ hL hlower) s =
      2 * nullPointTidalScalar a (nullTime a ha hlower s) +
        (Q (nullTime a ha hlower s)).trace / a (nullTime a ha hlower s) ^ 2 :=
  quadraticLocalMetric_ricci_on_null ha hlower hQ hL s

theorem c2_completeQuadraticNull_ricA (s : ℝ) :
    (quadraticLocalSpacetime ha (nullWarpPositive hlower) hQ hL).toC2.ricA
      (completeQuadraticNull ha hQ hL hlower) s =
      2 * nullPointTidalScalar a (nullTime a ha hlower s) +
        (Q (nullTime a ha hlower s)).trace / a (nullTime a ha hlower s) ^ 2 :=
  completeQuadraticNull_ricA ha hQ hL hlower s

end SingularityLab.Geometry.RadialWarp
