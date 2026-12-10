import SingularityLab.Geometry.OpenMetricCoordinates
import SingularityLab.Geometry.RadialWarpTubeCurvature

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.Tube
open Set Filter Topology
open Minkowski (E4)

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hp : ∀ t, 0 < a t)
variable {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
  (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
  (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j))

instance carrierNonempty : Nonempty (OpenMetric.Carrier (metric a ha hp Q L hQ hL)) :=
  ⟨⟨nullCirclePoint 0 0, nullCirclePoint_mem_domain 0 0⟩⟩

instance carrierPathConnected : PathConnectedSpace (OpenMetric.Carrier (metric a ha hp Q L hQ hL)) := by
  change PathConnectedSpace RadialWarp.Carrier
  exact RadialWarp.carrierPathConnected

theorem metric_time_timelike {z : E4} (hz : z ∈ (metric a ha hp Q L hQ hL).U) :
    (metric a ha hp Q L hQ hL).g z (timeVector z) (timeVector z) < 0 :=
  metricField_time_timelike a hp Q L hz

noncomputable def spacetime : LorentzSpacetime E4 (OpenMetric.Carrier (metric a ha hp Q L hQ hL)) :=
  OpenMetric.spacetime (metric a ha hp Q L hQ hL) timeVector
    (metric_time_cont a ha hp Q L hQ hL) (fun _ hz => metric_time_timelike ha hp hQ hL hz)

theorem spacetime_geodesic_iff {G : ℝ → OpenMetric.Carrier (metric a ha hp Q L hQ hL)}
    {I : Set ℝ} : (spacetime ha hp hQ hL).IsSpacetimeGeodesic G I ↔
      (metric a ha hp Q L hQ hL).IsGeodesic (fun s => (G s : E4)) I :=
  OpenMetric.spacetime_geodesic_iff _ _ _ _

theorem spacetime_future_iff (x : OpenMetric.Carrier (metric a ha hp Q L hQ hL))
    {V : E4} (hV : V ≠ 0) (hcausal : (metric a ha hp Q L hQ hL).g (x : E4) V V ≤ 0) :
    (spacetime ha hp hQ hL).IsFutureVec x V ↔ 0 < radialU (x : E4) V :=
  metricField_future_iff a hp Q L x.property hV hcausal

end SingularityLab.Geometry.RadialWarp.Tube
