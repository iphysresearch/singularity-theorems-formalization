import SingularityLab.Geometry.RadialWarpTimelikeGeodesic
import SingularityLab.Geometry.RadialWarpTubeTimelike
import SingularityLab.Geometry.RadialWarpControlledGood

/-!
Actual transport of the same timelike circle by its metric first jet.
The same actual raw curve is placed in the actual Tube metric using its
proved first jet on every circle-axis point. Geodesic/unit/future/completeness
are conclusions, not extra input controls. Good membership is proved for
the concrete ControlledTube metric; final gate/component work is separate.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.Tube
open Set
open Minkowski (E4)

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
  (hlower : ∀ t, 1 ≤ a t) (hupper : ∀ t, a t ≤ Real.sqrt 2) (p : ℝ)
variable {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
  (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
  (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j))

theorem metric_timelikeCircle_firstJet (s : ℝ) :
    (metric a ha (nullWarpPositive hlower) Q L hQ hL).g
        (timelikeCircleCoords a p ha hlower hupper s) =
      (RadialWarp.metric a ha (nullWarpPositive hlower)).g
        (timelikeCircleCoords a p ha hlower hupper s) ∧
      fderiv ℝ (metric a ha (nullWarpPositive hlower) Q L hQ hL).g
        (timelikeCircleCoords a p ha hlower hupper s) =
      fderiv ℝ (RadialWarp.metric a ha (nullWarpPositive hlower)).g
        (timelikeCircleCoords a p ha hlower hupper s) :=
  metric_axis_firstJet ha (nullWarpPositive hlower) hQ hL
    (timelikeTime a p ha hlower hupper s) (timelikeAngle a p ha hlower hupper s)

noncomputable def completeTimelikeCircle (s : ℝ) :
    OpenMetric.Carrier (metric a ha (nullWarpPositive hlower) Q L hQ hL) :=
  ⟨timelikeCircleCoords a p ha hlower hupper s,
    timelikeCircleCoords_mem_domain ha hlower hupper p s⟩

theorem completeTimelikeCircle_val (s : ℝ) :
    (completeTimelikeCircle ha hlower hupper p hQ hL s : E4) =
      timelikeCircleCoords a p ha hlower hupper s := rfl

theorem completeTimelikeCircle_isSpacetimeGeodesic :
    (spacetime ha (nullWarpPositive hlower) hQ hL).IsSpacetimeGeodesic
      (completeTimelikeCircle ha hlower hupper p hQ hL) univ := by
  apply (spacetime_geodesic_iff ha (nullWarpPositive hlower) hQ hL).mpr
  exact LorentzMetric.IsGeodesic.of_firstJet
    (M := RadialWarp.metric a ha (nullWarpPositive hlower))
    (N := metric a ha (nullWarpPositive hlower) Q L hQ hL)
    (isGeodesic_timelikeCircleCoords ha hlower hupper p)
    (fun s _ => timelikeCircleCoords_mem_domain ha hlower hupper p s)
    (fun s _ => (metric_timelikeCircle_firstJet ha hlower hupper p hQ hL s).1)
    (fun s _ => (metric_timelikeCircle_firstJet ha hlower hupper p hQ hL s).2)

theorem completeTimelikeCircle_isMaximal :
    (spacetime ha (nullWarpPositive hlower) hQ hL).IsMaximalSpacetimeGeodesic
      (completeTimelikeCircle ha hlower hupper p hQ hL) univ :=
  ⟨completeTimelikeCircle_isSpacetimeGeodesic ha hlower hupper p hQ hL,
    fun _ _ _ _ _ => subset_univ _⟩

theorem completeTimelikeCircle_vel (s : ℝ) :
    vel (E := E4) (completeTimelikeCircle ha hlower hupper p hQ hL) s =
      timelikeCircleVelocity a p ha hlower hupper s :=
  timelikeCircleCoords_deriv ha hlower hupper p s

theorem completeTimelikeCircle_unit (s : ℝ) :
    (spacetime ha (nullWarpPositive hlower) hQ hL).gA
      (completeTimelikeCircle ha hlower hupper p hQ hL)
      (vel (E := E4) (completeTimelikeCircle ha hlower hupper p hQ hL))
      (vel (E := E4) (completeTimelikeCircle ha hlower hupper p hQ hL)) s = -1 := by
  change (metric a ha (nullWarpPositive hlower) Q L hQ hL).g
    (timelikeCircleCoords a p ha hlower hupper s)
    (deriv (timelikeCircleCoords a p ha hlower hupper) s)
    (deriv (timelikeCircleCoords a p ha hlower hupper) s) = -1
  rw [(metric_timelikeCircle_firstJet ha hlower hupper p hQ hL s).1, timelikeCircleCoords_deriv]
  exact timelikeCircleCoords_norm ha hlower hupper p s

theorem completeTimelikeCircle_future (s : ℝ) :
    (spacetime ha (nullWarpPositive hlower) hQ hL).IsFutureVec
      (completeTimelikeCircle ha hlower hupper p hQ hL s)
      (vel (E := E4) (completeTimelikeCircle ha hlower hupper p hQ hL) s) := by
  change (metric a ha (nullWarpPositive hlower) Q L hQ hL).g
    (timelikeCircleCoords a p ha hlower hupper s)
    (timeVector (timelikeCircleCoords a p ha hlower hupper s))
    (deriv (timelikeCircleCoords a p ha hlower hupper) s) < 0
  rw [(metric_timelikeCircle_firstJet ha hlower hupper p hQ hL s).1, timelikeCircleCoords_deriv]
  exact timelikeCircleCoords_future ha hlower hupper p s

theorem completeTimelikeCircle_tCone (s : ℝ) :
    (spacetime ha (nullWarpPositive hlower) hQ hL).TCone
      (completeTimelikeCircle ha hlower hupper p hQ hL s)
      (vel (E := E4) (completeTimelikeCircle ha hlower hupper p hQ hL) s) := by
  refine ⟨?_, completeTimelikeCircle_future ha hlower hupper p hQ hL s⟩
  change (spacetime ha (nullWarpPositive hlower) hQ hL).gA
    (completeTimelikeCircle ha hlower hupper p hQ hL)
    (vel (E := E4) (completeTimelikeCircle ha hlower hupper p hQ hL))
    (vel (E := E4) (completeTimelikeCircle ha hlower hupper p hQ hL)) s < 0
  rw [completeTimelikeCircle_unit]
  norm_num

theorem completeTimelikeCircle_test :
    P07PlusSpec.IsCompleteTimelikeLine (spacetime ha (nullWarpPositive hlower) hQ hL)
      (completeTimelikeCircle ha hlower hupper p hQ hL) :=
  ⟨completeTimelikeCircle_isSpacetimeGeodesic ha hlower hupper p hQ hL,
    completeTimelikeCircle_tCone ha hlower hupper p hQ hL⟩

theorem c2_completeTimelikeCircle_isMaximal :
    (spacetime ha (nullWarpPositive hlower) hQ hL).toC2.IsMaximalSpacetimeGeodesic
      (completeTimelikeCircle ha hlower hupper p hQ hL) univ :=
  ((spacetime ha (nullWarpPositive hlower) hQ hL).toC2_isMaximal_iff _ _).mpr
    (completeTimelikeCircle_isMaximal ha hlower hupper p hQ hL)

end SingularityLab.Geometry.RadialWarp.Tube

namespace SingularityLab.Geometry.RadialWarp.ControlledTube
open Minkowski (E4)

theorem timelikeCircleCoords_mem_good (p s : ℝ) :
    timelikeCircleCoords collarWarp p collarWarp_contDiff
      (fun t => (collarWarp_bounds t).1) (fun t => (collarWarp_bounds t).2) s ∈ good :=
  axis_mem_good _ _

end SingularityLab.Geometry.RadialWarp.ControlledTube
