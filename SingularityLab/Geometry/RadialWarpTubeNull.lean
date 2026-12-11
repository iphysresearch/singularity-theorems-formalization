import SingularityLab.Geometry.RadialWarpTubeSpacetime
import SingularityLab.Geometry.MetricJetAlong

/-! An actual complete affine null test in the constructed full-domain spacetime.
The whole coordinate curve lies in this metric's own domain; univ is proved for
this particular curve and is not imposed on arbitrary maximal domains. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.Tube
open Set Filter Topology
open Minkowski (E4)

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t)
variable {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
  (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
  (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j))

theorem metric_null_firstJet (s : ℝ) :
    (metric a ha (nullWarpPositive hlower) Q L hQ hL).g (nullCircleCoords a ha hlower s) =
      (RadialWarp.metric a ha (nullWarpPositive hlower)).g (nullCircleCoords a ha hlower s) ∧
      fderiv ℝ (metric a ha (nullWarpPositive hlower) Q L hQ hL).g (nullCircleCoords a ha hlower s) =
        fderiv ℝ (RadialWarp.metric a ha (nullWarpPositive hlower)).g (nullCircleCoords a ha hlower s) :=
  metric_axis_firstJet ha (nullWarpPositive hlower) hQ hL
    (nullTime a ha hlower s) (nullAngle a ha hlower s)

noncomputable def completeNull (s : ℝ) :
    OpenMetric.Carrier (metric a ha (nullWarpPositive hlower) Q L hQ hL) :=
  ⟨nullCircleCoords a ha hlower s, nullCircleCoords_mem_domain ha hlower s⟩

theorem completeNull_val (s : ℝ) :
    (completeNull ha hlower hQ hL s : E4) = nullCircleCoords a ha hlower s := rfl

theorem completeNull_isSpacetimeGeodesic :
    (spacetime ha (nullWarpPositive hlower) hQ hL).IsSpacetimeGeodesic
      (completeNull ha hlower hQ hL) univ := by
  apply (spacetime_geodesic_iff ha (nullWarpPositive hlower) hQ hL).mpr
  exact LorentzMetric.IsGeodesic.of_firstJet
    (M := RadialWarp.metric a ha (nullWarpPositive hlower))
    (N := metric a ha (nullWarpPositive hlower) Q L hQ hL)
    (isGeodesic_nullCircleCoords ha hlower)
    (fun s _ => nullCircleCoords_mem_domain ha hlower s)
    (fun s _ => (metric_null_firstJet ha hlower hQ hL s).1)
    (fun s _ => (metric_null_firstJet ha hlower hQ hL s).2)

theorem completeNull_isMaximal :
    (spacetime ha (nullWarpPositive hlower) hQ hL).IsMaximalSpacetimeGeodesic
      (completeNull ha hlower hQ hL) univ :=
  ⟨completeNull_isSpacetimeGeodesic ha hlower hQ hL, fun _ _ _ _ _ => subset_univ _⟩

theorem completeNull_vel (s : ℝ) :
    vel (E := E4) (completeNull ha hlower hQ hL) s = nullCircleVelocity a ha hlower s :=
  nullCircleCoords_deriv ha hlower s

theorem completeNull_norm (s : ℝ) :
    (spacetime ha (nullWarpPositive hlower) hQ hL).gA (completeNull ha hlower hQ hL)
      (vel (E := E4) (completeNull ha hlower hQ hL))
      (vel (E := E4) (completeNull ha hlower hQ hL)) s = 0 := by
  change (metric a ha (nullWarpPositive hlower) Q L hQ hL).g (nullCircleCoords a ha hlower s)
    (deriv (nullCircleCoords a ha hlower) s) (deriv (nullCircleCoords a ha hlower) s) = 0
  rw [(metric_null_firstJet ha hlower hQ hL s).1, nullCircleCoords_deriv]
  exact nullCircleCoords_norm ha hlower s

theorem completeNull_future (s : ℝ) :
    (spacetime ha (nullWarpPositive hlower) hQ hL).IsFutureVec (completeNull ha hlower hQ hL s)
      (vel (E := E4) (completeNull ha hlower hQ hL) s) := by
  change (metric a ha (nullWarpPositive hlower) Q L hQ hL).g (nullCircleCoords a ha hlower s)
    (timeVector (nullCircleCoords a ha hlower s)) (deriv (nullCircleCoords a ha hlower) s) < 0
  rw [(metric_null_firstJet ha hlower hQ hL s).1, nullCircleCoords_deriv]
  change g a (nullCircleCoords a ha hlower s) (timeVector (nullCircleCoords a ha hlower s))
    (nullCircleVelocity a ha hlower s) < 0
  rw [g_radial_left a _ (nullCircleCoords_mem_domain ha hlower s)]
  change -radialU (nullCirclePoint _ _) (nullCircleVector _ _ _ _) < 0
  rw [nullCircleVector_radialU]
  linarith [nullTimeSpeed_pos ha hlower s]

theorem completeNull_vel_ne_zero (s : ℝ) :
    vel (E := E4) (completeNull ha hlower hQ hL) s ≠ 0 := by
  rw [completeNull_vel]
  have h := completeNullCircle_vel_ne_zero ha hlower s
  rwa [completeNullCircle_vel] at h

theorem completeNull_cCone (s : ℝ) :
    (spacetime ha (nullWarpPositive hlower) hQ hL).CCone (completeNull ha hlower hQ hL s)
      (vel (E := E4) (completeNull ha hlower hQ hL) s) := by
  refine ⟨completeNull_vel_ne_zero ha hlower hQ hL s, ?_, completeNull_future ha hlower hQ hL s⟩
  exact le_of_eq (completeNull_norm ha hlower hQ hL s)

theorem completeNull_test :
    P07PlusSpec.IsCompleteNullLine (spacetime ha (nullWarpPositive hlower) hQ hL)
      (completeNull ha hlower hQ hL) :=
  ⟨completeNull_isSpacetimeGeodesic ha hlower hQ hL,
    completeNull_cCone ha hlower hQ hL, completeNull_norm ha hlower hQ hL⟩

theorem spacetime_nonemptyNull :
    P07PlusSpec.P07PlusNonemptyNull (spacetime ha (nullWarpPositive hlower) hQ hL) :=
  ⟨completeNull ha hlower hQ hL, completeNull_test ha hlower hQ hL⟩

theorem completeNull_ricA (s : ℝ) :
    (spacetime ha (nullWarpPositive hlower) hQ hL).ricA (completeNull ha hlower hQ hL) s =
      2 * nullPointTidalScalar a (nullTime a ha hlower s) +
        (Q (nullTime a ha hlower s)).trace / a (nullTime a ha hlower s) ^ 2 := by
  change (metric a ha (nullWarpPositive hlower) Q L hQ hL).ricci (nullCircleCoords a ha hlower s)
    (deriv (nullCircleCoords a ha hlower) s) (deriv (nullCircleCoords a ha hlower) s) = _
  rw [nullCircleCoords_deriv, nullCircleVelocity_eq_pointK]
  exact metric_ricci_null ha (nullWarpPositive hlower) hQ hL _ _

theorem c2_completeNull_ricA (s : ℝ) :
    (spacetime ha (nullWarpPositive hlower) hQ hL).toC2.ricA (completeNull ha hlower hQ hL) s =
      2 * nullPointTidalScalar a (nullTime a ha hlower s) +
        (Q (nullTime a ha hlower s)).trace / a (nullTime a ha hlower s) ^ 2 :=
  completeNull_ricA ha hlower hQ hL s

end SingularityLab.Geometry.RadialWarp.Tube
