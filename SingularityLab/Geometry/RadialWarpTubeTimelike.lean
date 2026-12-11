import SingularityLab.Geometry.RadialWarpTubeNull
import SingularityLab.Geometry.RadialWarpCurvatureAt

/-! A real complete future unit timelike line in the same full Tube spacetime.
This is an actual member of the full-domain test family. Membership after a
later Good/gates restriction is a separate obligation, not asserted here. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.Tube
open Set
open Minkowski (E4)

theorem timelikeAxis_coordinates (s : ℝ) : radialCurveCoords point s = nullCirclePoint s 0 := by
  ext i
  fin_cases i <;> simp [radialCurveCoords, point, Minkowski.ev, nullCirclePoint, nullUnitPoint]

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hp : ∀ t, 0 < a t)
variable {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
  (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
  (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j))

theorem metric_timelike_firstJet (s : ℝ) :
    (metric a ha hp Q L hQ hL).g (radialCurveCoords point s) =
        (RadialWarp.metric a ha hp).g (radialCurveCoords point s) ∧
      fderiv ℝ (metric a ha hp Q L hQ hL).g (radialCurveCoords point s) =
        fderiv ℝ (RadialWarp.metric a ha hp).g (radialCurveCoords point s) := by
  rw [timelikeAxis_coordinates]
  exact metric_axis_firstJet ha hp hQ hL s 0

theorem timelikeAxis_mem_U (s : ℝ) : radialCurveCoords point s ∈ (metric a ha hp Q L hQ hL).U :=
  radialCurveCoords_mem_domain point s

noncomputable def completeTimelike (s : ℝ) : OpenMetric.Carrier (metric a ha hp Q L hQ hL) :=
  ⟨radialCurveCoords point s, timelikeAxis_mem_U ha hp hQ hL s⟩

theorem completeTimelike_val (s : ℝ) :
    (completeTimelike ha hp hQ hL s : E4) = radialCurveCoords point s := rfl

theorem completeTimelike_isSpacetimeGeodesic :
    (spacetime ha hp hQ hL).IsSpacetimeGeodesic (completeTimelike ha hp hQ hL) univ := by
  apply (spacetime_geodesic_iff ha hp hQ hL).mpr
  exact LorentzMetric.IsGeodesic.of_firstJet
    (M := RadialWarp.metric a ha hp) (N := metric a ha hp Q L hQ hL)
    (isGeodesic_radialCurveCoords a ha hp point)
    (fun s _ => timelikeAxis_mem_U ha hp hQ hL s)
    (fun s _ => (metric_timelike_firstJet ha hp hQ hL s).1)
    (fun s _ => (metric_timelike_firstJet ha hp hQ hL s).2)

theorem completeTimelike_isMaximal :
    (spacetime ha hp hQ hL).IsMaximalSpacetimeGeodesic (completeTimelike ha hp hQ hL) univ :=
  ⟨completeTimelike_isSpacetimeGeodesic ha hp hQ hL, fun _ _ _ _ _ => subset_univ _⟩

theorem completeTimelike_vel (s : ℝ) :
    vel (E := E4) (completeTimelike ha hp hQ hL) s = radialCurveCoords point s :=
  radialCurveCoords_deriv point s

theorem completeTimelike_unit (s : ℝ) :
    (spacetime ha hp hQ hL).gA (completeTimelike ha hp hQ hL)
      (vel (E := E4) (completeTimelike ha hp hQ hL))
      (vel (E := E4) (completeTimelike ha hp hQ hL)) s = -1 := by
  change (metric a ha hp Q L hQ hL).g (radialCurveCoords point s)
    (deriv (radialCurveCoords point) s) (deriv (radialCurveCoords point) s) = -1
  rw [(metric_timelike_firstJet ha hp hQ hL s).1, radialCurveCoords_deriv]
  exact g_time_time a _ (radialCurveCoords_mem_domain point s)

theorem completeTimelike_future (s : ℝ) :
    (spacetime ha hp hQ hL).IsFutureVec (completeTimelike ha hp hQ hL s)
      (vel (E := E4) (completeTimelike ha hp hQ hL) s) := by
  change (metric a ha hp Q L hQ hL).g (radialCurveCoords point s)
    (timeVector (radialCurveCoords point s)) (deriv (radialCurveCoords point) s) < 0
  rw [radialCurveCoords_deriv]
  exact metric_time_timelike ha hp hQ hL (timelikeAxis_mem_U ha hp hQ hL s)

theorem completeTimelike_tCone (s : ℝ) :
    (spacetime ha hp hQ hL).TCone (completeTimelike ha hp hQ hL s)
      (vel (E := E4) (completeTimelike ha hp hQ hL) s) := by
  refine ⟨?_, completeTimelike_future ha hp hQ hL s⟩
  change (spacetime ha hp hQ hL).gA (completeTimelike ha hp hQ hL)
    (vel (E := E4) (completeTimelike ha hp hQ hL))
    (vel (E := E4) (completeTimelike ha hp hQ hL)) s < 0
  rw [completeTimelike_unit]
  norm_num

theorem completeTimelike_test :
    P07PlusSpec.IsCompleteTimelikeLine (spacetime ha hp hQ hL) (completeTimelike ha hp hQ hL) :=
  ⟨completeTimelike_isSpacetimeGeodesic ha hp hQ hL, completeTimelike_tCone ha hp hQ hL⟩

theorem spacetime_nonemptyTimelike : P07PlusSpec.P07PlusNonemptyTimelike (spacetime ha hp hQ hL) :=
  ⟨completeTimelike ha hp hQ hL, completeTimelike_test ha hp hQ hL⟩

theorem c2_completeTimelike_isMaximal :
    (spacetime ha hp hQ hL).toC2.IsMaximalSpacetimeGeodesic (completeTimelike ha hp hQ hL) univ :=
  ((spacetime ha hp hQ hL).toC2_isMaximal_iff _ _).mpr (completeTimelike_isMaximal ha hp hQ hL)

theorem c2_completeTimelike_unit (s : ℝ) :
    (spacetime ha hp hQ hL).toC2.gA (completeTimelike ha hp hQ hL)
      (vel (E := E4) (completeTimelike ha hp hQ hL))
      (vel (E := E4) (completeTimelike ha hp hQ hL)) s = -1 :=
  completeTimelike_unit ha hp hQ hL s

theorem completeTimelike_ricA (s : ℝ) :
    (spacetime ha hp hQ hL).ricA (completeTimelike ha hp hQ hL) s =
      -3 * acceleration a (nullCirclePoint s 0) + ((Q s).trace + (L s).trace) / 2 := by
  change (metric a ha hp Q L hQ hL).ricci (radialCurveCoords point s)
    (deriv (radialCurveCoords point) s) (deriv (radialCurveCoords point) s) = _
  rw [radialCurveCoords_deriv, timelikeAxis_coordinates]
  have hd := metric_ricci_all ha hp hQ hL s 0 (nullCirclePoint s 0)
  have hplus : doubleNullPlus a (nullCirclePoint s 0) (nullCirclePoint s 0) = (Real.sqrt 2)⁻¹ := by
    simpa only [nullCircleVector, one_smul, zero_smul, add_zero, mul_zero, add_zero, mul_one] using
      doubleNullPlus_nullCircleVector a s 0 1 0
  have hminus : doubleNullMinus a (nullCirclePoint s 0) (nullCirclePoint s 0) = (Real.sqrt 2)⁻¹ := by
    simpa only [nullCircleVector, one_smul, zero_smul, add_zero, mul_zero, sub_zero, mul_one] using
      doubleNullMinus_nullCircleVector a s 0 1 0
  have hs : ((Real.sqrt 2 : ℝ)⁻¹)^2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hplus, hminus, hs, ricci_radial_radial ha hp (nullCirclePoint_mem_domain s 0)] at hd
  linarith

theorem c2_completeTimelike_ricA (s : ℝ) :
    (spacetime ha hp hQ hL).toC2.ricA (completeTimelike ha hp hQ hL) s =
      -3 * acceleration a (nullCirclePoint s 0) + ((Q s).trace + (L s).trace) / 2 :=
  completeTimelike_ricA ha hp hQ hL s

end SingularityLab.Geometry.RadialWarp.Tube
