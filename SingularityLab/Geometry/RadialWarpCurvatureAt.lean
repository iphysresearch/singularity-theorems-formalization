import SingularityLab.Geometry.RadialWarpCurvature
import SingularityLab.Geometry.RadialWarpCurves
import SingularityLab.Geometry.C2AlongBridge

/-! The computed actual curvature on the same carrier, radial affine
curves and C² lowering; no independent curvature witness is introduced. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set
open Minkowski (E4)

theorem riem_radial_radial {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) {z : E4} (hz : z ∈ domain) (V : E4) :
    (metric a ha hpos).riem z V z z =
      -acceleration a z • (V - radialU z V • z) := by
  have hq : angularQ z V z = 0 := by
    rw [angularQ_symm z V z]
    exact angularQ_radial hz V
  rw [riem_eq ha hpos hz]
  ext i
  simp [ambientRiem, angularQ_radial hz, hq, radialU_self hz] <;> ring

theorem ricci_radial_radial {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) {z : E4} (hz : z ∈ domain) :
    (metric a ha hpos).ricci z z z = -3 * acceleration a z := by
  rw [ricci_eq ha hpos hz]
  simp [angularQ_radial hz, radialU_self hz]

theorem spacetime_ricci (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) (x : Carrier) (V W : E4) :
    ((spacetime a ha hpos).met x).ricci (chartAt E4 x x) V W =
      (metric a ha hpos).ricci (x : E4) V W := rfl

theorem spacetime_ricci_eq (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) (x : Carrier) (V W : E4) :
    ((spacetime a ha hpos).met x).ricci (chartAt E4 x x) V W =
      (warpValue a (x : E4) * warpSecond a (x : E4) + 2 * (1 + warpPrime a (x : E4) ^ 2)) *
        angularQ (x : E4) V W -
      3 * acceleration a (x : E4) * radialU (x : E4) V * radialU (x : E4) W := by
  rw [spacetime_ricci]
  exact ricci_eq ha hpos x.property V W

theorem spacetime_ricA_radialCurve (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) (y : Carrier) (t : ℝ) :
    (spacetime a ha hpos).ricA (radialCurve y) t =
      -3 * acceleration a (radialCurve y t : E4) := by
  change (metric a ha hpos).ricci (radialCurve y t : E4)
    (vel (E := E4) (radialCurve y) t) (vel (E := E4) (radialCurve y) t) = _
  rw [radialCurve_vel]
  exact ricci_radial_radial ha hpos (radialCurveCoords_mem_domain y t)

theorem c2_radialCurve_isMaximal (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) (y : Carrier) :
    (spacetime a ha hpos).toC2.IsMaximalSpacetimeGeodesic (radialCurve y) univ :=
  ((spacetime a ha hpos).toC2_isMaximal_iff _ _).mpr (isMaximal_radialCurve a ha hpos y)

theorem c2_radialCurve_unit (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) (y : Carrier) (t : ℝ) :
    (spacetime a ha hpos).toC2.gA (radialCurve y) (vel (E := E4) (radialCurve y))
      (vel (E := E4) (radialCurve y)) t = -1 :=
  radialCurve_unit a ha hpos y t

theorem c2_ricA_radialCurve (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) (y : Carrier) (t : ℝ) :
    (spacetime a ha hpos).toC2.ricA (radialCurve y) t =
      -3 * acceleration a (radialCurve y t : E4) :=
  spacetime_ricA_radialCurve a ha hpos y t

end SingularityLab.Geometry.RadialWarp
