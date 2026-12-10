import SingularityLab.Geometry.RadialWarpDerivatives

/-! The actual Levi-Civita connection, identified from the constructed
radial warp metric by its actual derivatives and the Koszul formula. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set Filter Topology ContinuousLinearMap
open Minkowski (E4)

/-- Candidate expression; the theorem below identifies the ACTUAL Γ with it. -/
noncomputable def Gam (a : ℝ → ℝ) (z V W : E4) : E4 :=
  (hubble a z - 1) • (radialU z V • W + radialU z W • V) +
    ((1 - 2 * hubble a z) * radialU z V * radialU z W +
      (1 + warpValue a z * warpPrime a z) * angularQ z V W) • z

theorem g_Gam_pair (a : ℝ → ℝ) {z : E4} (hz : z ∈ domain)
    (ha0 : warpValue a z ≠ 0) (V W Z : E4) :
    g a z (Gam a z V W) Z =
      warpValue a z * (warpPrime a z - warpValue a z) *
        (radialU z V * angularQ z W Z + radialU z W * angularQ z V Z) +
      radialU z V * radialU z W * radialU z Z -
      (1 + warpValue a z * warpPrime a z) * radialU z Z * angularQ z V W := by
  simp only [Gam, map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [g_eq_radial_angular a z W Z, g_eq_radial_angular a z V Z,
    g_eq_radial_angular a z z Z, angularQ_radial hz, radialU_self hz]
  unfold hubble
  field_simp [ha0]
  ring

theorem Γ_eq {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) {z : E4} (hz : z ∈ domain) (V W : E4) :
    (metric a ha hpos).Γ z V W = Gam a z V W := by
  have ha0 : warpValue a z ≠ 0 := (hpos (cosmicTime z)).ne'
  apply ((metric a ha hpos).lorentz z hz).injective
  ext Z
  have h := (metric a ha hpos).g_Γ hz V W Z
  change g a z ((metric a ha hpos).Γ z V W) Z = _ at h
  change g a z ((metric a ha hpos).Γ z V W) Z = g a z (Gam a z V W) Z
  rw [h]
  change (1 / 2 : ℝ) * (fderiv ℝ (g a) z V W Z + fderiv ℝ (g a) z W V Z -
    fderiv ℝ (g a) z Z V W) = g a z (Gam a z V W) Z
  rw [fderiv_g_apply ha hz, fderiv_g_apply ha hz, fderiv_g_apply ha hz,
    g_Gam_pair a hz ha0]
  unfold metricDerivative
  rw [angularQ_symm z W V, angularQ_symm z Z V, angularQ_symm z Z W]
  ring

/-- The radial vector is the derivative of the exponential radial affine curve. -/
theorem Γ_radial_self {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) {z : E4} (hz : z ∈ domain) :
    (metric a ha hpos).Γ z z z = -z := by
  rw [Γ_eq ha hpos hz]
  ext i
  simp [Gam, radialU_self hz, angularQ_radial hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/- Next, separately: derive actual coordinate derivatives of this constructed
Γ, contract actual Riemann for Ricci, and prove actual affine-curve dictionaries.
No curvature, completeness, genericity, H/N, gate or endpoint assertion here. -/
end SingularityLab.Geometry.RadialWarp
