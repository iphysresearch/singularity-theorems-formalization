import SingularityLab.Geometry.RadialWarpConnection
import Mathlib.LinearAlgebra.Trace

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set Filter Topology ContinuousLinearMap
open Minkowski (E4)

noncomputable def warpSecond (a : ℝ → ℝ) (z : E4) : ℝ :=
  deriv (deriv a) (cosmicTime z)
noncomputable def acceleration (a : ℝ → ℝ) (z : E4) : ℝ :=
  warpSecond a z / warpValue a z
noncomputable def hubbleDerivative (a : ℝ → ℝ) (z : E4) : ℝ :=
  acceleration a z - hubble a z ^ 2

/-- Scalar derivatives of the already defined actual u and q. -/
noncomputable def du (z Z V : E4) : ℝ :=
  angularQ z Z V - radialU z Z * radialU z V
noncomputable def dq (z Z V W : E4) : ℝ :=
  -2 * radialU z Z * angularQ z V W -
    radialU z V * angularQ z Z W - radialU z W * angularQ z Z V

/-- Explicit derivative of the actual coordinate expression Gam.
The last vector term differentiates the moving radial vector X itself. -/
noncomputable def connectionDerivative (a : ℝ → ℝ) (z Z V W : E4) : E4 :=
  (hubbleDerivative a z * radialU z Z) •
      (radialU z V • W + radialU z W • V) +
  (hubble a z - 1) • (du z Z V • W + du z Z W • V) +
  (-2 * hubbleDerivative a z * radialU z Z * radialU z V * radialU z W +
    (1 - 2 * hubble a z) * (du z Z V * radialU z W + radialU z V * du z Z W) +
    (warpPrime a z ^ 2 + warpValue a z * warpSecond a z) *
      radialU z Z * angularQ z V W +
    (1 + warpValue a z * warpPrime a z) * dq z Z V W) • z +
  ((1 - 2 * hubble a z) * radialU z V * radialU z W +
    (1 + warpValue a z * warpPrime a z) * angularQ z V W) • Z

theorem warpPrime_hasDerivAt_line {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) {z : E4} (hz : z ∈ domain) (Z : E4) :
    HasDerivAt (fun s : ℝ => warpPrime a (z + s • Z))
      (warpSecond a z * radialU z Z) 0 := by
  have h := ((PlaneWave.differentiable_deriv_q ha)
    (cosmicTime (z + (0 : ℝ) • Z))).hasDerivAt
  unfold warpPrime warpSecond
  convert h.comp 0 (cosmicTime_hasDerivAt_line hz Z) using 1 <;>
    first | rfl | simp

theorem hubble_hasDerivAt_line {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t)
    {z : E4} (hz : z ∈ domain) (Z : E4) :
    HasDerivAt (fun s : ℝ => hubble a (z + s • Z))
      (hubbleDerivative a z * radialU z Z) 0 := by
  have ha0 : warpValue a z ≠ 0 := (hpos (cosmicTime z)).ne'
  have h := (warpPrime_hasDerivAt_line ha hz Z).div
    (warpValue_hasDerivAt_line ha hz Z) (by simpa using ha0)
  unfold hubble
  convert h using 1 <;> first | rfl | (simp only [hubbleDerivative, acceleration, hubble, zero_smul, add_zero]; field_simp [ha0] <;> ring)

theorem Gam_hasDerivAt_line {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t)
    {z : E4} (hz : z ∈ domain) (Z V W : E4) :
    HasDerivAt (fun s : ℝ => Gam a (z + s • Z) V W)
      (connectionDerivative a z Z V W) 0 := by
  have hH := hubble_hasDerivAt_line ha hpos hz Z
  have hU (Y : E4) := radialU_hasDerivAt_line hz Z Y
  have hQ := angularQ_hasDerivAt_line hz Z V W
  have hA := warpValue_hasDerivAt_line ha hz Z
  have hP := warpPrime_hasDerivAt_line ha hz Z
  have hX : HasDerivAt (fun s : ℝ => z + s • Z) Z 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Z).const_add z
  have h1 := ((hH.sub_const 1).smul
    (((hU V).smul_const W).add ((hU W).smul_const V)))
  have h2 := (((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    (hH.const_mul 2)).mul (hU V)).mul (hU W)).add
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hA.mul hP)).mul hQ)).smul hX
  convert h1.add h2 using 1 <;>
    first | rfl | (ext i; simp [Gam, connectionDerivative, du, dq]; ring)

/-- Transfer only through the actual open domain. No global Γ=Gam assertion. -/
theorem fderiv_Γ_apply {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t)
    {z : E4} (hz : z ∈ domain) (Z V W : E4) :
    fderiv ℝ (metric a ha hpos).Γ z Z V W = connectionDerivative a z Z V W := by
  have hΓ := (metric a ha hpos).differentiableAt_Γ hz
  have hd : DifferentiableAt ℝ (fun y => (metric a ha hpos).Γ y V W) z :=
    (hΓ.clm_apply (differentiableAt_const V)).clm_apply (differentiableAt_const W)
  have hcont : ContinuousAt (fun s : ℝ => z + s • Z) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hU : (fun s : ℝ => z + s • Z) ⁻¹' domain ∈ 𝓝 (0 : ℝ) :=
    hcont.preimage_mem_nhds (by simpa using isOpen_domain.mem_nhds hz)
  have he : (fun s : ℝ => (metric a ha hpos).Γ (z + s • Z) V W)
      =ᶠ[𝓝 (0 : ℝ)] (fun s => Gam a (z + s • Z) V W) := by
    filter_upwards [hU] with s hs
    exact Γ_eq ha hpos hs V W
  have hline := (Gam_hasDerivAt_line ha hpos hz Z V W).congr_of_eventuallyEq he
  rw [← fderiv_apply₂ hΓ V W Z]
  exact PlaneWave.fderiv_eq_of_line hd hline


end SingularityLab.Geometry.RadialWarp
