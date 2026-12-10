import SingularityLab.Geometry.BounceWindowConnection

/-!
# Actual unit-geodesic momentum of the round-bounce window metric

All geodesic differential equations below follow from `metric.IsGeodesic` and the proved
components of the actual metric connection.
No Ricci formula or global witness is asserted.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry.BounceWindow

open Set
open Minkowski (E4)
open Flrw (sdot sdot_self_nonneg)

/-- The conserved squared spatial momentum, expressed using actual coordinate derivatives. -/
noncomputable def momentumSquared (γ : ℝ → E4) (s : ℝ) : ℝ :=
  (1 + (γ s 0) ^ 2) * ((deriv γ s 0) ^ 2 - 1)

theorem hasDerivAt_time_coordinate {γ : ℝ → E4} {I : Set ℝ}
    (hγ : metric.IsGeodesic γ I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun u => γ u 0) (deriv γ s 0) s :=
  hasDerivAt_pi.1 (hγ.hasDerivAt s hs) 0

/-- The time acceleration is derived from the actual geodesic equation and actual connection. -/
theorem hasDerivAt_time_velocity {γ : ℝ → E4} {I : Set ℝ}
    (hγ : metric.IsGeodesic γ I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun u => deriv γ u 0)
      (-(4 * γ s 0 / (1 + spatialSquare (γ s)) ^ 2 *
        sdot (deriv γ s) (deriv γ s))) s := by
  have h := hasDerivAt_pi.1 (hγ.hasDerivAt_deriv s hs) 0
  rwa [Pi.neg_apply, Γ_apply_zero (hγ.mem_U s hs)] at h

theorem unit_spatial_identity {z v : E4} (hunit : g z v v = -1) :
    spatialCoefficient z * sdot v v = (v 0) ^ 2 - 1 := by
  rw [g_apply] at hunit
  nlinarith

/-- Unit normalization at a single point propagates along the actual geodesic. -/
theorem unit_at_of_unit_at {γ : ℝ → E4} {I : Set ℝ}
    (hγ : metric.IsGeodesic γ I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hunit : g (γ a) (deriv γ a) (deriv γ a) = -1) :
    g (γ b) (deriv γ b) (deriv γ b) = -1 := by
  calc
    g (γ b) (deriv γ b) (deriv γ b) =
        g (γ a) (deriv γ a) (deriv γ a) := hγ.g_velocity_const hb ha
    _ = -1 := hunit

/-- The displayed momentum has zero derivative along an actual unit timelike geodesic. -/
theorem hasDerivAt_momentumSquared_zero {γ : ℝ → E4} {I : Set ℝ}
    (hγ : metric.IsGeodesic γ I)
    (hunit : ∀ s ∈ I, g (γ s) (deriv γ s) (deriv γ s) = -1)
    {s : ℝ} (hs : s ∈ I) : HasDerivAt (momentumSquared γ) 0 s := by
  have hc := hasDerivAt_time_coordinate hγ hs
  have hv := hasDerivAt_time_velocity hγ hs
  have hu := unit_spatial_identity (hunit s hs)
  have hbalance :
      (1 + (γ s 0) ^ 2) *
          (4 * γ s 0 / (1 + spatialSquare (γ s)) ^ 2 *
            sdot (deriv γ s) (deriv γ s)) =
        γ s 0 * ((deriv γ s 0) ^ 2 - 1) := by
    calc
      _ = γ s 0 * (spatialCoefficient (γ s) *
          sdot (deriv γ s) (deriv γ s)) := by
        dsimp [spatialCoefficient]
        ring
      _ = _ := by rw [hu]
  have hd : HasDerivAt (momentumSquared γ)
      ((2 * γ s 0 * deriv γ s 0) * ((deriv γ s 0) ^ 2 - 1) +
        (1 + (γ s 0) ^ 2) *
          (2 * deriv γ s 0 *
            (-(4 * γ s 0 / (1 + spatialSquare (γ s)) ^ 2 *
              sdot (deriv γ s) (deriv γ s))))) s := by
    convert ((hc.pow 2).const_add 1).mul ((hv.pow 2).sub_const 1) using 1 <;>
      first | rfl | norm_num
  refine hd.congr_deriv ?_
  linear_combination -(2 * deriv γ s 0) * hbalance

/-- The first integral is constant on the actual connected parameter domain. -/
theorem momentumSquared_const {γ : ℝ → E4} {I : Set ℝ}
    (hγ : metric.IsGeodesic γ I)
    (hunit : ∀ s ∈ I, g (γ s) (deriv γ s) (deriv γ s) = -1)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    momentumSquared γ a = momentumSquared γ b := by
  have hd : ∀ s ∈ I, HasDerivAt (momentumSquared γ) 0 s :=
    fun _ hs => hasDerivAt_momentumSquared_zero hγ hunit hs
  exact hγ.isOpen.is_const_of_deriv_eq_zero hγ.isPreconnected
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) ha hb

theorem momentumSquared_nonneg {γ : ℝ → E4} {s : ℝ}
    (hunit : g (γ s) (deriv γ s) (deriv γ s) = -1) :
    0 ≤ momentumSquared γ s := by
  have hsp : 0 ≤ spatialCoefficient (γ s) * sdot (deriv γ s) (deriv γ s) :=
    mul_nonneg (spatialCoefficient_pos (γ s)).le (sdot_self_nonneg (deriv γ s))
  rw [unit_spatial_identity hunit] at hsp
  exact mul_nonneg (timeDenominator_pos (γ s)).le hsp

/-- A unit vector with positive time component has time component at least one. -/
theorem one_le_time_velocity_of_unit {z v : E4} (hunit : g z v v = -1)
    (hfuture : 0 < v 0) : 1 ≤ v 0 := by
  have hsp : 0 ≤ spatialCoefficient z * sdot v v :=
    mul_nonneg (spatialCoefficient_pos z).le (sdot_self_nonneg v)
  rw [unit_spatial_identity hunit] at hsp
  nlinarith

/-- An actual unit geodesic on the whole affine line, with positive time velocity, crosses
every coordinate-time slice.  Completeness is the explicit parameter-domain hypothesis. -/
theorem time_surjective_of_unit_complete {γ : ℝ → E4}
    (hγ : metric.IsGeodesic γ univ)
    (hunit : ∀ s : ℝ, g (γ s) (deriv γ s) (deriv γ s) = -1)
    (hfuture : ∀ s : ℝ, 0 < deriv γ s 0) :
    Function.Surjective (fun s => γ s 0) := by
  exact clock_surjective_of_deriv_ge_one
    (fun s => hasDerivAt_time_coordinate hγ (mem_univ s))
    (fun s => one_le_time_velocity_of_unit (hunit s) (hfuture s))

end SingularityLab.Geometry.BounceWindow
