import SingularityLab.Geometry.BounceWindowMomentum

/-!
# Actual height estimate and complete-unit-geodesic window exclusion

The height derivative is calculated from the actual rational function.
Its sharp round-gradient bound is algebraic.  The final exclusion concerns geodesics of the
actual window metric, using the already proved actual momentum first integral.
It does not assert Ricci formulas, existence of a complete geodesic, or a general-B witness.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry.BounceWindow

open Set
open Minkowski (E4 ev)
open Flrw (sdot sdot_self_nonneg)

/-- The actual directional derivative of the stereographic height formula. -/
noncomputable def heightDerivative (z v : E4) : ℝ :=
  2 * v 1 / (1 + spatialSquare z) -
    4 * z 1 * sdot z v / (1 + spatialSquare z) ^ 2

theorem hasDerivAt_spatialSquare_of_hasDerivAt {γ : ℝ → E4} {v : E4} {s : ℝ}
    (hγ : HasDerivAt γ v s) :
    HasDerivAt (fun u => spatialSquare (γ u)) (2 * sdot (γ s) v) s := by
  have hc (i : Fin 4) := hasDerivAt_pi.1 hγ i
  convert (((hc 1).mul (hc 1)).add ((hc 2).mul (hc 2))).add
    ((hc 3).mul (hc 3)) using 1 <;> first | rfl | (simp only [sdot]; ring)

/-- The rational derivative is tied to the actual height function along every differentiable
curve, and in particular along actual metric geodesics. -/
theorem hasDerivAt_spatialHeight_of_hasDerivAt {γ : ℝ → E4} {v : E4} {s : ℝ}
    (hγ : HasDerivAt γ v s) :
    HasDerivAt (fun u => spatialHeight (γ u)) (heightDerivative (γ s) v) s := by
  have hn := (hasDerivAt_pi.1 hγ 1).const_mul 2
  have hd := (hasDerivAt_spatialSquare_of_hasDerivAt hγ).const_add 1
  have hB0 : 1 + spatialSquare (γ s) ≠ 0 := (spatialDenominator_pos (γ s)).ne'
  have h := hn.div hd hB0
  have h' : HasDerivAt (fun u => spatialHeight (γ u))
      ((2 * v 1 * (1 + spatialSquare (γ s)) -
        (2 * γ s 1) * (2 * sdot (γ s) v)) / (1 + spatialSquare (γ s)) ^ 2) s := by
    convert h using 1 <;> rfl
  refine h'.congr_deriv ?_
  dsimp [heightDerivative]
  field_simp [hB0]
  ring

/-- Three-dimensional Euclidean Cauchy-Schwarz, independent of the ambient function norm. -/
theorem sdot_sq_le (u v : E4) : (sdot u v) ^ 2 ≤ sdot u u * sdot v v := by
  unfold sdot
  nlinarith [sq_nonneg (u 1 * v 2 - u 2 * v 1),
    sq_nonneg (u 1 * v 3 - u 3 * v 1),
    sq_nonneg (u 2 * v 3 - u 3 * v 2)]

/-- Spatial numerator vector of the height differential. Its time component is unused. -/
noncomputable def heightNumeratorVector (z : E4) : E4 :=
  (1 + spatialSquare z) • ev 1 - (2 * z 1) • z

theorem heightNumeratorVector_sdot (z v : E4) :
    sdot (heightNumeratorVector z) v =
      (1 + spatialSquare z) * v 1 - 2 * z 1 * sdot z v := by
  simp [heightNumeratorVector, sdot, ev]
  ring

theorem heightNumeratorVector_sq (z : E4) :
    sdot (heightNumeratorVector z) (heightNumeratorVector z) =
      (1 + spatialSquare z) ^ 2 - 4 * (z 1) ^ 2 := by
  simp [heightNumeratorVector, spatialSquare, sdot, ev]
  ring

theorem heightDerivative_eq_numerator (z v : E4) :
    heightDerivative z v = 2 / (1 + spatialSquare z) ^ 2 *
      sdot (heightNumeratorVector z) v := by
  rw [heightNumeratorVector_sdot]
  dsimp [heightDerivative]
  field_simp [(spatialDenominator_pos z).ne']
  ring

/-- The sharp height-differential estimate, with the coefficient `1-q²` calculated from
the numerator vector above. No metric-curvature formula is involved. -/
theorem heightDerivative_sq_le_sharp (z v : E4) :
    (heightDerivative z v) ^ 2 ≤
      (1 - (spatialHeight z) ^ 2) * (4 / (1 + spatialSquare z) ^ 2) * sdot v v := by
  have hcs := sdot_sq_le (heightNumeratorVector z) v
  rw [heightNumeratorVector_sq] at hcs
  calc
    (heightDerivative z v) ^ 2 =
        (2 / (1 + spatialSquare z) ^ 2) ^ 2 *
          (sdot (heightNumeratorVector z) v) ^ 2 := by
      rw [heightDerivative_eq_numerator, mul_pow]
    _ ≤ (2 / (1 + spatialSquare z) ^ 2) ^ 2 *
        (((1 + spatialSquare z) ^ 2 - 4 * (z 1) ^ 2) * sdot v v) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = _ := by
      dsimp [spatialHeight]
      field_simp [(spatialDenominator_pos z).ne']
      ring

theorem heightDerivative_sq_le_round (z v : E4) :
    (heightDerivative z v) ^ 2 ≤ 4 / (1 + spatialSquare z) ^ 2 * sdot v v := by
  have hsharp := heightDerivative_sq_le_sharp z v
  have hm : 0 ≤ 4 / (1 + spatialSquare z) ^ 2 * sdot v v :=
    mul_nonneg (by positivity) (sdot_self_nonneg v)
  have hnonneg := mul_nonneg (sq_nonneg (spatialHeight z)) hm
  nlinarith

/-- The candidate speed becomes the actual time-normalized speed once the proved momentum
identity is used. This statement is pointwise algebra, with no supplied geodesic equation. -/
theorem candidateSpeed_mul_time_velocity_eq {z v : E4} {p : ℝ}
    (hfuture : 0 < v 0)
    (hmomentum : (1 + (z 0) ^ 2) * ((v 0) ^ 2 - 1) = p ^ 2) :
    candidateSpeed p (z 0) * v 0 = p / (1 + (z 0) ^ 2) := by
  have hA : 0 < 1 + (z 0) ^ 2 := timeDenominator_pos z
  have hAp : 1 + (z 0) ^ 2 + p ^ 2 = (1 + (z 0) ^ 2) * (v 0) ^ 2 := by
    nlinarith [hmomentum]
  have hden : 0 < Real.sqrt (1 + (z 0) ^ 2) *
      Real.sqrt (1 + (z 0) ^ 2 + p ^ 2) := by
    apply mul_pos <;> apply Real.sqrt_pos.mpr <;> positivity
  have hdensq :
      (Real.sqrt (1 + (z 0) ^ 2) * Real.sqrt (1 + (z 0) ^ 2 + p ^ 2)) ^ 2 =
        ((1 + (z 0) ^ 2) * v 0) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt (by positivity), hAp]
    ring
  have hdeneq : Real.sqrt (1 + (z 0) ^ 2) *
      Real.sqrt (1 + (z 0) ^ 2 + p ^ 2) = (1 + (z 0) ^ 2) * v 0 :=
    (sq_eq_sq₀ hden.le (mul_pos hA hfuture).le).mp hdensq
  unfold candidateSpeed
  rw [hdeneq]
  field_simp [hA.ne', hfuture.ne']

/-- The actual height derivative of a unit vector obeys the earlier candidate-speed bound,
with its momentum supplied by the actual first integral in the geodesic application below. -/
theorem heightDerivative_le_candidateSpeed_of_unit {z v : E4} {p : ℝ}
    (hp : 0 ≤ p) (hunit : g z v v = -1) (hfuture : 0 < v 0)
    (hmomentum : (1 + (z 0) ^ 2) * ((v 0) ^ 2 - 1) = p ^ 2) :
    heightDerivative z v ≤ candidateSpeed p (z 0) * v 0 := by
  have hA : 0 < 1 + (z 0) ^ 2 := timeDenominator_pos z
  have hu := unit_spatial_identity hunit
  have hround : (4 / (1 + spatialSquare z) ^ 2 * sdot v v) *
      (1 + (z 0) ^ 2) = (v 0) ^ 2 - 1 := by
    calc
      _ = spatialCoefficient z * sdot v v := by dsimp [spatialCoefficient]; ring
      _ = _ := hu
  have hgradA : (heightDerivative z v) ^ 2 * (1 + (z 0) ^ 2) ≤ (v 0) ^ 2 - 1 := by
    calc
      _ ≤ (4 / (1 + spatialSquare z) ^ 2 * sdot v v) *
          (1 + (z 0) ^ 2) :=
        mul_le_mul_of_nonneg_right (heightDerivative_sq_le_round z v) hA.le
      _ = _ := hround
  have hgradAA := mul_le_mul_of_nonneg_right hgradA hA.le
  have hsq : (heightDerivative z v) ^ 2 ≤ (p / (1 + (z 0) ^ 2)) ^ 2 := by
    rw [div_pow]
    apply (le_div_iff₀ (pow_pos hA 2)).mpr
    calc
      _ = ((heightDerivative z v) ^ 2 * (1 + (z 0) ^ 2)) *
          (1 + (z 0) ^ 2) := by ring
      _ ≤ ((v 0) ^ 2 - 1) * (1 + (z 0) ^ 2) := hgradAA
      _ = p ^ 2 := by nlinarith [hmomentum]
  rw [candidateSpeed_mul_time_velocity_eq hfuture hmomentum]
  exact le_of_sq_le_sq hsq (div_nonneg hp hA.le)

/-- Every actual complete unit timelike geodesic with positive time velocity has squared
momentum greater than sixteen. Complete-test nonemptiness is a separate construction. -/
theorem complete_unit_momentumSquared_gt_sixteen {γ : ℝ → E4}
    (hγ : metric.IsGeodesic γ univ)
    (hunit : ∀ s : ℝ, g (γ s) (deriv γ s) (deriv γ s) = -1)
    (hfuture : ∀ s : ℝ, 0 < deriv γ s 0) :
    16 < momentumSquared γ 0 := by
  by_contra hn
  have hle : momentumSquared γ 0 ≤ 16 := le_of_not_gt hn
  let p : ℝ := Real.sqrt (momentumSquared γ 0)
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hpsq : p ^ 2 = momentumSquared γ 0 :=
    Real.sq_sqrt (momentumSquared_nonneg (hunit 0))
  have hp4 : p ≤ 4 := by nlinarith [hpsq]
  have hmomentum (s : ℝ) :
      (1 + (γ s 0) ^ 2) * ((deriv γ s 0) ^ 2 - 1) = p ^ 2 := by
    calc
      _ = momentumSquared γ s := rfl
      _ = momentumSquared γ 0 := momentumSquared_const hγ (fun u _ => hunit u)
        (mem_univ s) (mem_univ 0)
      _ = p ^ 2 := hpsq.symm
  apply no_low_momentum_two_window_trace hp hp4
    (Q := fun s => spatialHeight (γ s))
    (Q' := fun s => heightDerivative (γ s) (deriv γ s))
    (τ := fun s => γ s 0) (τ' := fun s => deriv γ s 0)
  · intro s
    exact hasDerivAt_spatialHeight_of_hasDerivAt (hγ.hasDerivAt s (mem_univ s))
  · intro s
    exact hasDerivAt_time_coordinate hγ (mem_univ s)
  · intro s
    exact one_le_time_velocity_of_unit (hunit s) (hfuture s)
  · intro s
    exact heightDerivative_le_candidateSpeed_of_unit hp (hunit s) (hfuture s) (hmomentum s)
  · intro s hs
    have hU := hγ.mem_U s (mem_univ s)
    change (γ s 0 ≠ -windowTime ∨ spatialHeight (γ s) < -capHeight) ∧
      (γ s 0 ≠ windowTime ∨ capHeight < spatialHeight (γ s)) at hU
    exact hU.1.resolve_left (not_not.mpr hs)
  · intro s hs
    have hU := hγ.mem_U s (mem_univ s)
    change (γ s 0 ≠ -windowTime ∨ spatialHeight (γ s) < -capHeight) ∧
      (γ s 0 ≠ windowTime ∨ capHeight < spatialHeight (γ s)) at hU
    exact hU.2.resolve_left (not_not.mpr hs)

end SingularityLab.Geometry.BounceWindow
