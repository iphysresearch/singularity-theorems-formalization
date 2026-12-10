import SingularityLab.Geometry.BounceWindowSpacetime
import Mathlib.Analysis.Convex.PathConnected

/-!
# Actual polygonal connectedness of the bounce-window domain

Every point is joined to the actual origin by at most three straight
segments. No convexity of either cap is used and no complete curve is asserted.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry.BounceWindow

open Set
open Minkowski (E4 ev)
open Flrw (sdot)

noncomputable def replaceTime (z : E4) (t : ℝ) : E4 := ![t, z 1, z 2, z 3]
noncomputable def axisPoint (t c : ℝ) : E4 := ![t, c, 0, 0]

theorem replaceTime_time (z : E4) (t : ℝ) : replaceTime z t 0 = t := rfl
theorem axisPoint_time (t c : ℝ) : axisPoint t c 0 = t := rfl

theorem replaceTime_original (z : E4) : replaceTime z (z 0) = z := by
  ext i
  fin_cases i <;> rfl

theorem spatialHeight_replaceTime (z : E4) (t : ℝ) :
    spatialHeight (replaceTime z t) = spatialHeight z := rfl

theorem continuous_replaceTime (z : E4) : Continuous (replaceTime z) := by
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [replaceTime] <;> fun_prop

theorem continuous_axisPoint (c : ℝ) : Continuous (fun t => axisPoint t c) := by
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [axisPoint] <;> fun_prop

theorem spatialHeight_axis_neg (t : ℝ) : spatialHeight (axisPoint t (-1)) = -1 := by
  simp [axisPoint, spatialHeight, spatialSquare, sdot]
  norm_num

theorem spatialHeight_axis_pos (t : ℝ) : spatialHeight (axisPoint t 1) = 1 := by
  simp [axisPoint, spatialHeight, spatialSquare, sdot]
  norm_num

/-- A spatial line segment at any time different from the two cut times stays in U. -/
theorem joinedIn_safe_slice {z w : E4} {t : ℝ}
    (hz : z 0 = t) (hw : w 0 = t)
    (hminus : t ≠ -windowTime) (hplus : t ≠ windowTime) :
    JoinedIn windowDomain z w := by
  refine ⟨Path.segment z w, fun s => ?_⟩
  have ht : (Path.segment z w s) 0 = t := by
    rw [Path.segment_apply, AffineMap.lineMap_apply_module]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz, hw]
    ring
  change ((Path.segment z w s) 0 ≠ -windowTime ∨ _) ∧
    ((Path.segment z w s) 0 ≠ windowTime ∨ _)
  exact ⟨Or.inl (by rwa [ht]), Or.inl (by rwa [ht])⟩

theorem rescale_eq_negative_cut {t s : ℝ} (ht : -windowTime ≤ t)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (heq : (1 - s) * t = -windowTime) :
    t = -windowTime := by
  have hT : 0 < windowTime := by norm_num [windowTime]
  by_cases ht0 : t ≤ 0
  · have hmul := mul_nonneg hs0 (neg_nonneg.mpr ht0)
    nlinarith
  · have htpos : 0 < t := lt_of_not_ge ht0
    have hmul := mul_nonneg (sub_nonneg.mpr hs1) htpos.le
    nlinarith

theorem rescale_eq_positive_cut {t s : ℝ} (ht : t ≤ windowTime)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (heq : (1 - s) * t = windowTime) :
    t = windowTime := by
  have hT : 0 < windowTime := by norm_num [windowTime]
  by_cases ht0 : 0 ≤ t
  · have hmul := mul_nonneg hs0 ht0
    nlinarith
  · have htneg : t < 0 := lt_of_not_ge ht0
    have hmul := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs1) htneg.le
    nlinarith

/-- A middle-slab vertical segment can meet a cut only at an original cut endpoint;
the strict cap condition there comes from the actual endpoint's membership in U. -/
theorem middle_vertical_mem {z : E4} (hz : z ∈ windowDomain)
    (hlo : -windowTime ≤ z 0) (hhi : z 0 ≤ windowTime)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    replaceTime z ((1 - s) * z 0) ∈ windowDomain := by
  change (z 0 ≠ -windowTime ∨ spatialHeight z < -capHeight) ∧
    (z 0 ≠ windowTime ∨ capHeight < spatialHeight z) at hz
  constructor
  · rcases hz.1 with hne | hcap
    · left
      change (1 - s) * z 0 ≠ -windowTime
      intro heq
      exact hne (rescale_eq_negative_cut hlo hs0 hs1 heq)
    · right
      rwa [spatialHeight_replaceTime]
  · rcases hz.2 with hne | hcap
    · left
      change (1 - s) * z 0 ≠ windowTime
      intro heq
      exact hne (rescale_eq_positive_cut hhi hs0 hs1 heq)
    · right
      rwa [spatialHeight_replaceTime]

theorem joinedIn_middle_vertical {z : E4} (hz : z ∈ windowDomain)
    (hlo : -windowTime ≤ z 0) (hhi : z 0 ≤ windowTime) :
    JoinedIn windowDomain z (replaceTime z 0) := by
  apply JoinedIn.ofLine (f := fun s : ℝ => replaceTime z ((1 - s) * z 0))
  · exact ((continuous_replaceTime z).comp (by fun_prop)).continuousOn
  · simpa only [sub_zero, one_mul] using replaceTime_original z
  · simp only [sub_self, zero_mul]
  · rintro _ ⟨s, hs, rfl⟩
    exact middle_vertical_mem hz hlo hhi hs.1 hs.2

theorem joinedIn_negative_axis {t : ℝ} (ht : t ≤ 0) :
    JoinedIn windowDomain (axisPoint t (-1)) (axisPoint 0 (-1)) := by
  apply JoinedIn.ofLine (f := fun s : ℝ => axisPoint ((1 - s) * t) (-1))
  · exact ((continuous_axisPoint (-1)).comp (by fun_prop)).continuousOn
  · simp only [sub_zero, one_mul]
  · simp only [sub_self, zero_mul]
  · rintro _ ⟨s, hs, rfl⟩
    constructor
    · right
      rw [spatialHeight_axis_neg]
      norm_num [capHeight]
    · left
      change (1 - s) * t ≠ windowTime
      intro heq
      have hmul := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) ht
      norm_num [windowTime] at *
      linarith

theorem joinedIn_positive_axis {t : ℝ} (ht : 0 ≤ t) :
    JoinedIn windowDomain (axisPoint t 1) (axisPoint 0 1) := by
  apply JoinedIn.ofLine (f := fun s : ℝ => axisPoint ((1 - s) * t) 1)
  · exact ((continuous_axisPoint 1).comp (by fun_prop)).continuousOn
  · simp only [sub_zero, one_mul]
  · simp only [sub_self, zero_mul]
  · rintro _ ⟨s, hs, rfl⟩
    constructor
    · left
      change (1 - s) * t ≠ -windowTime
      intro heq
      have hmul := mul_nonneg (sub_nonneg.mpr hs.2) ht
      norm_num [windowTime] at *
      linarith
    · right
      rw [spatialHeight_axis_pos]
      norm_num [capHeight]

/-- Explicit polygonal connection to the same actual origin. -/
theorem joinedIn_origin {z : E4} (hz : z ∈ windowDomain) :
    JoinedIn windowDomain z 0 := by
  have hT : 0 < windowTime := by norm_num [windowTime]
  have hzeroMinus : (0 : ℝ) ≠ -windowTime := by norm_num [windowTime]
  have hzeroPlus : (0 : ℝ) ≠ windowTime := by norm_num [windowTime]
  by_cases hbelow : z 0 < -windowTime
  · have hspatial : JoinedIn windowDomain z (axisPoint (z 0) (-1)) :=
      joinedIn_safe_slice rfl (axisPoint_time _ _) (by linarith) (by linarith)
    exact hspatial.trans ((joinedIn_negative_axis (by linarith)).trans
      (joinedIn_safe_slice (axisPoint_time _ _) rfl hzeroMinus hzeroPlus))
  · by_cases habove : windowTime < z 0
    · have hspatial : JoinedIn windowDomain z (axisPoint (z 0) 1) :=
        joinedIn_safe_slice rfl (axisPoint_time _ _) (by linarith) (by linarith)
      exact hspatial.trans ((joinedIn_positive_axis (by linarith)).trans
        (joinedIn_safe_slice (axisPoint_time _ _) rfl hzeroMinus hzeroPlus))
    · exact (joinedIn_middle_vertical hz (le_of_not_gt hbelow) (le_of_not_gt habove)).trans
        (joinedIn_safe_slice (replaceTime_time _ _) rfl hzeroMinus hzeroPlus)

theorem isPathConnected_windowDomain : IsPathConnected windowDomain :=
  ⟨0, zero_mem_windowDomain, fun _ hz => (joinedIn_origin hz).symm⟩

instance windowPathConnectedSpace : PathConnectedSpace Window :=
  isPathConnected_iff_pathConnectedSpace.mp isPathConnected_windowDomain

instance windowConnectedSpace : ConnectedSpace Window := inferInstance

end SingularityLab.Geometry.BounceWindow
