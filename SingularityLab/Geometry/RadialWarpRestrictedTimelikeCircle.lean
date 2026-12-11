import SingularityLab.Geometry.RadialWarpTimelikeTube
import SingularityLab.Geometry.RadialWarpRestrictedNullLine

/-!
Actual unit timelike circles on the same restricted carrier.
Generic V requires explicit whole-image membership. For concrete Good that
membership is proved, and no geodesic/future/unit/Nonempty control remains.
This intermediate Good spacetime is not the final gated G2 spacetime.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry.RadialWarp.ControlledTube
open Set
open Minkowski (E4)

theorem fastTimelikeWarpUpper (t : ℝ) : collarWarp t ≤ Real.sqrt 2 :=
  (collarWarp_bounds t).2

noncomputable def fastTimelikeCoords (p s : ℝ) : E4 :=
  timelikeCircleCoords collarWarp p collarWarp_contDiff warpLower fastTimelikeWarpUpper s

noncomputable def fastTimelikeParentLine (p : ℝ) : ℝ → OpenMetric.Carrier metric :=
  Tube.completeTimelikeCircle collarWarp_contDiff warpLower fastTimelikeWarpUpper p
    Q_contDiff L_contDiff

-- A genuine parent witness is supplied before elaborating parent charted statements.
private theorem fastTimelikeParentNonempty : Nonempty (OpenMetric.Carrier metric) :=
  ⟨fastTimelikeParentLine 1 0⟩
attribute [local instance] fastTimelikeParentNonempty

theorem fastTimelikeParentLine_test (p : ℝ) :
    P07PlusSpec.IsCompleteTimelikeLine spacetime (fastTimelikeParentLine p) :=
  Tube.completeTimelikeCircle_test collarWarp_contDiff warpLower fastTimelikeWarpUpper p
    Q_contDiff L_contDiff

theorem fastTimelikeParentLine_unit (p s : ℝ) :
    spacetime.gA (fastTimelikeParentLine p) (vel (fastTimelikeParentLine p))
      (vel (fastTimelikeParentLine p)) s = -1 :=
  Tube.completeTimelikeCircle_unit collarWarp_contDiff warpLower fastTimelikeWarpUpper p
    Q_contDiff L_contDiff s

theorem fastTimelikeCoords_mem_good (p s : ℝ) : fastTimelikeCoords p s ∈ good :=
  axis_mem_good _ _

variable (V : Set E4) (hV : IsOpen V) (hVG : V ⊆ good)

-- No restricted Nonempty instance is needed to prove this real image-zero witness.
theorem restrictedCarrier_nonempty_of_timelike_image (p : ℝ)
    (hImage : ∀ s, fastTimelikeCoords p s ∈ V) :
    Nonempty (OpenMetric.Carrier (restrictedMetric V hV hVG)) :=
  ⟨⟨fastTimelikeCoords p 0, hImage 0⟩⟩

-- All controls precede the result type. A subtype curve itself needs no chart instance.
noncomputable def restrictedTimelikeCircleLine (p : ℝ)
    (hmem : ∀ s, fastTimelikeCoords p s ∈ V) (s : ℝ) :
    OpenMetric.Carrier (restrictedMetric V hV hVG) :=
  ⟨fastTimelikeCoords p s, hmem s⟩

section GenericRestricted
variable [Nonempty (OpenMetric.Carrier (restrictedMetric V hV hVG))]
variable (p : ℝ) (hmem : ∀ s, fastTimelikeCoords p s ∈ V)

theorem restrictedTimelikeCircleLine_val (s : ℝ) :
    (restrictedTimelikeCircleLine V hV hVG p hmem s : E4) = fastTimelikeCoords p s := rfl

theorem restrictedTimelikeCircleLine_geodesic :
    (restrictedSpacetime V hV hVG).IsSpacetimeGeodesic
      (restrictedTimelikeCircleLine V hV hVG p hmem) univ := by
  apply (OpenMetric.spacetime_geodesic_iff _ _ _ _).mpr
  apply (LorentzMetric.restrictDomain_isGeodesic_iff metric V hV
    (fun _ hz => (hVG hz).1)).mpr
  refine ⟨?_, fun s _ => hmem s⟩
  exact (Tube.spacetime_geodesic_iff collarWarp_contDiff collarWarp_pos Q_contDiff L_contDiff).mp
    (fastTimelikeParentLine_test p).1

-- Whole-function equality precedes any use of the actual new velocity.
theorem restrictedTimelikeCircleLine_coordinateFunction :
    (fun s => (restrictedTimelikeCircleLine V hV hVG p hmem s : E4)) =
      (fun s => (fastTimelikeParentLine p s : E4)) := rfl

theorem restrictedTimelikeCircleLine_vel :
    vel (E := E4) (restrictedTimelikeCircleLine V hV hVG p hmem) =
      vel (E := E4) (fastTimelikeParentLine p) := rfl

theorem restrictedTimelikeCircleLine_gA (Z W : ℝ → E4) (s : ℝ) :
    (restrictedSpacetime V hV hVG).gA (restrictedTimelikeCircleLine V hV hVG p hmem) Z W s =
      spacetime.gA (fastTimelikeParentLine p) Z W s := rfl

theorem restrictedTimelikeCircleLine_unit (s : ℝ) :
    (restrictedSpacetime V hV hVG).gA (restrictedTimelikeCircleLine V hV hVG p hmem)
      (vel (restrictedTimelikeCircleLine V hV hVG p hmem))
      (vel (restrictedTimelikeCircleLine V hV hVG p hmem)) s = -1 := by
  rw [restrictedTimelikeCircleLine_vel, restrictedTimelikeCircleLine_gA]
  exact fastTimelikeParentLine_unit p s

theorem restrictedTimelikeCircleLine_future (s : ℝ) :
    (restrictedSpacetime V hV hVG).IsFutureVec
      (restrictedTimelikeCircleLine V hV hVG p hmem s)
      (vel (restrictedTimelikeCircleLine V hV hVG p hmem) s) :=
  ((fastTimelikeParentLine_test p).2 s).2

theorem restrictedTimelikeCircleLine_tCone (s : ℝ) :
    (restrictedSpacetime V hV hVG).TCone
      (restrictedTimelikeCircleLine V hV hVG p hmem s)
      (vel (restrictedTimelikeCircleLine V hV hVG p hmem) s) :=
  (fastTimelikeParentLine_test p).2 s

theorem restrictedTimelikeCircleLine_test :
    P07PlusSpec.IsCompleteTimelikeLine (restrictedSpacetime V hV hVG)
      (restrictedTimelikeCircleLine V hV hVG p hmem) :=
  ⟨restrictedTimelikeCircleLine_geodesic V hV hVG p hmem,
    restrictedTimelikeCircleLine_tCone V hV hVG p hmem⟩

theorem restrictedTimelikeCircleLine_isMaximal :
    (restrictedSpacetime V hV hVG).IsMaximalSpacetimeGeodesic
      (restrictedTimelikeCircleLine V hV hVG p hmem) univ :=
  ⟨restrictedTimelikeCircleLine_geodesic V hV hVG p hmem,
    fun _ _ _ _ _ => subset_univ _⟩

include hmem in
theorem restrictedSpacetime_nonemptyTimelikeCircle :
    P07PlusSpec.P07PlusNonemptyTimelike (restrictedSpacetime V hV hVG) :=
  ⟨restrictedTimelikeCircleLine V hV hVG p hmem,
    restrictedTimelikeCircleLine_test V hV hVG p hmem⟩
end GenericRestricted

-- This is an actual image-zero proof, before the concrete subtype-line factory.
theorem negativeRegionTimelikeCarrier_nonempty (p : ℝ) :
    Nonempty (OpenMetric.Carrier (restrictedMetric good isOpen_good subset_rfl)) :=
  restrictedCarrier_nonempty_of_timelike_image good isOpen_good subset_rfl p
    (fastTimelikeCoords_mem_good p)

private theorem fastTimelikeGoodNonempty :
    Nonempty (OpenMetric.Carrier (restrictedMetric good isOpen_good subset_rfl)) :=
  negativeRegionTimelikeCarrier_nonempty 1
attribute [local instance] fastTimelikeGoodNonempty

noncomputable def negativeRegionTimelikeLine (p : ℝ) :
    ℝ → OpenMetric.Carrier (restrictedMetric good isOpen_good subset_rfl) :=
  restrictedTimelikeCircleLine good isOpen_good subset_rfl p (fastTimelikeCoords_mem_good p)

theorem negativeRegionTimelikeLine_test (p : ℝ) :
    P07PlusSpec.IsCompleteTimelikeLine negativeRegionSpacetime (negativeRegionTimelikeLine p) :=
  restrictedTimelikeCircleLine_test good isOpen_good subset_rfl p (fastTimelikeCoords_mem_good p)

theorem negativeRegionTimelikeLine_unit (p s : ℝ) :
    negativeRegionSpacetime.gA (negativeRegionTimelikeLine p)
      (vel (negativeRegionTimelikeLine p)) (vel (negativeRegionTimelikeLine p)) s = -1 :=
  restrictedTimelikeCircleLine_unit good isOpen_good subset_rfl p (fastTimelikeCoords_mem_good p) s

theorem negativeRegionTimelikeLine_future (p s : ℝ) :
    negativeRegionSpacetime.IsFutureVec (negativeRegionTimelikeLine p s)
      (vel (negativeRegionTimelikeLine p) s) :=
  restrictedTimelikeCircleLine_future good isOpen_good subset_rfl p (fastTimelikeCoords_mem_good p) s

theorem negativeRegionTimelikeLine_isMaximal (p : ℝ) :
    negativeRegionSpacetime.IsMaximalSpacetimeGeodesic (negativeRegionTimelikeLine p) univ :=
  restrictedTimelikeCircleLine_isMaximal good isOpen_good subset_rfl p (fastTimelikeCoords_mem_good p)

theorem negativeRegionTimelikeLine_anchor (p : ℝ) :
    (negativeRegionTimelikeLine p 0 : E4) = nullCirclePoint 0 0 :=
  timelikeCircleCoords_zero collarWarp_contDiff warpLower fastTimelikeWarpUpper p

theorem negativeRegionSpacetime_nonemptyTimelikeCircle :
    P07PlusSpec.P07PlusNonemptyTimelike negativeRegionSpacetime :=
  ⟨negativeRegionTimelikeLine 1, negativeRegionTimelikeLine_test 1⟩

theorem negativeRegionSpacetime_nonemptyPositiveTimelikeCircle :
    ∃ p : ℝ, 0 < p ∧
      P07PlusSpec.IsCompleteTimelikeLine negativeRegionSpacetime (negativeRegionTimelikeLine p) :=
  ⟨1, zero_lt_one, negativeRegionTimelikeLine_test 1⟩

/-- Actual Ricci on every member of this actual unit timelike family is negative.
No claim about its all-time integrability or averaged compensation follows here. -/
theorem negativeRegionTimelikeLine_ricA_neg (p s : ℝ) :
    negativeRegionSpacetime.ricA (negativeRegionTimelikeLine p) s < 0 := by
  let G := negativeRegionTimelikeLine p
  have hx : (G s : E4) ∈ good := (G s).property
  have hv0 : vel (E := E4) G s ≠ 0 := by
    intro hz
    have hn := negativeRegionTimelikeLine_unit p s
    change negativeRegionSpacetime.gA G (vel (E := E4) G) (vel (E := E4) G) s = -1 at hn
    simp [LorentzSpacetime.gA, hz] at hn
  have hc : metric.g (G s : E4) (vel (E := E4) G s) (vel (E := E4) G s) ≤ 0 := by
    change negativeRegionSpacetime.gA G (vel (E := E4) G) (vel (E := E4) G) s ≤ 0
    rw [negativeRegionTimelikeLine_unit]
    norm_num
  change metric.ricci (G s : E4) (vel (E := E4) G s) (vel (E := E4) G s) < 0
  exact hx.2 _ hv0 hc

end SingularityLab.Geometry.RadialWarp.ControlledTube
