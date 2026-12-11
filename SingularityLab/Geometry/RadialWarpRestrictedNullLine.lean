import SingularityLab.Geometry.RadialWarpRestrictedChronology
import SingularityLab.Geometry.RadialWarpControlledNullConjugate
import SingularityLab.Geometry.P07PlusGoalWitness
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.ControlledTube
open Set MeasureTheory Filter Topology MatrixODE
open Minkowski (E4)
variable (V : Set E4) (hV : IsOpen V) (hVG : V ⊆ good)
theorem restrictedCarrier_nonempty_of_null_image
    (hImage : ∀ s, nullCircleCoords collarWarp collarWarp_contDiff warpLower s ∈ V) :
    Nonempty (OpenMetric.Carrier (restrictedMetric V hV hVG)) :=
  ⟨⟨nullCircleCoords collarWarp collarWarp_contDiff warpLower 0, hImage 0⟩⟩

variable [Nonempty (OpenMetric.Carrier (restrictedMetric V hV hVG))]
variable (hmem : ∀ s, nullCircleCoords collarWarp collarWarp_contDiff warpLower s ∈ V)
noncomputable def restrictedNullLine (s : ℝ) : OpenMetric.Carrier (restrictedMetric V hV hVG) :=
  ⟨nullCircleCoords collarWarp collarWarp_contDiff warpLower s, hmem s⟩
theorem restrictedNullLine_geodesic :
    (restrictedSpacetime V hV hVG).IsSpacetimeGeodesic (restrictedNullLine V hV hVG hmem) univ := by
  apply (OpenMetric.spacetime_geodesic_iff _ _ _ _).mpr
  apply (LorentzMetric.restrictDomain_isGeodesic_iff metric V hV
    (fun _ hz => (hVG hz).1)).mpr
  refine ⟨?_, fun s _ => hmem s⟩
  exact (Tube.spacetime_geodesic_iff collarWarp_contDiff collarWarp_pos Q_contDiff L_contDiff).mp
    nullLine_test.1

theorem restrictedNullLine_test :
    P07PlusSpec.IsCompleteNullLine (restrictedSpacetime V hV hVG)
      (restrictedNullLine V hV hVG hmem) := by
  refine ⟨restrictedNullLine_geodesic V hV hVG hmem, ?_, ?_⟩
  · intro s
    exact nullLine_test.2.1 s
  · intro s
    exact nullLine_test.2.2 s

theorem restrictedNullLine_isMaximal :
    (restrictedSpacetime V hV hVG).IsMaximalSpacetimeGeodesic
      (restrictedNullLine V hV hVG hmem) univ :=
  ⟨restrictedNullLine_geodesic V hV hVG hmem, fun _ _ _ _ _ => subset_univ _⟩

theorem restrictedNullLine_ricA :
    (restrictedSpacetime V hV hVG).ricA (restrictedNullLine V hV hVG hmem) =
      spacetime.ricA nullLine := rfl

theorem restrictedNullLine_ricA_integrable :
    Integrable ((restrictedSpacetime V hV hVG).ricA (restrictedNullLine V hV hVG hmem)) :=
  nullLine_ricA_integrable

theorem restrictedNullLine_ricA_neg (s : ℝ) :
    (restrictedSpacetime V hV hVG).ricA (restrictedNullLine V hV hVG hmem) s < 0 :=
  nullLine_ricA_neg s

theorem restrictedNullLine_ricA_total_neg :
    (∫ s : ℝ, (restrictedSpacetime V hV hVG).ricA (restrictedNullLine V hV hVG hmem) s) < 0 :=
  nullLine_ricA_total_neg

include hmem in
theorem restrictedSpacetime_nonemptyNull :
    P07PlusSpec.P07PlusNonemptyNull (restrictedSpacetime V hV hVG) :=
  ⟨restrictedNullLine V hV hVG hmem, restrictedNullLine_test V hV hVG hmem⟩

include hmem in
theorem restrictedSpacetime_not_NewFixed : ¬ P07PlusSpec.NewFixed (restrictedSpacetime V hV hVG) := by
  intro h
  have hc := restrictedNullLine_test V hV hVG hmem
  have hh := h.2 (restrictedNullLine V hV hVG hmem) hc.1 hc.2.1 hc.2.2
  have hi := restrictedNullLine_ricA_integrable V hV hVG hmem
  have hp := (twoSidedHalfPlateauAverage_iff hi).mp hh 0
  have he := total_eq_pastPart_add_futurePart hi 0
  have hn : total ((restrictedSpacetime V hV hVG).ricA (restrictedNullLine V hV hVG hmem)) < 0 :=
    restrictedNullLine_ricA_total_neg V hV hVG hmem
  rw [he] at hn
  linarith [hp.1, hp.2]

noncomputable def negativeRegionNullLine :=
  restrictedNullLine good isOpen_good subset_rfl nullCircleCoords_mem_good

theorem negativeRegionNullLine_test :
    P07PlusSpec.IsCompleteNullLine negativeRegionSpacetime negativeRegionNullLine :=
  restrictedNullLine_test good isOpen_good subset_rfl nullCircleCoords_mem_good

theorem negativeRegionNullLine_ricA_integrable :
    Integrable (negativeRegionSpacetime.ricA negativeRegionNullLine) := nullLine_ricA_integrable

theorem negativeRegionNullLine_ricA_total_neg :
    (∫ s : ℝ, negativeRegionSpacetime.ricA negativeRegionNullLine s) < 0 := nullLine_ricA_total_neg

theorem negativeRegionSpacetime_not_NewFixed : ¬ P07PlusSpec.NewFixed negativeRegionSpacetime :=
  restrictedSpacetime_not_NewFixed good isOpen_good subset_rfl nullCircleCoords_mem_good
include hmem in
theorem restrictedSpacetime_not_OldFixed : ¬ P07PlusSpec.OldFixed (restrictedSpacetime V hV hVG) := by
  intro h
  exact restrictedSpacetime_not_NewFixed V hV hVG hmem
    (P07PlusSpec.p07Plus_old_to_new _ h)

theorem negativeRegionSpacetime_not_OldFixed : ¬ P07PlusSpec.OldFixed negativeRegionSpacetime :=
  restrictedSpacetime_not_OldFixed good isOpen_good subset_rfl nullCircleCoords_mem_good

end SingularityLab.Geometry.RadialWarp.ControlledTube
