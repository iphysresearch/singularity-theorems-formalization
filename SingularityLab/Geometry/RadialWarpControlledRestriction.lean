import SingularityLab.Geometry.C2RicciGenericCurves
import SingularityLab.Geometry.RadialWarpControlledGood
import SingularityLab.Geometry.MetricDomainRestriction

/-! Actual carrier/metric/time-field construction on any explicitly open
nonempty subset of the proved Good region. Original maximal causal genericity
is derived from actual Ricci; no genericity field is supplied. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.ControlledTube
open Set
open Minkowski (E4)

noncomputable def restrictedMetric (V : Set E4) (hV : IsOpen V) (hVG : V ⊆ good) :
    LorentzMetric E4 := metric.restrictDomain V hV (fun _ hz => (hVG hz).1)

theorem restrictedMetric_time_cont (V : Set E4) (hV : IsOpen V) (hVG : V ⊆ good) :
    ContinuousOn timeVector (restrictedMetric V hV hVG).U :=
  (Tube.metric_time_cont collarWarp collarWarp_contDiff collarWarp_pos Q L Q_contDiff L_contDiff).mono
    (fun _ hz => (hVG hz).1)

theorem restrictedMetric_time_timelike (V : Set E4) (hV : IsOpen V) (hVG : V ⊆ good)
    {z : E4} (hz : z ∈ (restrictedMetric V hV hVG).U) :
    (restrictedMetric V hV hVG).g z (timeVector z) (timeVector z) < 0 :=
  Tube.metric_time_timelike collarWarp_contDiff collarWarp_pos Q_contDiff L_contDiff (hVG hz).1

theorem restrictedCarrier_nonempty (V : Set E4) (hV : IsOpen V) (hVG : V ⊆ good)
    (hVN : V.Nonempty) : Nonempty (OpenMetric.Carrier (restrictedMetric V hV hVG)) := by
  obtain ⟨z, hz⟩ := hVN
  exact ⟨⟨z, hz⟩⟩

noncomputable def restrictedSpacetime (V : Set E4) (hV : IsOpen V) (hVG : V ⊆ good)
    [Nonempty (OpenMetric.Carrier (restrictedMetric V hV hVG))] :
    LorentzSpacetime E4 (OpenMetric.Carrier (restrictedMetric V hV hVG)) :=
  OpenMetric.spacetime (restrictedMetric V hV hVG) timeVector
    (restrictedMetric_time_cont V hV hVG) (fun _ hz => restrictedMetric_time_timelike V hV hVG hz)

theorem restrictedSpacetime_c2_hpCausalGenericAntisym
    (V : Set E4) (hV : IsOpen V) (hVG : V ⊆ good)
    [Nonempty (OpenMetric.Carrier (restrictedMetric V hV hVG))] :
    (restrictedSpacetime V hV hVG).toC2.C2HPCausalGenericAntisym := by
  apply LorentzSpacetimeC2.c2_hpCausalGenericAntisym_of_ricci_neg _ Minkowski.finrank_E4
  intro x v hv
  have hx : (x : E4) ∈ good := hVG x.property
  change metric.ricci (x : E4) v v < 0
  exact hx.2 v hv.1 hv.2.1

theorem restrictedSpacetime_c2_causalGeneric
    (V : Set E4) (hV : IsOpen V) (hVG : V ⊆ good)
    [Nonempty (OpenMetric.Carrier (restrictedMetric V hV hVG))] :
    (restrictedSpacetime V hV hVG).toC2.C2CausalGeneric :=
  ((restrictedSpacetime V hV hVG).toC2.c2_hpCausalGenericAntisym_iff).mp
    (restrictedSpacetime_c2_hpCausalGenericAntisym V hV hVG)

instance negativeRegionCarrierNonempty :
    Nonempty (OpenMetric.Carrier (restrictedMetric good isOpen_good subset_rfl)) :=
  restrictedCarrier_nonempty good isOpen_good subset_rfl good_nonempty

/-- A concrete intermediate domain; this is not the final gated G2 instance. -/
noncomputable def negativeRegionSpacetime := restrictedSpacetime good isOpen_good subset_rfl

theorem negativeRegionSpacetime_c2_hpCausalGenericAntisym :
    negativeRegionSpacetime.toC2.C2HPCausalGenericAntisym :=
  restrictedSpacetime_c2_hpCausalGenericAntisym good isOpen_good subset_rfl

theorem negativeRegionSpacetime_c2_causalGeneric :
    negativeRegionSpacetime.toC2.C2CausalGeneric :=
  restrictedSpacetime_c2_causalGeneric good isOpen_good subset_rfl

end SingularityLab.Geometry.RadialWarp.ControlledTube
