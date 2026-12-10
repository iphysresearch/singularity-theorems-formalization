import SingularityLab.Geometry.RadialWarpGateGeometry
import SingularityLab.Geometry.C2Bridge
import SingularityLab.Geometry.C2SpacetimeBridge
import SingularityLab.Geometry.C2CausalSmoothBridge
import SingularityLab.Geometry.C2HPGenericAntisym
import SingularityLab.Geometry.ClassicalHP
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! Same actual smooth spacetime and carrier throughout: actual tensor/generic dictionaries and the old smooth compact-hypersurface predicate, constructed from the actual C-infinity raw sphere graphs. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
noncomputable section

namespace SingularityLab.Geometry
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric
variable (M : LorentzMetric E)

/-- The same actual metric and Riemann, with the frozen tensor-slot convention. -/
theorem toC2_tidalFormC2 (x T a b : E) :
    SG31Spec.tidalFormC2 M.toC2 x T a b = M.tidalForm x T a b := by
  simp only [SG31Spec.tidalFormC2, LorentzMetric.tidalForm, LorentzMetric.Rm,
    toC2_g, toC2_riem]

/-- Point tensor equality before any existential or geodesic quantifier transfer. -/
theorem toC2_genTensorC2 (x T a b c d : E) :
    SG31Spec.genTensorC2 M.toC2 x T a b c d = M.genTensor x T a b c d := by
  simp only [SG31Spec.genTensorC2, LorentzMetric.genTensor, toC2_g, toC2_tidalFormC2]

theorem toC2_isGenericVecC2_iff (x T : E) :
    SG31Spec.IsGenericVecC2 M.toC2 x T ↔ M.IsGenericVec x T := by
  simp only [SG31Spec.IsGenericVecC2, LorentzMetric.IsGenericVec, toC2_genTensorC2]

end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E = 4)]

namespace LorentzSpacetime
variable (S : LorentzSpacetime E X)

/-- SAME preferred chart, same tangent vector and same actual chart metric. -/
theorem toC2_isGenericAtC2_iff (x : X) (v : E) :
    SG31Spec.IsGenericAtC2 S.toC2 x v ↔ S.IsGenericAt x v := by
  change SG31Spec.IsGenericVecC2 (S.met x).toC2 (chartAt E x x) v ↔
    (S.met x).IsGenericVec (chartAt E x x) v
  exact (S.met x).toC2_isGenericVecC2_iff _ _

theorem toC2_ccone_iff (x : X) (v : E) :
    S.toC2.C2ConeAt x v ↔ S.CCone x v := Iff.rfl

/-- ALL actual maximal causal G/D, with no complete-domain assumption or re-selection. -/
theorem toC2_causalGeneric_iff : S.toC2.C2CausalGeneric ↔ S.CausalGeneric := by
  constructor
  · intro h G D hG hcone
    have hG2 : S.toC2.IsMaximalSpacetimeGeodesic G D :=
      (S.toC2_isMaximal_iff G D).mpr hG
    have hcone2 : ∀ t ∈ D, S.toC2.C2ConeAt (G t) (vel (E := E) G t) :=
      fun t ht => (S.toC2_ccone_iff (G t) (vel G t)).mpr (hcone t ht)
    obtain ⟨t, ht, hg⟩ := h G D hG2 hcone2
    exact ⟨t, ht, (S.toC2_isGenericAtC2_iff (G t) (vel G t)).mp hg⟩
  · intro h G D hG hcone
    have hG1 : S.IsMaximalSpacetimeGeodesic G D :=
      (S.toC2_isMaximal_iff G D).mp hG
    have hcone1 : ∀ t ∈ D, S.CCone (G t) (vel (E := E) G t) :=
      fun t ht => (S.toC2_ccone_iff (G t) (vel G t)).mp (hcone t ht)
    obtain ⟨t, ht, hg⟩ := h G D hG1 hcone1
    exact ⟨t, ht, (S.toC2_isGenericAtC2_iff (G t) (vel G t)).mpr hg⟩

/-- Actual normalized HP antisymmetry is first related to the same point tensor. -/
theorem toC2_hpCausalGenericAntisym_iff_smooth :
    S.toC2.C2HPCausalGenericAntisym ↔ S.CausalGeneric :=
  (S.toC2.c2_hpCausalGenericAntisym_iff).trans (S.toC2_causalGeneric_iff)

end LorentzSpacetime
end SingularityLab.Geometry

namespace SingularityLab.Geometry.RadialWarp.ControlledTube.RestrictedSlice
open Set Metric Filter Topology SphereChart
open Minkowski (E4 ev)

/-- Actual continuous-linear equivalence from L2 parameters to the existing Pi parameters.
This is not an assertion that their two norms are equal. -/
def l2Coordinates : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] E3 :=
  EuclideanSpace.equiv (Fin 3) ℝ

def smoothParameterDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  l2Coordinates ⁻¹' D

def smoothGraphCoordinates (j : Fin 4) (q : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : E4 := rawGraph j q (l2Coordinates y)

theorem smoothParameterDomain_isOpen : IsOpen smoothParameterDomain :=
  D_isOpen.preimage l2Coordinates.continuous

/-- Actual C-infinity regularity comes from rawGraph, not from a C2 data field. -/
theorem smoothGraphCoordinates_contDiffOn (j : Fin 4) (q : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (smoothGraphCoordinates j q) smoothParameterDomain :=
  (rawGraph_contDiffOn j q).comp l2Coordinates.contDiff.contDiffOn (fun _ hy => hy)

/-- The derivative is transformed by the actual CL equivalence. -/
theorem smoothGraphCoordinates_fderiv (j : Fin 4) (q : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (smoothGraphCoordinates j q) y =
      (fderiv ℝ (rawGraph j q) (l2Coordinates y)).comp
        (l2Coordinates : EuclideanSpace ℝ (Fin 3) →L[ℝ] E3) := by
  have heq : smoothGraphCoordinates j q = rawGraph j q ∘ l2Coordinates := rfl
  rw [heq]
  exact l2Coordinates.comp_right_fderiv (f := rawGraph j q) (x := y)

/-- The actual derivative is nonzero and radial-time orthogonal, hence truly spacelike. -/
theorem smoothGraphCoordinates_spacelike (j : Fin 4) (q : ℝ) (hq : q^2 = 1)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ smoothParameterDomain)
    (w : EuclideanSpace ℝ (Fin 3)) (hw : w ≠ 0) :
    0 < metric.g (smoothGraphCoordinates j q y)
      (fderiv ℝ (smoothGraphCoordinates j q) y w)
      (fderiv ℝ (smoothGraphCoordinates j q) y w) := by
  have hyD : l2Coordinates y ∈ D := hy
  have hLw : l2Coordinates w ≠ 0 := by
    intro h
    apply hw
    apply l2Coordinates.injective
    simpa only [map_zero] using h
  have hnonzero : fderiv ℝ (rawGraph j q) (l2Coordinates y) (l2Coordinates w) ≠ 0 := by
    intro h
    apply hLw
    apply rawGraph_fderiv_injective j q hyD
    simpa only [map_zero] using h
  simp only [smoothGraphCoordinates_fderiv, ContinuousLinearMap.comp_apply]
  change 0 < metric.g (rawGraph j q (l2Coordinates y))
    (fderiv ℝ (rawGraph j q) (l2Coordinates y) (l2Coordinates w))
    (fderiv ℝ (rawGraph j q) (l2Coordinates y) (l2Coordinates w))
  exact Tube.metricField_pos_of_radialU_zero collarWarp collarWarp_pos Q L
    (rawGraph_mem_domain j hq (l2Coordinates y)) hnonzero
    (rawGraph_radialU_fderiv_eq_zero j hq hyD (l2Coordinates w))

variable (V : Set E4) (hV : IsOpen V) (hVG : V ⊆ good)
variable (hSlice : unitSliceCoords ⊆ V)
variable [Nonempty (OpenMetric.Carrier (restrictedMetric V hV hVG))]

include hV hVG hSlice in
/-- Target membership is needed only on the open parameter domain. -/
theorem smoothGraphCoordinates_mem_V (j : Fin 4) (q : ℝ) (hq : q^2 = 1)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ smoothParameterDomain) :
    smoothGraphCoordinates j q y ∈ V :=
  hSlice (rawGraph_hemisphere j hq hy).1

/-- True inclusion-chart inverse, used only at legal target points. -/
theorem smoothChart_symm_coordinates {z : E4} (hz : z ∈ V) :
    ((OpenMetric.chart (restrictedMetric V hV hVG)).symm z : E4) = z := by
  change (OpenMetric.chart (restrictedMetric V hV hVG))
    ((OpenMetric.chart (restrictedMetric V hV hVG)).symm z) = z
  apply (OpenMetric.chart (restrictedMetric V hV hVG)).right_inv
  rwa [OpenMetric.chart_target]

/-- Old smooth SpacelikePatch on the SAME restricted carrier and SAME complete unit slice. -/
def smoothSpacelikePatch (j : Fin 4) (q : ℝ) (hq : q^2 = 1) :
    (restrictedSpacetime V hV hVG).SpacelikePatch (unitSlice V hV hVG)
      (EuclideanSpace ℝ (Fin 3)) where
  e := OpenMetric.chart (restrictedMetric V hV hVG)
  he := OpenMetric.chart_mem_atlas (restrictedMetric V hV hVG)
  V := smoothParameterDomain
  isOpen_V := smoothParameterDomain_isOpen
  φ := smoothGraphCoordinates j q
  smooth := smoothGraphCoordinates_contDiffOn j q
  mem_target := by
    intro y hy
    rw [OpenMetric.chart_target]
    exact smoothGraphCoordinates_mem_V V hV hVG hSlice j q hq hy
  spacelike := by
    intro y hy w hw
    change 0 < metric.g (smoothGraphCoordinates j q y)
      (fderiv ℝ (smoothGraphCoordinates j q) y w)
      (fderiv ℝ (smoothGraphCoordinates j q) y w)
    exact smoothGraphCoordinates_spacelike j q hq hy w hw
  U := graphHemisphere V hV hVG j q
  isOpen_U := graphHemisphere_isOpen V hV hVG j q
  image := by
    ext x
    constructor
    · intro hx
      have hi := hemisphere_inverse j hq
        (show radiusSquare (x : E4) = 1 from hx.1)
        (show 0 < q * (x : E4) j from hx.2)
      let y := l2Coordinates.symm (freeProjection j (x : E4))
      have hy : y ∈ smoothParameterDomain := by
        change l2Coordinates y ∈ D
        simpa only [y, ContinuousLinearEquiv.apply_symm_apply] using hi.1
      have hφ : smoothGraphCoordinates j q y = (x : E4) := by
        change rawGraph j q (l2Coordinates (l2Coordinates.symm (freeProjection j (x : E4)))) = _
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact hi.2
      refine ⟨(x : E4), ⟨y, hy, hφ⟩, ?_⟩
      apply Subtype.ext
      exact smoothChart_symm_coordinates V hV hVG x.property
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hval := smoothChart_symm_coordinates V hV hVG
        (smoothGraphCoordinates_mem_V V hV hVG hSlice j q hq hy)
      change radiusSquare
          ((OpenMetric.chart (restrictedMetric V hV hVG)).symm
            (smoothGraphCoordinates j q y) : E4) = 1 ∧
        0 < q * ((OpenMetric.chart (restrictedMetric V hV hVG)).symm
          (smoothGraphCoordinates j q y) : E4) j
      simp only [hval]
      exact rawGraph_hemisphere j hq hy
  ψ := fun z => l2Coordinates.symm (freeProjection j z)
  cont_ψ := (l2Coordinates.symm.continuous.comp
    (freeProjection_contDiff j).continuous).continuousOn
  left_inv := by
    intro y _
    change l2Coordinates.symm (freeProjection j (rawGraph j q (l2Coordinates y))) = y
    simpa only [freeProjection_rawGraph] using l2Coordinates.symm_apply_apply y

include hSlice in
/-- Cover every point of the whole S3, including the entire W=0 circle. -/
theorem unitSlice_smooth_isCompactSpacelikeHypersurface :
    (restrictedSpacetime V hV hVG).IsCompactSpacelikeHypersurface (unitSlice V hV hVG) := by
  refine ⟨unitSlice_nonempty V hV hVG hSlice, unitSlice_isCompact V hV hVG hSlice, ?_⟩
  intro x hx
  have hj : ∃ j : Fin 4, (x : E4) j ≠ 0 := by
    classical
    by_contra hh
    push_neg at hh
    have hz : radiusSquare (x : E4) = 0 := by simp [radiusSquare, hh]
    have hr : radiusSquare (x : E4) = 1 := hx
    linarith
  obtain ⟨j, hj⟩ := hj
  let q : ℝ := if 0 < (x : E4) j then 1 else -1
  have hq : q^2 = 1 := by dsimp [q]; split <;> norm_num
  have hsign : 0 < q * (x : E4) j := by
    by_cases hpj : 0 < (x : E4) j
    · simpa only [q, if_pos hpj, one_mul] using hpj
    · have hn : (x : E4) j < 0 := lt_of_le_of_ne (le_of_not_gt hpj) hj
      simpa only [q, if_neg hpj, neg_one_mul] using neg_pos.mpr hn
  refine ⟨smoothSpacelikePatch V hV hVG hSlice j q hq, ?_⟩
  change 0 < q * (x : E4) j
  exact hsign

end SingularityLab.Geometry.RadialWarp.ControlledTube.RestrictedSlice

namespace SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
open Set

attribute [local instance] gateCarrier_nonempty

/-- Install the exact factory carrier instance from the actual proved anchor. -/
private theorem smoothH_actualRestrictedGateNonempty (ε : ℝ) :
    Nonempty (OpenMetric.Carrier (restrictedMetric (carrierSet ε)
      (isOpen_carrierSet ε) (carrierSet_subset_good ε))) :=
  restrictedCarrier_nonempty (carrierSet ε) (isOpen_carrierSet ε)
    (carrierSet_subset_good ε) (carrierSet_nonempty ε)
attribute [local instance] smoothH_actualRestrictedGateNonempty

/-- Actual smooth chronology on the same S, through the already proved dictionary. -/
theorem gateSpacetime_smoothChronological (ε : ℝ) : (gateSpacetime ε).IsChronological :=
  ((gateSpacetime ε).toC2_isChronological_iff).mp (gateSpacetime_chronological ε)

/-- Original smooth ALL-maximal genericity, with no changed metric, carrier or G/D. -/
theorem gateSpacetime_smoothCausalGeneric (ε : ℝ) : (gateSpacetime ε).CausalGeneric :=
  ((gateSpacetime ε).toC2_hpCausalGenericAntisym_iff_smooth).mp (gateSpacetime_HPGeneric ε)

/-- The old smooth compact-hypersurface predicate, not merely a C2 embedded object. -/
theorem gateSpacetime_smoothCompactHypersurface (ε : ℝ) :
    (gateSpacetime ε).IsCompactSpacelikeHypersurface
      (RestrictedSlice.unitSlice (carrierSet ε) (isOpen_carrierSet ε)
        (carrierSet_subset_good ε)) :=
  RestrictedSlice.unitSlice_smooth_isCompactSpacelikeHypersurface
    (carrierSet ε) (isOpen_carrierSet ε) (carrierSet_subset_good ε)
    (slice_subset_carrierSet ε)

theorem gateSpacetime_smoothHPTrapping (ε : ℝ) : (gateSpacetime ε).HPTrappingCondition :=
  Or.inr (Or.inr ⟨RestrictedSlice.unitSlice (carrierSet ε) (isOpen_carrierSet ε)
    (carrierSet_subset_good ε), gateSpacetime_smoothCompactHypersurface ε⟩)

/-- Same actual smooth HFixed, for every real gate radius, with no extra hypothesis. -/
theorem gateSpacetime_HFixed (ε : ℝ) : P07PlusSpec.HFixed (gateSpacetime ε) :=
  ⟨gateSpacetime_smoothChronological ε, gateSpacetime_smoothCausalGeneric ε,
    gateSpacetime_smoothHPTrapping ε⟩

end SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
