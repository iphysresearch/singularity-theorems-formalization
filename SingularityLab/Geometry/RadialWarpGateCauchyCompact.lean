-- Promoted D2 production candidate; actual validation is recorded in scoped receipts.
import SingularityLab.Geometry.RadialWarpGateCauchyOpenProjection
import SingularityLab.Geometry.C2Q3Spec
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Connected.Clopen

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.G2RawOrbit
open Set Filter Topology ContinuousLinearMap G2CauchyPolar
open Minkowski (E4)
attribute [local instance] ControlledTube.Gate.gateCarrier_nonempty

/-- The SAME actual compact full S³ used by G2Strict.initial. -/
def unitCarrier : Set Carrier := (ControlledTube.Gate.gateEmbeddedUnitSlice G2Strict.radius).carrier

theorem unitCarrier_compact : IsCompact unitCarrier :=
  (ControlledTube.Gate.gateEmbeddedUnitSlice G2Strict.radius).compact
theorem unitCarrier_nonempty : unitCarrier.Nonempty :=
  (ControlledTube.Gate.gateEmbeddedUnitSlice G2Strict.radius).nonempty
theorem unitCarrier_radius (z : unitCarrier) : radiusSquare ((z:Carrier):E4)=1 := z.property

theorem unitCarrier_cosmicTime (z : unitCarrier) : cosmicTime ((z:Carrier):E4)=0 := by
  simp only [cosmicTime,unitCarrier_radius z,Real.log_one,zero_div]

private theorem carrier_raw_domain (x : Carrier) : (x:E4)∈RadialWarp.domain :=
  (ControlledTube.Gate.carrierSet_subset_good G2Strict.radius x.property).1

noncomputable def normalizePoint (x : Carrier) : Carrier :=
  ⟨normalize (x:E4),ControlledTube.Gate.slice_subset_carrierSet G2Strict.radius
    (normalize_radius (carrier_raw_domain x))⟩

noncomputable def normalizeI (x : Carrier) : unitCarrier :=
  ⟨normalizePoint x,normalize_radius (carrier_raw_domain x)⟩

theorem continuous_normalizeI : Continuous normalizeI := by
  have hraw : Continuous (fun x : Carrier => normalize (x:E4)) :=
    (Real.continuous_exp.comp continuous_cosmicTime.neg).smul continuous_subtype_val
  have hp : Continuous normalizePoint := hraw.subtype_mk _
  exact hp.subtype_mk _

theorem normalizeI_of_mem (z : unitCarrier) : normalizeI (z:Carrier)=z := by
  apply Subtype.ext
  apply Subtype.ext
  exact G2CauchyPolar.normalize_of_unit ⟨z.val.val,unitCarrier_radius z⟩

theorem curve_to_normalize (x : Carrier) (ht : -cosmicTime (x:E4)∈dom x) :
    curve x (-cosmicTime (x:E4))=normalizePoint x := by
  apply Subtype.ext
  exact curve_val x ht

variable (Sigma : Set Carrier)
variable (hSigma : G2Strict.spacetime.CauchyForInextendibleTimelike Sigma)

noncomputable def unitProjection (z : unitCarrier) : Sigma := projection Sigma hSigma (z:Carrier)

theorem continuous_unitProjection : Continuous (unitProjection Sigma hSigma) :=
  (continuous_projection Sigma hSigma).comp continuous_subtype_val

theorem normalize_projection_unit (z : unitCarrier) :
    normalizeI (unitProjection Sigma hSigma z:Carrier)=z := by
  apply Subtype.ext
  apply Subtype.ext
  change normalize ((projection Sigma hSigma (z:Carrier):Carrier):E4)=((z:Carrier):E4)
  rw [projection_raw Sigma hSigma,normalize_exp_smul (carrier_raw_domain (z:Carrier))]
  exact G2CauchyPolar.normalize_of_unit ⟨z.val.val,unitCarrier_radius z⟩

theorem unitProjection_injective : Function.Injective (unitProjection Sigma hSigma) :=
  (show Function.LeftInverse (fun s : Sigma => normalizeI (s:Carrier))
      (unitProjection Sigma hSigma) from normalize_projection_unit Sigma hSigma).injective

/-- Build an ACTUAL ambient open tube for every relatively open W in the
whole S³. Reaching normalized time 0 is a proved open partial-domain condition. -/
theorem unitProjection_isOpenMap : IsOpenMap (unitProjection Sigma hSigma) := by
  intro W hW
  let O : Set Carrier := normalizeI ⁻¹' W ∩
    (fun x : Carrier => (-cosmicTime (x:E4),x)) ⁻¹' partialDomain
  have hO : IsOpen O :=
    (hW.preimage continuous_normalizeI).inter
      (partialDomain_isOpen.preimage (continuous_cosmicTime.neg.prodMk continuous_id))
  have hWO : ∀ z : unitCarrier,z∈W → (z:Carrier)∈O := by
    intro z hz
    constructor
    · change normalizeI z.val∈W
      rw [normalizeI_of_mem]
      exact hz
    · change -cosmicTime ((z:Carrier):E4)∈dom (z:Carrier)
      rw [unitCarrier_cosmicTime,neg_zero]
      exact zero_mem_dom _
  have heq : unitProjection Sigma hSigma '' W=projection Sigma hSigma '' O := by
    ext s
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(z:Carrier),hWO z hz,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨normalizeI x,hx.1,?_⟩
      have hp := projection_shift Sigma hSigma x hx.2
      rw [curve_to_normalize x hx.2] at hp
      exact hp
  rw [heq]
  exact projection_isOpenMap Sigma hSigma O hO

theorem unitProjection_isOpenEmbedding : IsOpenEmbedding (unitProjection Sigma hSigma) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_unitProjection Sigma hSigma)
    (unitProjection_injective Sigma hSigma) (unitProjection_isOpenMap Sigma hSigma)

/-- Requested local-homeomorphism conclusion, proved from actual partial flow,
normalization and standard Cauchy uniqueness; never an externally supplied field. -/
theorem unitProjection_isLocalHomeomorph : IsLocalHomeomorph (unitProjection Sigma hSigma) :=
  (unitProjection_isOpenEmbedding Sigma hSigma).isLocalHomeomorph

include hSigma in
theorem standardCauchy_isCompact : IsCompact Sigma := by
  letI : ConnectedSpace Sigma := connected_standardCauchy Sigma hSigma
  letI : CompactSpace unitCarrier := isCompact_iff_compactSpace.mp unitCarrier_compact
  letI : Nonempty unitCarrier := ⟨⟨unitCarrier_nonempty.choose,unitCarrier_nonempty.choose_spec⟩⟩
  have hc : IsCompact (range (unitProjection Sigma hSigma)) :=
    isCompact_range (continuous_unitProjection Sigma hSigma)
  have ho : IsOpen (range (unitProjection Sigma hSigma)) := by
    simpa only [image_univ] using unitProjection_isOpenMap Sigma hSigma univ isOpen_univ
  have hfull : range (unitProjection Sigma hSigma)=univ :=
    (show IsClopen (range (unitProjection Sigma hSigma)) from ⟨hc.isClosed,ho⟩).eq_univ (range_nonempty _)
  have hcuniv : IsCompact (univ : Set Sigma) := by simpa only [hfull] using hc
  letI : CompactSpace Sigma := isCompact_univ_iff.mp hcuniv
  exact isCompact_iff_compactSpace.mpr inferInstance

end SingularityLab.Geometry.RadialWarp.G2RawOrbit

namespace SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure
open Set
attribute [local instance] ControlledTube.Gate.gateCarrier_nonempty

/-- The actual same-G2 necessary input fails. No global achronality or Cauchy
property of the compact initial I was assumed. No GH is added to the HP theorem. -/
theorem not_noncompact_standardTimelikeCauchy :
    ¬ ∃ Sigma : Set Carrier,spacetime.CauchyForInextendibleTimelike Sigma ∧ ¬ IsCompact Sigma := by
  rintro ⟨Sigma,hC,hNC⟩
  exact hNC (G2RawOrbit.standardCauchy_isCompact Sigma hC)

theorem not_noncompact_standardCausalCauchy :
    ¬ ∃ Sigma : Set Carrier,spacetime.CauchyForInextendibleCausal Sigma ∧ ¬ IsCompact Sigma := by
  rintro ⟨Sigma,hC,hNC⟩
  exact hNC (G2RawOrbit.standardCauchy_isCompact Sigma
    (spacetime.cauchyForInextendibleCausal_timelike hC))

/-- GH occurs only as part of the literature's refuted conjunction. Its truth
or falsehood is not inferred, and it is not added to any production HP input. -/
theorem not_GH_noncompact_standardCauchy :
    ¬ ∃ Sigma : Set Carrier,spacetime.toC2.C2GlobalHyperbolic ∧
      spacetime.CauchyForInextendibleTimelike Sigma ∧ ¬ IsCompact Sigma := by
  rintro ⟨Sigma,_hGH,hC,hNC⟩
  exact hNC (G2RawOrbit.standardCauchy_isCompact Sigma hC)

end SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure
