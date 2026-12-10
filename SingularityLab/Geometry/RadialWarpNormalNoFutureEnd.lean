-- Production candidate promoted from the sealed D2 notes; verification status is in scoped receipts.
import SingularityLab.Geometry.RadialWarpFutureNormal
import Mathlib.Order.Filter.AtTopBot.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry
open Set Filter Topology

/-- Retain the actual D. Containing the whole nonnegative halfline makes its
ordered subtype inclusion cofinal; no equality D=univ is asserted. -/
theorem subtype_val_tendsto_atTop_of_future_halfline {D : Set ℝ}
    (hD : ∀ t : ℝ,0≤t → t∈D) :
    Tendsto (Subtype.val : D → ℝ) atTop atTop := by
  letI : Nonempty D := ⟨⟨0,hD 0 le_rfl⟩⟩
  apply tendsto_atTop_atTop.mpr
  intro b
  let z : D := ⟨max b 0,hD (max b 0) (le_max_right _ _)⟩
  refine ⟨z,?_⟩
  intro t hzt
  exact (le_max_left b 0).trans hzt

namespace RadialWarp.ControlledTube.Gate
open ContinuousLinearMap
open Minkowski (E4)
attribute [local instance] gateCarrier_nonempty

theorem normalEndpoint_cosmicTime_continuous (ε : ℝ) :
    Continuous (fun x : GateCarrier ε => cosmicTime (x:E4)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hx : (x:E4)∈RadialWarp.domain := (carrierSet_subset_good ε x.property).1
  exact (cosmicTime_contDiffOn.contDiffAt
    (RadialWarp.isOpen_domain.mem_nhds hx)).continuousAt.comp
      continuous_subtype_val.continuousAt

/-- CT(Gt)=t only on the future halfline suffices for the actual full D tail.
The conclusion is absence of a point of the actual SAME carrier as endpoint. -/
theorem noFutureCarrierEndpoint_of_futureClock (ε : ℝ)
    (G : ℝ → GateCarrier ε) (D : Set ℝ)
    (hD : ∀ t : ℝ,0≤t → t∈D)
    (hclock : ∀ t : ℝ,0≤t → cosmicTime (G t:E4)=t) :
    ¬ ∃ p : GateCarrier ε,Tendsto (fun t : D => G (t:ℝ)) atTop (𝓝 p) := by
  let zeroD : D := ⟨0,hD 0 le_rfl⟩
  letI : Nonempty D := ⟨zeroD⟩
  have hval : Tendsto (Subtype.val : D → ℝ) atTop atTop :=
    subtype_val_tendsto_atTop_of_future_halfline hD
  have heq : (Subtype.val : D → ℝ)=ᶠ[atTop]
      (fun t : D => cosmicTime (G (t:ℝ):E4)) := by
    filter_upwards [eventually_ge_atTop zeroD] with t ht
    exact (hclock (t:ℝ) ht).symm
  have hCTtop : Tendsto (fun t : D => cosmicTime (G (t:ℝ):E4)) atTop atTop :=
    hval.congr' heq
  rintro ⟨p,hp⟩
  have hCTfinite := (normalEndpoint_cosmicTime_continuous ε).continuousAt.tendsto.comp hp
  have hge : ∀ᶠ t : D in atTop,cosmicTime (p:E4)+1≤cosmicTime (G (t:ℝ):E4) :=
    hCTtop.eventually (eventually_ge_atTop (cosmicTime (p:E4)+1))
  have hlt : ∀ᶠ t : D in atTop,cosmicTime (G (t:ℝ):E4)<cosmicTime (p:E4)+1 :=
    hCTfinite.eventually (Iio_mem_nhds (by linarith : cosmicTime (p:E4)<cosmicTime (p:E4)+1))
  obtain ⟨t,htge,htlt⟩ := (hge.and hlt).exists
  linarith

/-- Direct adapter for ANY actual G/D extending the exact normal halfline.
No new maximal geodesic or domain is chosen by this theorem. -/
theorem positiveNormalHalf_noFutureEnd_of_same_extension
    (ε : ℝ) (hε : 0<ε) (G : ℝ → GateCarrier ε) (D : Set ℝ)
    (hsub : positiveNormalDomain⊆D)
    (heq : EqOn (positiveNormalHalf ε hε) G positiveNormalDomain) :
    ¬ ∃ p : GateCarrier ε,Tendsto (fun t : D => G (t:ℝ)) atTop (𝓝 p) := by
  have hI : ∀ t : ℝ,0≤t → t∈positiveNormalDomain := by
    intro t ht
    change -normalEta<t
    linarith [normalEta_pos]
  apply noFutureCarrierEndpoint_of_futureClock ε G D (fun t ht => hsub (hI t ht))
  intro t ht
  rw [← heq (hI t ht)]
  change cosmicTime (positiveNormalStored t)=t
  rw [positiveNormalStored_eq (hI t ht),positiveNormalRaw_cosmicTime]

/-- Preserve the already constructed actual maximal affine G/D and its
future-causal data, adding the literal no-future-carrier-endpoint statement. -/
theorem positiveNormalHalf_actual_maximal_noFutureEnd (ε : ℝ) (hε : 0<ε) :
    ∃ (G : ℝ → GateCarrier ε) (D : Set ℝ),
      (gateSpacetime ε).toC2.IsMaximalSpacetimeGeodesic G D ∧
      positiveNormalDomain⊆D ∧
      EqOn (positiveNormalHalf ε hε) G positiveNormalDomain ∧
      (∀ t : ℝ,0≤t → t∈D) ∧
      (∀ t∈D,(gateSpacetime ε).toC2.C2ConeAt (G t) (vel (E:=E4) G t)) ∧
      ¬ ∃ p : GateCarrier ε,Tendsto (fun t : D => G (t:ℝ)) atTop (𝓝 p) := by
  obtain ⟨G,D,hmax,hsub,heq,hfuture,hcausal⟩ := positiveNormalHalf_actual_maximal ε hε
  exact ⟨G,D,hmax,hsub,heq,hfuture,hcausal,
    positiveNormalHalf_noFutureEnd_of_same_extension ε hε G D hsub heq⟩

/-- The SAME G/D returned by the S-ray candidate can be consumed by
positiveNormalHalf_noFutureEnd_of_same_extension using its hsub/heq fields.
This wrapper fixes the original actual G2 radius and carrier. -/
theorem g2_positiveNormalHalf_actual_maximal_noFutureEnd :
    ∃ (G : ℝ → G2Strict.Carrier) (D : Set ℝ),
      G2Strict.spacetime.toC2.IsMaximalSpacetimeGeodesic G D ∧
      positiveNormalDomain⊆D ∧
      EqOn (positiveNormalHalf G2Strict.radius G2Strict.radius_pos) G positiveNormalDomain ∧
      (∀ t : ℝ,0≤t → t∈D) ∧
      (∀ t∈D,G2Strict.spacetime.toC2.C2ConeAt (G t) (vel (E:=E4) G t)) ∧
      ¬ ∃ p : G2Strict.Carrier,Tendsto (fun t : D => G (t:ℝ)) atTop (𝓝 p) :=
  positiveNormalHalf_actual_maximal_noFutureEnd G2Strict.radius G2Strict.radius_pos

end RadialWarp.ControlledTube.Gate
end SingularityLab.Geometry
