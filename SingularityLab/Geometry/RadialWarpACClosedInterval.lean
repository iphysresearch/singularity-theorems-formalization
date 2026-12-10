-- Production candidate promoted from the sealed D2 notes; verification status is in scoped receipts.
import SingularityLab.Geometry.RadialWarpACGateLength
import SingularityLab.Geometry.ACClosedIntervalExtension

set_option autoImplicit false
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
open Set Filter Topology MeasureTheory
open Minkowski (E4)

/-- An outside storage extension cannot change raw length on the actual
closed interval. Derivatives agree on its open interior, which is enough
for the actual integral; endpoint differentiability is not postulated. -/
theorem rawACLength_congr_closedInterval {z w : ℝ → E4} {a b : ℝ} (hab : a≤b)
    (heq : EqOn z w (Icc a b)) : rawACLength z a b=rawACLength w a b := by
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro t ht
  have hgerm : z=ᶠ[𝓝 t]w := Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht)
    (fun s hs => heq (Ioo_subset_Icc_self hs))
  simp only [rawACSpeed,hgerm.self_of_nhds,hgerm.deriv_eq]

/-- Almost-everywhere causal derivative conditions likewise do not depend
on how the same finite curve is stored outside its closed interval. -/
theorem rawDerivative_ae_congr_closedInterval {z w : ℝ → E4} {a b : ℝ}
    (heq : EqOn z w (Icc a b)) :
    ∀ᵐ t : ℝ,t∈Icc a b → z t=w t ∧ deriv z t=deriv w t := by
  filter_upwards [volume.ae_ne a,volume.ae_ne b] with t hta htb ht
  have hti : t∈Ioo a b := ⟨lt_of_le_of_ne ht.1 (Ne.symm hta),
    lt_of_le_of_ne ht.2 htb⟩
  have hgerm : z=ᶠ[𝓝 t]w := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hti)
    (fun s hs => heq (Ioo_subset_Icc_self hs))
  exact ⟨heq ht,hgerm.deriv_eq⟩

/-- Actual AC is also independent of the chosen outside extension,
directly from the epsilon-delta definition on the same closed interval. -/
theorem rawAC_congr_closedInterval {z w : ℝ → E4} {a b : ℝ} (hab : a≤b)
    (hz : AbsolutelyContinuousOnInterval z a b) (heq : EqOn z w (Icc a b)) :
    AbsolutelyContinuousOnInterval w a b := by
  rw [absolutelyContinuousOnInterval_iff] at hz ⊢
  intro ε hε
  obtain ⟨δ,hδ,hδz⟩ := hz ε hε
  refine ⟨δ,hδ,?_⟩
  intro E hE hsum
  have hsumEq :
      (∑ i∈Finset.range E.1,dist (w (E.2 i).1) (w (E.2 i).2))=
        ∑ i∈Finset.range E.1,dist (z (E.2 i).1) (z (E.2 i).2) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hiL : (E.2 i).1∈Icc a b := by
      simpa only [uIcc_of_le hab] using (hE.1 i hi).1
    have hiR : (E.2 i).2∈Icc a b := by
      simpa only [uIcc_of_le hab] using (hE.1 i hi).2
    rw [← heq hiL,← heq hiR]
  rw [hsumEq]
  exact hδz E hE hsum

/-- Intrinsic finite interval curves use the actual clamped extension.
The preceding theorems prove its AC/length/causal-derivative independence
from ANY other extension of the same finite curve. -/
def ClosedCurveAC {a b : ℝ} (hab : a≤b) (z : Icc a b → E4) : Prop :=
  AbsolutelyContinuousOnInterval (IccExtend hab z) a b

theorem closedCurveLocLip_AC {a b : ℝ} (hab : a≤b) (z : Icc a b → E4)
    (hz : LocallyLipschitz z) : ClosedCurveAC hab z :=
  ACChartBridge.iccExtend_absolutelyContinuous_of_locallyLipschitz hab z hz

/-- The robust length bound for a curve ACTUALLY given only on [a,b].
Its causal derivative is computed in the canonical extension; it agrees
with every other chosen extension a.e. by the theorem above. -/
theorem closedInterval_AC_length_bound
    (ε : ℝ) {a b : ℝ} (hab : a≤b) (z : Icc a b → E4)
    (hz : ClosedCurveAC hab z)
    (hgate : ∀ t : Icc a b,z t∈carrierSet ε)
    (hcausal : ∀ᵐ t : ℝ,t∈Icc a b →
      RawFutureCausalOrZero ((IccExtend hab z) t) (deriv (IccExtend hab z) t)) :
    IntervalIntegrable (rawACSpeed (IccExtend hab z)) volume a b ∧
      rawACLength (IccExtend hab z) a b≤
        cosmicTime (z ⟨b,⟨hab,le_rfl⟩⟩)-cosmicTime (z ⟨a,⟨le_rfl,hab⟩⟩) := by
  have himage : ∀ t∈Icc a b,IccExtend hab z t∈carrierSet ε := by
    intro t ht
    rw [IccExtend_of_mem hab z ht]
    exact hgate ⟨t,ht⟩
  have h := rawAC_length_le_cosmicTime ε hab hz himage hcausal
  simpa only [IccExtend_of_mem hab z ⟨hab,le_rfl⟩,
    IccExtend_of_mem hab z ⟨le_rfl,hab⟩] using h

theorem closedInterval_locLip_length_bound
    (ε : ℝ) {a b : ℝ} (hab : a≤b) (z : Icc a b → E4)
    (hz : LocallyLipschitz z)
    (hgate : ∀ t : Icc a b,z t∈carrierSet ε)
    (hcausal : ∀ᵐ t : ℝ,t∈Icc a b →
      RawFutureCausalOrZero ((IccExtend hab z) t) (deriv (IccExtend hab z) t)) :
    IntervalIntegrable (rawACSpeed (IccExtend hab z)) volume a b ∧
      rawACLength (IccExtend hab z) a b≤
        cosmicTime (z ⟨b,⟨hab,le_rfl⟩⟩)-cosmicTime (z ⟨a,⟨le_rfl,hab⟩⟩) :=
  closedInterval_AC_length_bound ε hab z (closedCurveLocLip_AC hab z hz) hgate hcausal

end SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
