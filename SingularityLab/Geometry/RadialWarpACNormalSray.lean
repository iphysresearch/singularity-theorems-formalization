-- Production candidate promoted from the sealed D2 notes; verification status is in scoped receipts.
import SingularityLab.Geometry.RadialWarpACGateLength
import SingularityLab.Geometry.RadialWarpNormalNoFutureEnd

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
open Set Filter Topology MeasureTheory
open Minkowski (E4)
attribute [local instance] gateCarrier_nonempty

/-- Full fixed-length raw coordinate connections. Only regularity P is a
parameter. Metric, carrier membership, causal derivative, endpoint and
actual integral are written explicitly; there is no conclusion field. -/
def RawCoordinateCausLen (P : (ℝ → E4) → ℝ → ℝ → Prop)
    (ε : ℝ) (x y : GateCarrier ε) (l : ℝ) : Prop := 
  (x = y ∧ l = 0) ∨ ∃ (z : ℝ → E4) (a b : ℝ),
    a ≤ b ∧ P z a b ∧ (∀ t ∈ Icc a b,z t ∈ carrierSet ε) ∧
      (∀ᵐ t : ℝ,t ∈ Icc a b → RawFutureCausalOrZero (z t) (deriv z t)) ∧
      z a = (x:E4) ∧ z b = (y:E4) ∧ rawACLength z a b = l

abbrev RawACCausLen :=  RawCoordinateCausLen AbsolutelyContinuousOnInterval

abbrev RawLocLipCausLen :=  RawCoordinateCausLen
  (fun z a b  => LocallyLipschitzOn (Icc a b) z)

theorem rawLocLipCausLen_to_rawACCausLen (ε : ℝ) {x y : GateCarrier ε} {l : ℝ}
    (h : RawLocLipCausLen ε x y l) : RawACCausLen ε x y l :=  by
  rcases h with hzero | ⟨z,a,b,hab,hz,hgate,hcone,ha,hb,hlen⟩
  · exact Or.inl hzero
  · exact Or.inr ⟨z,a,b,hab,
      ACChartBridge.locallyLipschitzOn_absolutelyContinuous
        (by simpa only [uIcc_of_le hab] using hz),hgate,hcone,ha,hb,hlen⟩

/-- Every AC causal-or-zero connection from ANY point of the same whole
S3 to the future normal endpoint has length at most its affine parameter. -/
theorem rawACCausLen_wholeSlice_bound (ε : ℝ) (hε : 0<ε) {s : ℝ} (hs : 0 ≤ s)
    {x : GateCarrier ε} (hx : x ∈ (gateEmbeddedUnitSlice ε).carrier) {l : ℝ}
    (h : RawACCausLen ε x (positiveNormalHalf ε hε s) l) : l ≤ s :=  by
  rcases h with ⟨_,rfl⟩ | ⟨z,a,b,hab,hz,hgate,hcone,ha,hb,hlen⟩
  · exact hs
  · have hxclock : cosmicTime (x:E4) = 0 :=  by
      change radiusSquare (x:E4) = 1 at hx
      simp [cosmicTime,hx]
    have hsI : s ∈ positiveNormalDomain :=  by
      change -normalEta<s
      linarith [normalEta_pos]
    have hbound :=  (rawAC_length_le_cosmicTime ε hab hz hgate hcone).2
    rw [ha,hb,hxclock,positiveNormalHalf_clock ε hε hsI,sub_zero,hlen] at hbound
    exact hbound

theorem rawLocLipCausLen_wholeSlice_bound (ε : ℝ) (hε : 0<ε) {s : ℝ} (hs : 0 ≤ s)
    {x : GateCarrier ε} (hx : x ∈ (gateEmbeddedUnitSlice ε).carrier) {l : ℝ}
    (h : RawLocLipCausLen ε x (positiveNormalHalf ε hε s) l) : l ≤ s := 
  rawACCausLen_wholeSlice_bound ε hε hs hx (rawLocLipCausLen_to_rawACCausLen ε h)

theorem positiveNormalRaw_contDiff_one : ContDiff ℝ 1 positiveNormalRaw :=  by
  change ContDiff ℝ 1 (fun s : ℝ  => Real.exp s • nullUnitPoint positiveNormalAngle)
  fun_prop

theorem positiveNormalRaw_ac (a b : ℝ) :
    AbsolutelyContinuousOnInterval positiveNormalRaw a b := 
  positiveNormalRaw_contDiff_one.contDiffOn.absolutelyContinuousOnInterval

theorem positiveNormalRaw_locLip (a b : ℝ) :
    LocallyLipschitzOn (Icc a b) positiveNormalRaw :=  by
  intro t ht
  obtain ⟨K,U,hU,hLip⟩ :=  positiveNormalRaw_contDiff_one.contDiffAt.exists_lipschitzOnWith (x:= t)
  exact ⟨K,U,mem_nhdsWithin_of_mem_nhds hU,hLip⟩

theorem positiveNormalRaw_actual_unit (t : ℝ) :
    metric.g (positiveNormalRaw t) (positiveNormalRaw t) (positiveNormalRaw t)  =  -1 :=  by
  rw [(positiveNormalRaw_firstJet t).1]
  exact g_time_time collarWarp _ (positiveNormalRaw_mem_domain t)

theorem positiveNormalRaw_rawFutureCausal (t : ℝ) :
    RawFutureCausalOrZero (positiveNormalRaw t) (deriv positiveNormalRaw t) :=  by
  rw [(positiveNormalRaw_hasDerivAt t).deriv]
  have hunit :=  positiveNormalRaw_actual_unit t
  have hne : positiveNormalRaw t≠0 :=  by
    intro hzero
    rw [hzero] at hunit
    simpa using hunit
  refine Or.inr ⟨hne,by linarith,?_⟩
  change metric.g (positiveNormalRaw t) (positiveNormalRaw t) (positiveNormalRaw t)<0
  linarith

theorem positiveNormalRaw_gate_future (ε : ℝ) (hε : 0<ε) {t : ℝ} (ht : 0 ≤ t) :
    positiveNormalRaw t ∈ carrierSet ε :=  by
  have htI : t ∈ positiveNormalDomain :=  by
    change -normalEta<t
    linarith [normalEta_pos]
  have h :=  positiveNormalStored_mem_carrierSet hε t
  rwa [positiveNormalStored_eq htI] at h

theorem positiveNormalRaw_rawACLength {s : ℝ} (hs : 0 ≤ s) :
    rawACLength positiveNormalRaw 0 s = s :=  by
  have hspeed : EqOn (rawACSpeed positiveNormalRaw) (fun _  => (1:ℝ)) (uIcc 0 s) :=  by
    intro t ht
    unfold rawACSpeed
    rw [(positiveNormalRaw_hasDerivAt t).deriv,positiveNormalRaw_actual_unit]
    norm_num
  unfold rawACLength
  rw [intervalIntegral.integral_congr hspeed]
  simp

/-- The supremum lower-bound witness is an ACTUAL exponential normal
curve with the actual integral, not an abstract supplied length field. -/
theorem positiveNormalRaw_coordinateCausLen
    (P : (ℝ → E4) → ℝ → ℝ → Prop) (ε : ℝ) (hε : 0<ε) {s : ℝ} (hs : 0 ≤ s)
    (hP : P positiveNormalRaw 0 s) :
    RawCoordinateCausLen P ε (positiveNormalHalf ε hε 0) (positiveNormalHalf ε hε s) s :=  by
  have hI : ∀ t : ℝ,0 ≤ t → t ∈ positiveNormalDomain :=  by
    intro t ht
    change -normalEta<t
    linarith [normalEta_pos]
  refine Or.inr ⟨positiveNormalRaw,0,s,hs,hP,?_,?_,?_,?_,
    positiveNormalRaw_rawACLength hs⟩
  · intro t ht
    exact positiveNormalRaw_gate_future ε hε ht.1
  · exact Eventually.of_forall (fun t ht  => positiveNormalRaw_rawFutureCausal t)
  · change positiveNormalRaw 0 = positiveNormalStored 0
    exact (positiveNormalStored_eq (hI 0 le_rfl)).symm
  · change positiveNormalRaw s = positiveNormalStored s
    exact (positiveNormalStored_eq (hI s hs)).symm

theorem positiveNormalHalf_AC_S_distance (ε : ℝ) (hε : 0<ε) {s : ℝ} (hs : 0 ≤ s) :
    sSup {l : ℝ | ∃ x ∈ (gateEmbeddedUnitSlice ε).carrier,
      RawACCausLen ε x (positiveNormalHalf ε hε s) l} = s :=  by
  let A : Set ℝ :=  {l : ℝ | ∃ x ∈ (gateEmbeddedUnitSlice ε).carrier,
    RawACCausLen ε x (positiveNormalHalf ε hε s) l}
  have hbound : ∀ l ∈ A,l ≤ s :=  by
    intro l hl
    obtain ⟨x,hx,h⟩ :=  hl
    exact rawACCausLen_wholeSlice_bound ε hε hs hx h
  have hmem : s ∈ A := 
    ⟨positiveNormalHalf ε hε 0,positiveNormalHalf_initial_mem ε hε,
      positiveNormalRaw_coordinateCausLen _ ε hε hs (positiveNormalRaw_ac 0 s)⟩
  exact le_antisymm (csSup_le ⟨s,hmem⟩ hbound) (le_csSup ⟨s,hbound⟩ hmem)

theorem positiveNormalHalf_locLip_S_distance (ε : ℝ) (hε : 0<ε) {s : ℝ} (hs : 0 ≤ s) :
    sSup {l : ℝ | ∃ x ∈ (gateEmbeddedUnitSlice ε).carrier,
      RawLocLipCausLen ε x (positiveNormalHalf ε hε s) l} = s :=  by
  let A : Set ℝ :=  {l : ℝ | ∃ x ∈ (gateEmbeddedUnitSlice ε).carrier,
    RawLocLipCausLen ε x (positiveNormalHalf ε hε s) l}
  have hbound : ∀ l ∈ A,l ≤ s :=  by
    intro l hl
    obtain ⟨x,hx,h⟩ :=  hl
    exact rawLocLipCausLen_wholeSlice_bound ε hε hs hx h
  have hmem : s ∈ A := 
    ⟨positiveNormalHalf ε hε 0,positiveNormalHalf_initial_mem ε hε,
      positiveNormalRaw_coordinateCausLen _ ε hε hs (positiveNormalRaw_locLip 0 s)⟩
  exact le_antisymm (csSup_le ⟨s,hmem⟩ hbound) (le_csSup ⟨s,hbound⟩ hmem)

/-- Retain the SAME actual maximal extension already chosen upstream.
The no-endpoint property and both broad distance equalities concern its
future tail on D; its actual past domain is not changed or identified. -/
theorem positiveNormalHalf_same_extension_AC_locLip_distance
    (ε : ℝ) (hε : 0<ε) (G : ℝ → GateCarrier ε) (D : Set ℝ)
    (hsub : positiveNormalDomain⊆D)
    (heq : EqOn (positiveNormalHalf ε hε) G positiveNormalDomain) :
    (¬ ∃ p : GateCarrier ε,Tendsto (fun t : D  => G (t:ℝ)) atTop (𝓝 p)) ∧
    (∀ s ≥ 0,s ∈ D ∧
      sSup {l : ℝ | ∃ x ∈ (gateEmbeddedUnitSlice ε).carrier,RawACCausLen ε x (G s) l} = s ∧
      sSup {l : ℝ | ∃ x ∈ (gateEmbeddedUnitSlice ε).carrier,RawLocLipCausLen ε x (G s) l} = s) :=  by
  refine ⟨positiveNormalHalf_noFutureEnd_of_same_extension ε hε G D hsub heq,?_⟩
  intro s hs
  have hI : s ∈ positiveNormalDomain :=  by
    change -normalEta<s
    linarith [normalEta_pos]
  refine ⟨hsub hI,?_,?_⟩
  · rw [← heq hI]
    exact positiveNormalHalf_AC_S_distance ε hε hs
  · rw [← heq hI]
    exact positiveNormalHalf_locLip_S_distance ε hε hs

end SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
