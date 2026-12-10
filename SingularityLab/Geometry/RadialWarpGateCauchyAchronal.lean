-- Promoted D2 production candidate; actual validation is recorded in scoped receipts.
import SingularityLab.Geometry.RadialWarpGateCauchyProjection

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.G2RawOrbit
open Set Filter Topology ContinuousLinearMap G2CauchyPolar
open Minkowski (E4)
attribute [local instance] ControlledTube.Gate.gateCarrier_nonempty

theorem exists_dom_negative (x : Carrier) : ∃ u∈dom x,u<0 := by
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp ((dom_isOpen x).mem_nhds (zero_mem_dom x))
  refine ⟨-δ/2,hball ?_,by linarith⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_div,abs_neg,abs_of_pos hδ]
  norm_num
  linarith

theorem exists_dom_positive (x : Carrier) : ∃ u∈dom x,0<u := by
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp ((dom_isOpen x).mem_nhds (zero_mem_dom x))
  refine ⟨δ/2,hball ?_,by linarith⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith)]
  linarith

private theorem open_not_lub_mem {D : Set ℝ} (ho : IsOpen D) {r : ℝ}
    (hr : r∈D) (hL : IsLUB D r) : False := by
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hr)
  have hm : r+δ/2∈D := hball (by
    rw [Metric.mem_ball,Real.dist_eq,show r+δ/2-r=δ/2 by ring,abs_of_pos (by linarith)]
    linarith)
  have hh := hL.1 hm
  linarith

private theorem open_not_glb_mem {D : Set ℝ} (ho : IsOpen D) {r : ℝ}
    (hr : r∈D) (hL : IsGLB D r) : False := by
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hr)
  have hm : r-δ/2∈D := hball (by
    rw [Metric.mem_ball,Real.dist_eq,show r-δ/2-r=-(δ/2) by ring,abs_neg,
      abs_of_pos (by linarith)]
    linarith)
  have hh := hL.1 hm
  linarith

def spliceDom (γ : ℝ → Carrier) (a b : ℝ) : Set ℝ :=
  (Ioi a ∪ (fun t : ℝ => t-a) ⁻¹' dom (γ a)) ∩
    (Iio b ∪ (fun t : ℝ => t-b) ⁻¹' dom (γ b))

noncomputable def spliceCurve (γ : ℝ → Carrier) (a b t : ℝ) : Carrier :=
  if t<a then curve (γ a) (t-a) else if b<t then curve (γ b) (t-b) else γ t

theorem spliceDom_isOpen (γ : ℝ → Carrier) (a b : ℝ) : IsOpen (spliceDom γ a b) :=
  (isOpen_Ioi.union ((dom_isOpen _).preimage (continuous_id.sub continuous_const))).inter
    (isOpen_Iio.union ((dom_isOpen _).preimage (continuous_id.sub continuous_const)))

theorem spliceDom_ordConnected (γ : ℝ → Carrier) {a b : ℝ} (hab : a<b) :
    OrdConnected (spliceDom γ a b) := by
  constructor
  intro s hs r hr t ht
  constructor
  · by_cases hat : a<t
    · exact Or.inl hat
    · right
      have hta : t ≤ a := le_of_not_gt hat
      have hsa : s ≤ a := ht.1.trans hta
      have hsD : s-a∈dom (γ a) := hs.1.resolve_left (not_lt_of_ge hsa)
      apply (dom_isPreconnected _).ordConnected.out hsD (zero_mem_dom _)
      constructor <;> linarith [ht.1]
  · by_cases htb : t<b
    · exact Or.inl htb
    · right
      have hbt : b ≤ t := le_of_not_gt htb
      have hbr : b ≤ r := hbt.trans ht.2
      have hrD : r-b∈dom (γ b) := hr.2.resolve_left (not_lt_of_ge hbr)
      apply (dom_isPreconnected _).ordConnected.out (zero_mem_dom _) hrD
      constructor <;> linarith [ht.2]

theorem spliceDom_mid (γ : ℝ → Carrier) {a b t : ℝ} (hab : a<b) (ht : t∈Icc a b) :
    t∈spliceDom γ a b := by
  constructor
  · by_cases h : a<t
    · exact Or.inl h
    · right
      change t-a∈dom (γ a)
      have he : t=a := le_antisymm (le_of_not_gt h) ht.1
      rw [he,sub_self]
      exact zero_mem_dom (γ a)
  · by_cases h : t<b
    · exact Or.inl h
    · right
      change t-b∈dom (γ b)
      have he : t=b := le_antisymm ht.2 (le_of_not_gt h)
      rw [he,sub_self]
      exact zero_mem_dom (γ b)

theorem spliceDom_left {γ : ℝ → Carrier} {a b t : ℝ}
    (ht : t∈spliceDom γ a b) (hta : t ≤ a) : t-a∈dom (γ a) :=
  ht.1.resolve_left (not_lt_of_ge hta)

theorem spliceDom_right {γ : ℝ → Carrier} {a b t : ℝ}
    (ht : t∈spliceDom γ a b) (hbt : b ≤ t) : t-b∈dom (γ b) :=
  ht.2.resolve_left (not_lt_of_ge hbt)

theorem spliceDom_of_left {γ : ℝ → Carrier} {a b t : ℝ} (hab : a<b)
    (hta : t ≤ a) (htD : t-a∈dom (γ a)) : t∈spliceDom γ a b :=
  ⟨Or.inr htD,Or.inl (lt_of_le_of_lt hta hab)⟩

theorem spliceDom_of_right {γ : ℝ → Carrier} {a b t : ℝ} (hab : a<b)
    (hbt : b ≤ t) (htD : t-b∈dom (γ b)) : t∈spliceDom γ a b :=
  ⟨Or.inl (lt_of_lt_of_le hab hbt),Or.inr htD⟩

theorem spliceCurve_left (γ : ℝ → Carrier) {a b t : ℝ} (hab : a<b) (hta : t ≤ a) :
    spliceCurve γ a b t=curve (γ a) (t-a) := by
  rcases hta.eq_or_lt with rfl | h
  · simp [spliceCurve,hab.not_gt,curve_zero]
  · simp only [spliceCurve,if_pos h]

theorem spliceCurve_mid (γ : ℝ → Carrier) {a b t : ℝ} (ht : t∈Icc a b) :
    spliceCurve γ a b t=γ t := by
  simp only [spliceCurve,if_neg (not_lt_of_ge ht.1),if_neg (not_lt_of_ge ht.2)]

theorem spliceCurve_right (γ : ℝ → Carrier) {a b t : ℝ} (hab : a<b) (hbt : b ≤ t) :
    spliceCurve γ a b t=curve (γ b) (t-b) := by
  rcases hbt.eq_or_lt with rfl | h
  · simp [spliceCurve,hab.not_gt,curve_zero]
  · simp only [spliceCurve,if_neg (by linarith : ¬ t<a),if_pos h]

private theorem splice_left_piece {γ : ℝ → Carrier} {a b s t : ℝ} (hab : a<b)
    (hs : s∈spliceDom γ a b) (ht : t∈spliceDom γ a b) (hst : s<t) (hta : t ≤ a) :
    G2Strict.spacetime.IsTimelikeCurve (spliceCurve γ a b) s t := by
  have hraw := curve_piece (γ a) (spliceDom_left hs (by linarith)) (spliceDom_left ht hta)
    (by linarith : s-a<t-a)
  have hshift := hraw.shift (-a)
  have hseg : G2Strict.spacetime.IsTimelikeCurve (fun u => curve (γ a) (u-a)) s t := by
    convert hshift using 1 <;> try ring
    funext u
    congr 1
    ring
  exact hseg.congr (fun u hu => (spliceCurve_left γ hab (hu.2.trans hta)).symm)

private theorem splice_right_piece {γ : ℝ → Carrier} {a b s t : ℝ} (hab : a<b)
    (hs : s∈spliceDom γ a b) (ht : t∈spliceDom γ a b) (hst : s<t) (hbs : b ≤ s) :
    G2Strict.spacetime.IsTimelikeCurve (spliceCurve γ a b) s t := by
  have hraw := curve_piece (γ b) (spliceDom_right hs hbs) (spliceDom_right ht (by linarith))
    (by linarith : s-b<t-b)
  have hshift := hraw.shift (-b)
  have hseg : G2Strict.spacetime.IsTimelikeCurve (fun u => curve (γ b) (u-b)) s t := by
    convert hshift using 1 <;> try ring
    funext u
    congr 1
    ring
  exact hseg.congr (fun u hu => (spliceCurve_right γ hab (hbs.trans hu.1)).symm)

private theorem splice_mid_piece {γ : ℝ → Carrier} {a b s t : ℝ}
    (hγ : G2Strict.spacetime.IsTimelikeCurve γ a b) (has : a ≤ s) (hst : s<t) (htb : t ≤ b) :
    G2Strict.spacetime.IsTimelikeCurve (spliceCurve γ a b) s t :=
  (hγ.restrict has hst htb).congr
    (fun u hu => (spliceCurve_mid γ ⟨has.trans hu.1,hu.2.trans htb⟩).symm)

theorem splice_piece {γ : ℝ → Carrier} {a b : ℝ}
    (hγ : G2Strict.spacetime.IsTimelikeCurve γ a b) {s t : ℝ}
    (hs : s∈spliceDom γ a b) (ht : t∈spliceDom γ a b) (hst : s<t) :
    G2Strict.spacetime.IsTimelikeCurve (spliceCurve γ a b) s t := by
  have hab := hγ.lt
  have ha := spliceDom_mid γ hab (left_mem_Icc.mpr hab.le)
  have hb := spliceDom_mid γ hab (right_mem_Icc.mpr hab.le)
  by_cases hta : t ≤ a
  · exact splice_left_piece hab hs ht hst hta
  by_cases hbs : b ≤ s
  · exact splice_right_piece hab hs ht hst hbs
  have hat : a<t := lt_of_not_ge hta
  have hsb : s<b := lt_of_not_ge hbs
  by_cases hsa : s<a
  · by_cases htb : t ≤ b
    · exact PW.trans (splice_left_piece hab hs ha hsa le_rfl)
        (splice_mid_piece hγ le_rfl hat htb)
    · exact PW.trans (splice_left_piece hab hs ha hsa le_rfl)
        (PW.trans (splice_mid_piece hγ le_rfl hab le_rfl)
          (splice_right_piece hab hb ht (lt_of_not_ge htb) le_rfl))
  · have has : a ≤ s := le_of_not_gt hsa
    by_cases htb : t ≤ b
    · exact splice_mid_piece hγ has hst htb
    · exact PW.trans (splice_mid_piece hγ has hsb le_rfl)
        (splice_right_piece hab hb ht (lt_of_not_ge htb) le_rfl)

theorem splice_no_past_end {γ : ℝ → Carrier} {a b : ℝ} (hab : a<b) :
    ¬ ∃ p : Carrier,Tendsto (fun t : spliceDom γ a b => spliceCurve γ a b (t:ℝ)) atBot (𝓝 p) := by
  rintro ⟨p,hp⟩
  obtain ⟨u,hu,huneg⟩ := exists_dom_negative (γ a)
  have hzD : a+u∈spliceDom γ a b := spliceDom_of_left hab (by linarith) (by simpa using hu)
  let z : spliceDom γ a b := ⟨a+u,hzD⟩
  letI : Nonempty (spliceDom γ a b) := ⟨z⟩
  have htail : ∀ᶠ t : spliceDom γ a b in atBot,(t:ℝ)<a := by
    filter_upwards [eventually_le_atBot z] with t ht
    change (t:ℝ) ≤ a+u at ht
    linarith
  let r : ℝ := cosmicTime (p:E4)-cosmicTime (γ a:E4)+a
  have hclock := ((continuous_cosmicTime.continuousAt.tendsto.comp hp).sub_const (cosmicTime (γ a:E4))).add_const a
  have hevent : (fun t : spliceDom γ a b => cosmicTime (spliceCurve γ a b (t:ℝ):E4)-
      cosmicTime (γ a:E4)+a)=ᶠ[atBot] (fun t : spliceDom γ a b => (t:ℝ)) := by
    filter_upwards [htail] with t ht
    rw [spliceCurve_left γ hab ht.le,curve_val _ (spliceDom_left t.property ht.le),
      cosmicTime_exp_smul ((ControlledTube.Gate.carrierSet_subset_good G2Strict.radius (γ a).property).1)]
    ring
  have htlim : Tendsto (fun t : spliceDom γ a b => (t:ℝ)) atBot (𝓝 r) := hclock.congr' hevent
  have hglb : IsGLB (spliceDom γ a b) r := by
    simpa only [Subtype.range_coe] using isGLB_of_tendsto_atBot
      (show Monotone (fun t : spliceDom γ a b => (t:ℝ)) from fun _ _ h => h) htlim
  have hra : r<a := lt_of_le_of_lt (hglb.1 hzD) (by linarith)
  have hrcl : r-a∈closure (dom (γ a)) := mem_closure_of_tendsto (htlim.sub_const a) (by
    filter_upwards [htail] with t ht
    exact spliceDom_left t.property ht.le)
  have hrawp : Tendsto (fun t : spliceDom γ a b => Real.exp ((t:ℝ)-a) • (γ a:E4))
      atBot (𝓝 (p:E4)) := by
    have hh := continuous_subtype_val.continuousAt.tendsto.comp hp
    apply hh.congr'
    filter_upwards [htail] with t ht
    change (spliceCurve γ a b (t:ℝ)).val=Real.exp ((t:ℝ)-a) • (γ a).val
    rw [spliceCurve_left γ hab ht.le,curve_val _ (spliceDom_left t.property ht.le)]
  have hrawr : Tendsto (fun t : spliceDom γ a b => Real.exp ((t:ℝ)-a) • (γ a:E4))
      atBot (𝓝 (Real.exp (r-a) • (γ a:E4))) :=
    (Real.continuous_exp.smul continuous_const).continuousAt.tendsto.comp (htlim.sub_const a)
  have he := tendsto_nhds_unique hrawr hrawp
  have hrt : r-a∈times (γ a) := by
    change Real.exp (r-a) • (γ a).val∈ControlledTube.Gate.carrierSet G2Strict.radius
    rw [he]
    exact p.property
  have hrD := spliceDom_of_left hab hra.le (mem_dom_of_mem_closure_and_times _ hrcl hrt)
  exact open_not_glb_mem (spliceDom_isOpen γ a b) hrD hglb

theorem splice_no_future_end {γ : ℝ → Carrier} {a b : ℝ} (hab : a<b) :
    ¬ ∃ p : Carrier,Tendsto (fun t : spliceDom γ a b => spliceCurve γ a b (t:ℝ)) atTop (𝓝 p) := by
  rintro ⟨p,hp⟩
  obtain ⟨u,hu,hupos⟩ := exists_dom_positive (γ b)
  have hzD : b+u∈spliceDom γ a b := spliceDom_of_right hab (by linarith) (by simpa using hu)
  let z : spliceDom γ a b := ⟨b+u,hzD⟩
  letI : Nonempty (spliceDom γ a b) := ⟨z⟩
  have htail : ∀ᶠ t : spliceDom γ a b in atTop,b<(t:ℝ) := by
    filter_upwards [eventually_ge_atTop z] with t ht
    change b+u ≤ (t:ℝ) at ht
    linarith
  let r : ℝ := cosmicTime (p:E4)-cosmicTime (γ b:E4)+b
  have hclock := ((continuous_cosmicTime.continuousAt.tendsto.comp hp).sub_const (cosmicTime (γ b:E4))).add_const b
  have hevent : (fun t : spliceDom γ a b => cosmicTime (spliceCurve γ a b (t:ℝ):E4)-
      cosmicTime (γ b:E4)+b)=ᶠ[atTop] (fun t : spliceDom γ a b => (t:ℝ)) := by
    filter_upwards [htail] with t ht
    rw [spliceCurve_right γ hab ht.le,curve_val _ (spliceDom_right t.property ht.le),
      cosmicTime_exp_smul ((ControlledTube.Gate.carrierSet_subset_good G2Strict.radius (γ b).property).1)]
    ring
  have htlim : Tendsto (fun t : spliceDom γ a b => (t:ℝ)) atTop (𝓝 r) := hclock.congr' hevent
  have hlub : IsLUB (spliceDom γ a b) r := by
    simpa only [Subtype.range_coe] using isLUB_of_tendsto_atTop
      (show Monotone (fun t : spliceDom γ a b => (t:ℝ)) from fun _ _ h => h) htlim
  have hbr : b<r := lt_of_lt_of_le (by linarith : b<b+u) (hlub.1 hzD)
  have hrcl : r-b∈closure (dom (γ b)) := mem_closure_of_tendsto (htlim.sub_const b) (by
    filter_upwards [htail] with t ht
    exact spliceDom_right t.property ht.le)
  have hrawp : Tendsto (fun t : spliceDom γ a b => Real.exp ((t:ℝ)-b) • (γ b:E4))
      atTop (𝓝 (p:E4)) := by
    have hh := continuous_subtype_val.continuousAt.tendsto.comp hp
    apply hh.congr'
    filter_upwards [htail] with t ht
    change (spliceCurve γ a b (t:ℝ)).val=Real.exp ((t:ℝ)-b) • (γ b).val
    rw [spliceCurve_right γ hab ht.le,curve_val _ (spliceDom_right t.property ht.le)]
  have hrawr : Tendsto (fun t : spliceDom γ a b => Real.exp ((t:ℝ)-b) • (γ b:E4))
      atTop (𝓝 (Real.exp (r-b) • (γ b:E4))) :=
    (Real.continuous_exp.smul continuous_const).continuousAt.tendsto.comp (htlim.sub_const b)
  have he := tendsto_nhds_unique hrawr hrawp
  have hrt : r-b∈times (γ b) := by
    change Real.exp (r-b) • (γ b).val∈ControlledTube.Gate.carrierSet G2Strict.radius
    rw [he]
    exact p.property
  have hrD := spliceDom_of_right hab hbr.le (mem_dom_of_mem_closure_and_times _ hrcl hrt)
  exact open_not_lub_mem (spliceDom_isOpen γ a b) hrD hlub

theorem splice_inextendible {γ : ℝ → Carrier} {a b : ℝ}
    (hγ : G2Strict.spacetime.IsTimelikeCurve γ a b) :
    LorentzSpacetime.IsInextendiblePWCurveOn G2Strict.spacetime.TCone
      (spliceCurve γ a b) (spliceDom γ a b) :=
  ⟨spliceDom_isOpen γ a b,(spliceDom_ordConnected γ hγ.lt).isPreconnected,
    ⟨a,spliceDom_mid γ hγ.lt (left_mem_Icc.mpr hγ.lt.le)⟩,
    fun _ hs _ ht hst => splice_piece hγ hs ht hst,
    splice_no_past_end hγ.lt,splice_no_future_end hγ.lt⟩

theorem standardCauchy_achronal {Sigma : Set Carrier}
    (hSigma : G2Strict.spacetime.CauchyForInextendibleTimelike Sigma) :
    G2Strict.spacetime.IsAchronal Sigma := by
  intro x hx y hy hxy
  obtain ⟨γ,a,b,hγ,hxa,hyb⟩ := hxy
  obtain ⟨t,ht,hunique⟩ := hSigma _ _ (splice_inextendible hγ)
  have haD := spliceDom_mid γ hγ.lt (left_mem_Icc.mpr hγ.lt.le)
  have hbD := spliceDom_mid γ hγ.lt (right_mem_Icc.mpr hγ.lt.le)
  have haS : spliceCurve γ a b a∈Sigma := by
    rw [spliceCurve_mid γ (left_mem_Icc.mpr hγ.lt.le),hxa]
    exact hx
  have hbS : spliceCurve γ a b b∈Sigma := by
    rw [spliceCurve_mid γ (right_mem_Icc.mpr hγ.lt.le),hyb]
    exact hy
  have haeq := hunique a ⟨haD,haS⟩
  have hbeq := hunique b ⟨hbD,hbS⟩
  have hab := hγ.lt
  linarith

end SingularityLab.Geometry.RadialWarp.G2RawOrbit
