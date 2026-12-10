-- Promoted D2 production candidate; actual validation is recorded in scoped receipts.
import SingularityLab.Geometry.RadialWarpGateRadialOrbit

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.G2RawOrbit
open Set Filter Topology ContinuousLinearMap G2CauchyPolar
open Minkowski (E4)
attribute [local instance] ControlledTube.Gate.gateCarrier_nonempty

theorem curve_zero (x : Carrier) : curve x 0=x := by
  apply Subtype.ext
  rw [curve_val x (zero_mem_dom x)]
  simp

theorem mem_dom_iff_segment (x : Carrier) (t : ℝ) :
    t∈dom x ↔ ∀ s∈uIcc (0 : ℝ) t,s∈times x := by
  constructor
  · intro ht s hs
    exact dom_subset_times x ((dom_isPreconnected x).ordConnected.uIcc_subset (zero_mem_dom x) ht hs)
  · intro hs
    exact isPreconnected_uIcc.subset_connectedComponentIn left_mem_uIcc hs right_mem_uIcc

/-- Compact connected time-window stability from the ACTUAL joint raw flow.
No conclusion about the Cauchy projection is supplied as a hypothesis. -/
theorem compact_time_window_stability (x : Carrier) (K : Set ℝ)
    (hK : IsCompact K) (hKc : IsPreconnected K) (hK0 : (0 : ℝ)∈K) (hKD : K⊆dom x) :
    ∃ V : Set Carrier,IsOpen V ∧ x∈V ∧ ∀ y∈V,K⊆dom y := by
  let N : Set (ℝ × Carrier) :=
    {q | Real.exp q.1 • (q.2:E4)∈ControlledTube.Gate.carrierSet G2Strict.radius}
  have hN : IsOpen N :=
    (ControlledTube.Gate.isOpen_carrierSet G2Strict.radius).preimage
      ((Real.continuous_exp.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd))
  have hprod : K ×ˢ ({x} : Set Carrier)⊆N := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    have hyx : y=x := mem_singleton_iff.mp hy
    subst y
    exact dom_subset_times x (hKD ht)
  obtain ⟨A,V,hA,hV,hKA,hxV,hAV⟩ := generalized_tube_lemma hK isCompact_singleton hN hprod
  refine ⟨V,hV,hxV (mem_singleton x),?_⟩
  intro y hy
  have hKt : K⊆times y := by
    intro t ht
    change Real.exp t • y.val∈ControlledTube.Gate.carrierSet G2Strict.radius
    exact @hAV (t,y) ⟨hKA ht,hy⟩
  exact hKc.subset_connectedComponentIn hK0 hKt

def partialSource (t : ℝ) : Set Carrier := {x | t∈dom x}

theorem partialSource_isOpen (t : ℝ) : IsOpen (partialSource t) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨V,hV,hxV,hVD⟩ := compact_time_window_stability x (uIcc 0 t)
    isCompact_uIcc isPreconnected_uIcc left_mem_uIcc
    ((dom_isPreconnected x).ordConnected.uIcc_subset (zero_mem_dom x) hx)
  exact mem_of_superset (hV.mem_nhds hxV) (fun y hy => hVD y hy right_mem_uIcc)

theorem times_shift (x : Carrier) {u : ℝ} (hu : u∈dom x) (t : ℝ) :
    t∈times (curve x u) ↔ t+u∈times x := by
  change Real.exp t • (curve x u).val∈ControlledTube.Gate.carrierSet G2Strict.radius ↔
    Real.exp (t+u) • x.val∈ControlledTube.Gate.carrierSet G2Strict.radius
  rw [curve_val x hu,smul_smul,← Real.exp_add]

/-- The literal maximal COMPONENT is shifted, rather than raw rays being
identified across a removed gate time. -/
theorem dom_shift (x : Carrier) {u : ℝ} (hu : u∈dom x) (t : ℝ) :
    t∈dom (curve x u) ↔ t+u∈dom x := by
  constructor
  · intro ht
    have hp : IsPreconnected ((fun s : ℝ => s+u) '' dom (curve x u)) :=
      (dom_isPreconnected (curve x u)).image _ (continuous_id.add continuous_const).continuousOn
    have huimage : u∈(fun s : ℝ => s+u) '' dom (curve x u) :=
      ⟨0,zero_mem_dom _,by simp⟩
    have hsub : (fun s : ℝ => s+u) '' dom (curve x u)⊆times x := by
      rintro _ ⟨s,hs,rfl⟩
      exact (times_shift x hu s).mp (dom_subset_times _ hs)
    have hh := hp.subset_connectedComponentIn huimage hsub (mem_image_of_mem _ ht)
    have heq : connectedComponentIn (times x) 0=connectedComponentIn (times x) u :=
      connectedComponentIn_eq hu
    rw [← heq] at hh
    exact hh
  · intro ht
    have hp : IsPreconnected ((fun s : ℝ => s-u) '' dom x) :=
      (dom_isPreconnected x).image _ (continuous_id.sub continuous_const).continuousOn
    have hzero : (0 : ℝ)∈(fun s : ℝ => s-u) '' dom x := ⟨u,hu,by simp⟩
    have hsub : (fun s : ℝ => s-u) '' dom x⊆times (curve x u) := by
      rintro _ ⟨s,hs,rfl⟩
      apply (times_shift x hu (s-u)).mpr
      simpa only [sub_add_cancel] using dom_subset_times x hs
    apply hp.subset_connectedComponentIn hzero hsub
    exact ⟨t+u,ht,by ring⟩

theorem curve_shift (x : Carrier) {u : ℝ} (hu : u∈dom x) {t : ℝ}
    (ht : t+u∈dom x) : curve (curve x u) t=curve x (t+u) := by
  apply Subtype.ext
  rw [curve_val _ ((dom_shift x hu t).mpr ht),curve_val x hu,curve_val x ht,
    smul_smul,← Real.exp_add]

variable (Sigma : Set Carrier)
variable (hSigma : G2Strict.spacetime.CauchyForInextendibleTimelike Sigma)

noncomputable def hitTime (x : Carrier) : ℝ :=
  Classical.choose (hSigma (curve x) (dom x) (inextendible_timelike x))

theorem hitTime_spec (x : Carrier) : hitTime Sigma hSigma x∈dom x ∧
    curve x (hitTime Sigma hSigma x)∈Sigma :=
  (Classical.choose_spec (hSigma (curve x) (dom x) (inextendible_timelike x))).1

theorem hitTime_unique (x : Carrier) {t : ℝ} (ht : t∈dom x) (htS : curve x t∈Sigma) :
    t=hitTime Sigma hSigma x :=
  (Classical.choose_spec (hSigma (curve x) (dom x) (inextendible_timelike x))).2 t ⟨ht,htS⟩

noncomputable def projection (x : Carrier) : Sigma :=
  ⟨curve x (hitTime Sigma hSigma x),(hitTime_spec Sigma hSigma x).2⟩

theorem hitTime_of_mem {x : Carrier} (hx : x∈Sigma) : hitTime Sigma hSigma x=0 := by
  symm
  apply hitTime_unique Sigma hSigma x (zero_mem_dom x)
  simpa only [curve_zero] using hx

theorem projection_fix (y : Sigma) : projection Sigma hSigma (y:Carrier)=y := by
  apply Subtype.ext
  change curve (y:Carrier) (hitTime Sigma hSigma (y:Carrier))=(y:Carrier)
  rw [hitTime_of_mem Sigma hSigma y.property,curve_zero]

theorem projection_surjective : Function.Surjective (projection Sigma hSigma) :=
  fun y => ⟨(y:Carrier),projection_fix Sigma hSigma y⟩

theorem hitTime_shift (x : Carrier) {u : ℝ} (hu : u∈dom x) :
    hitTime Sigma hSigma (curve x u)=hitTime Sigma hSigma x-u := by
  have ht : hitTime Sigma hSigma x-u∈dom (curve x u) := by
    apply (dom_shift x hu _).mpr
    simpa only [sub_add_cancel] using (hitTime_spec Sigma hSigma x).1
  symm
  apply hitTime_unique Sigma hSigma (curve x u) ht
  have he := curve_shift x hu (t:=hitTime Sigma hSigma x-u)
    (by simpa only [sub_add_cancel] using (hitTime_spec Sigma hSigma x).1)
  rw [sub_add_cancel] at he
  rw [he]
  exact (hitTime_spec Sigma hSigma x).2

theorem projection_shift (x : Carrier) {u : ℝ} (hu : u∈dom x) :
    projection Sigma hSigma (curve x u)=projection Sigma hSigma x := by
  apply Subtype.ext
  change curve (curve x u) (hitTime Sigma hSigma (curve x u))=
    curve x (hitTime Sigma hSigma x)
  rw [hitTime_shift Sigma hSigma x hu]
  have he := curve_shift x hu (t:=hitTime Sigma hSigma x-u)
    (by simpa only [sub_add_cancel] using (hitTime_spec Sigma hSigma x).1)
  simpa only [sub_add_cancel] using he

end SingularityLab.Geometry.RadialWarp.G2RawOrbit
