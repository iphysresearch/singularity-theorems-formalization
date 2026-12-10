import SingularityLab.Geometry.C2SmoothArcBase
import SingularityLab.Geometry.C2SmoothPhaseCorner

/-!
Actual strict future timelike smooth arc
concatenation in an arbitrary open region. The corner is rounded inside a real
atlas chart, with a logarithmically slow smooth cutoff and ACTUAL velocity.
Every outer germ is preserved; no zero-speed reparameterization is used.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- The real future timelike cone is convex, including both endpoints of each
convex velocity segment. This is actual Lorentz form algebra. -/
theorem c2ConeT_segment {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    {x u v : E} (hx : x ∈ e.target)
    (hu : S.coneT e he x u) (hv : S.coneT e he x v)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    S.coneT e he x ((1-s) • u + s • v) := by
  by_cases hs0 : s=0
  · simpa only [hs0,sub_zero,one_smul,zero_smul,add_zero] using hu
  by_cases hs1 : s=1
  · simpa only [hs1,sub_self,zero_smul,one_smul,zero_add] using hv
  have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
  have hslt : s < 1 := lt_of_le_of_ne hs.2 hs1
  have hU := coneT_smul (sub_pos.mpr hslt) hu
  have hV := coneT_smul hspos hv
  let b := (S.metric e he).g x
  let T := S.timeField e he x
  have hb : IsLorentzian b := isLorentzian_target hx
  have hT : b T T < 0 := timeField_neg_target hx
  have hUV : b ((1-s) • u) (s • v) < 0 := SG27Cone.inner_neg_of_timelike hb hT
    hU.1 hU.2 hV.1.le hV.coneC.1 hV.2
  constructor
  · change b ((1-s) • u + s • v) ((1-s) • u + s • v) < 0
    have hsym := hb.symm ((1-s) • u) (s • v)
    simp only [map_add,ContinuousLinearMap.add_apply]
    nlinarith [hU.1,hV.1]
  · change b T ((1-s) • u + s • v) < 0
    rw [map_add]
    linarith [hU.2,hV.2]

/-- Two actual constructed smooth arcs in the same open region concatenate to
ONE actual smooth strictly future timelike arc. The original physical join is
rounded, not retained as a stationary point. -/
theorem C2SmoothArcChronIn.trans {G : Set X} {x y z : X}
    (hxy : S.C2SmoothArcChronIn G x y) (hyz : S.C2SmoothArcChronIn G y z)
    (hG : IsOpen G) : S.C2SmoothArcChronIn G x z := by
  classical
  obtain ⟨σ,a,b,A,B,hAa,hab,hbB,hσ,hσa,hσb,hσG⟩ := hxy
  obtain ⟨τ,c,d,C,D,hCc,hcd,hdD,hτ,hτc,hτd,hτG⟩ := hyz
  have hjoin : σ b = τ c := hσb.trans hτc.symm
  let e : OpenPartialHomeomorph X E := chartAt E (σ b)
  have he : e ∈ atlas E X := chart_mem_atlas E (σ b)
  have hse : σ b ∈ e.source := mem_chart_source E (σ b)
  have hte : τ c ∈ e.source := by rw [←hjoin]; exact hse
  let c₀ : ℝ → X := fun u => σ (u+b)
  let c₁ : ℝ → X := fun u => τ (u+c)
  have hp₀ : ∀ u : ℝ, u+b ∈ Icc A B → S.C2SmoothTLAt c₀ u := by
    intro u hu
    simpa only [c₀,add_sub_cancel_right] using C2SmoothTLAt.comp_add (hσ.2 (u+b) hu) b
  have hp₁ : ∀ u : ℝ, u+c ∈ Icc C D → S.C2SmoothTLAt c₁ u := by
    intro u hu
    simpa only [c₁,add_sub_cancel_right] using C2SmoothTLAt.comp_add (hτ.2 (u+c) hu) c
  have hzero₀ : S.C2SmoothTLAt c₀ 0 := hp₀ 0 (by simp only [zero_add]; exact ⟨(hAa.trans hab).le,hbB.le⟩)
  have hzero₁ : S.C2SmoothTLAt c₁ 0 := hp₁ 0 (by simp only [zero_add]; exact ⟨hCc.le,(hcd.trans hdD).le⟩)
  have hsrc₀ : c₀ 0 ∈ e.source := by simpa only [c₀,zero_add] using hse
  have hsrc₁ : c₁ 0 ∈ e.source := by simpa only [c₁,zero_add] using hte
  have hnear : ∀ᶠ u in 𝓝 (0 : ℝ),
      u+b ∈ Ioo A B ∧ u+c ∈ Ioo C D ∧ c₀ u ∈ e.source ∧ c₁ u ∈ e.source := by
    have h₀ : (fun u : ℝ => u+b) 0 ∈ Ioo A B := by
      simp only [zero_add]; exact ⟨hAa.trans hab,hbB⟩
    have h₁ : (fun u : ℝ => u+c) 0 ∈ Ioo C D := by
      simp only [zero_add]; exact ⟨hCc,hcd.trans hdD⟩
    filter_upwards [((continuousAt_id.add continuousAt_const).preimage_mem_nhds
      (isOpen_Ioo.mem_nhds h₀)),
      ((continuousAt_id.add continuousAt_const).preimage_mem_nhds (isOpen_Ioo.mem_nhds h₁)),
      hzero₀.1.preimage_mem_nhds (e.open_source.mem_nhds hsrc₀),
      hzero₁.1.preimage_mem_nhds (e.open_source.mem_nhds hsrc₁)] with u hu₀ hu₁ hs₀ hs₁
    exact ⟨hu₀,hu₁,hs₀,hs₁⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp hnear
  let q : ℝ := δ/4
  have hq : 0 < q := div_pos hδ (by norm_num)
  have hlocal : ∀ u ∈ Icc (-2*q) (2*q),
      u+b ∈ Ioo A B ∧ u+c ∈ Ioo C D ∧ c₀ u ∈ e.source ∧ c₁ u ∈ e.source := by
    intro u hu
    apply hball
    rw [Real.dist_eq,sub_zero,abs_lt]
    dsimp only [q] at hu
    constructor <;> linarith [hu.1,hu.2]
  have hinner : Icc (-q) q ⊆ Icc (-2*q) (2*q) := by
    intro u hu
    constructor <;> linarith [hu.1,hu.2]
  obtain ⟨F₀,hF₀,hF₀near⟩ := c2_exists_global_smooth_extension_on_cell
    (by linarith : -2*q < -q) (by linarith : -q < q) (by linarith : q < 2*q)
    (fun u hu => c2_contDiffAt_smooth_chart_read (hp₀ u ⟨(hlocal u hu).1.1.le,(hlocal u hu).1.2.le⟩)
      he (hlocal u hu).2.2.1)
  obtain ⟨F₁,hF₁,hF₁near⟩ := c2_exists_global_smooth_extension_on_cell
    (by linarith : -2*q < -q) (by linarith : -q < q) (by linarith : q < 2*q)
    (fun u hu => c2_contDiffAt_smooth_chart_read (hp₁ u ⟨(hlocal u hu).2.1.1.le,(hlocal u hu).2.1.2.le⟩)
      he (hlocal u hu).2.2.2)
  have hF₀eq : EqOn F₀ (fun u => e (c₀ u)) (Icc (-q) q) :=
    fun u hu => (hF₀near u hu).self_of_nhds
  have hF₁eq : EqOn F₁ (fun u => e (c₁ u)) (Icc (-q) q) :=
    fun u hu => (hF₁near u hu).self_of_nhds
  have h0q : (0 : ℝ) ∈ Icc (-q) q := by constructor <;> linarith
  have hFjoin : F₀ 0 = F₁ 0 := by
    rw [hF₀eq h0q,hF₁eq h0q]
    simpa only [c₀,c₁,zero_add] using congrArg e hjoin
  have hcone₀ : S.coneT e he (F₀ 0) (deriv F₀ 0) := by
    rw [hF₀eq h0q,(hF₀near 0 h0q).deriv_eq]
    exact piece_chart_coneT he hsrc₀ hzero₀.1 (hzero₀.2.1.of_le (by simp))
      hzero₀.2.2.1 hzero₀.2.2.2
  have hcone₁ : S.coneT e he (F₀ 0) (deriv F₁ 0) := by
    rw [hFjoin,hF₁eq h0q,(hF₁near 0 h0q).deriv_eq]
    exact piece_chart_coneT he hsrc₁ hzero₁.1 (hzero₁.2.1.of_le (by simp))
      hzero₁.2.2.1 hzero₁.2.2.2
  have htarget : F₀ 0 ∈ e.target := by rw [hF₀eq h0q]; exact e.map_source hsrc₀
  have hbaseG : e.symm (F₀ 0) ∈ G := by
    rw [hF₀eq h0q,e.left_inv hsrc₀]
    simpa only [c₀, zero_add] using hσG b ⟨(hAa.trans hab).le,hbB.le⟩
  let P : Set (E × E) := {p | p.1 ∈ e.target ∧ S.coneT e he p.1 p.2} ∩
    Prod.fst ⁻¹' (e.target ∩ e.symm ⁻¹' G)
  have hP : IsOpen P := (isOpen_c2ChartT he).inter
    ((e.isOpen_inter_preimage_symm hG).preimage continuous_fst)
  have hsegment : ∀ s ∈ Icc (0 : ℝ) 1,
      (F₀ 0,(1-s) • deriv F₀ 0+s • deriv F₁ 0) ∈ P := by
    intro s hs
    exact ⟨⟨htarget,c2ConeT_segment he htarget hcone₀ hcone₁ hs⟩,htarget,hbaseG⟩
  let ρ : ℝ := min q (min (b-a) (d-c))
  have hρ : 0 < ρ := lt_min hq (lt_min (sub_pos.mpr hab) (sub_pos.mpr hcd))
  obtain ⟨r,ξ,hr,hrρ,hξ,hξL,hξR,hξP⟩ :=
    c2_exists_smooth_phase_corner hF₀ hF₁ hFjoin hP hsegment hρ
  have hrq : r < q := hrρ.trans_le (min_le_left _ _)
  have hrba : r < b-a := hrρ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrdc : r < d-c := hrρ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let ζ : ℝ → X := fun u => e.symm (ξ u)
  have hζ : S.C2SmoothTLPiece ζ (-r) r :=
    c2SmoothTLPiece_chart he hξ (by linarith)
      (fun u hu => (hξP u hu).1.1) (fun u hu => (hξP u hu).1.2)
  let κ : ℝ → X := fun t => if t ≤ b-r then σ t else
    if t ≤ b+r then ζ (t-b) else τ (t-b+c)
  have hleft : EqOn κ σ (Iio (b-r/2)) := by
    intro t ht
    change t < b-r/2 at ht
    by_cases hcut : t ≤ b-r
    · simp only [κ,if_pos hcut]
    · have hcutR : t ≤ b+r := by linarith [ht]
      have huq : t-b ∈ Icc (-q) q := by constructor <;> linarith [ht,not_le.mp hcut]
      have hsrc : c₀ (t-b) ∈ e.source := (hlocal (t-b) (hinner huq)).2.2.1
      change (if t ≤ b-r then σ t else if t ≤ b+r then ζ (t-b) else τ (t-b+c))=σ t
      rw [if_neg hcut,if_pos hcutR]
      change e.symm (ξ (t-b))=σ t
      rw [hξL (by change t-b ≤ -r/2; linarith [ht]),hF₀eq huq,e.left_inv hsrc]
      simp only [c₀,sub_add_cancel]
  have hright : EqOn κ (fun t => τ (t-b+c)) (Ioi (b+r/2)) := by
    intro t ht
    change b+r/2 < t at ht
    have hcut : ¬t ≤ b-r := by linarith [ht]
    by_cases hcutR : t ≤ b+r
    · have huq : t-b ∈ Icc (-q) q := by constructor <;> linarith [ht,hcutR]
      have hsrc : c₁ (t-b) ∈ e.source := (hlocal (t-b) (hinner huq)).2.2.2
      change (if t ≤ b-r then σ t else if t ≤ b+r then ζ (t-b) else τ (t-b+c))=τ (t-b+c)
      rw [if_neg hcut,if_pos hcutR]
      change e.symm (ξ (t-b))=τ (t-b+c)
      rw [hξR (by change r/2 ≤ t-b; linarith [ht]),hF₁eq huq,e.left_inv hsrc]
    · simp only [κ,if_neg hcut,if_neg hcutR]
  have hmiddle : ∀ t ∈ Icc (b-r/2) (b+r/2),
      κ =ᶠ[𝓝 t] (fun s => ζ (s-b)) := by
    intro t ht
    have hl : b-r < t := by linarith [ht.1]
    have hr' : t < b+r := by linarith [ht.2]
    filter_upwards [Ioo_mem_nhds hl hr'] with s hs
    simp only [κ,if_neg (not_le.mpr hs.1),if_pos hs.2.le]
  have hκ : S.C2SmoothTLPiece κ A (b+D-c) := by
    refine ⟨by linarith,fun t ht => ?_⟩
    by_cases htL : t < b-r/2
    · have htσ : t ∈ Icc A B := ⟨ht.1,by linarith⟩
      exact C2SmoothTLAt.congr (hσ.2 t htσ)
        (hleft.eventuallyEq_of_mem (isOpen_Iio.mem_nhds htL))
    · by_cases htR : b+r/2 < t
      · have hw : t-b+c ∈ Icc C D := by constructor <;> linarith [ht.2]
        have hp := C2SmoothTLAt.comp_add (hτ.2 (t-b+c) hw) (c-b)
        have hi : (t-b+c)-(c-b)=t := by ring
        rw [hi] at hp
        have hf : (fun u => τ (u+(c-b)))=(fun u => τ (u-b+c)) := by
          funext u
          congr 1
          ring
        rw [hf] at hp
        exact C2SmoothTLAt.congr hp (hright.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds htR))
      · have hm : t ∈ Icc (b-r/2) (b+r/2) := ⟨not_lt.mp htL,not_lt.mp htR⟩
        have hu : t-b ∈ Icc (-r) r := by constructor <;> linarith [hm.1,hm.2]
        have hp := C2SmoothTLAt.comp_add (hζ.2 (t-b) hu) (-b)
        have hi : (t-b)-(-b)=t := by ring
        rw [hi] at hp
        have hf : (fun u => ζ (u+(-b)))=(fun u => ζ (u-b)) := by
          funext u
          rfl
        rw [hf] at hp
        exact C2SmoothTLAt.congr hp (hmiddle t hm)
  refine ⟨κ,a,b+d-c,A,b+D-c,hAa,by linarith,by linarith,hκ,?_,?_,?_⟩
  · have ht : a < b-r/2 := by linarith
    rw [hleft ht]
    exact hσa
  · have ht : b+r/2 < b+d-c := by linarith
    rw [hright ht]
    have hi : b+d-c-b+c=d := by ring
    change τ (b+d-c-b+c) = z
    rw [hi]
    exact hτd
  · intro t ht
    by_cases htL : t < b-r/2
    · rw [hleft htL]
      exact hσG t ⟨ht.1,by linarith⟩
    · by_cases htR : b+r/2 < t
      · rw [hright htR]
        exact hτG (t-b+c) ⟨by linarith,by linarith [ht.2]⟩
      · have hm : t ∈ Icc (b-r/2) (b+r/2) := ⟨not_lt.mp htL,not_lt.mp htR⟩
        rw [(hmiddle t hm).self_of_nhds]
        exact (hξP (t-b) ⟨by linarith [hm.1],by linarith [hm.2]⟩).2.2

end LorentzSpacetimeC2
end SingularityLab.Geometry
