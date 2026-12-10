import SingularityLab.Geometry.C2SmoothTimelikeConnection
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
A constructive auxiliary arc class puts the desired
endpoints STRICTLY INSIDE a longer actual smooth timelike segment. This records
actual regularity, velocity and image, not a smoothing or global-core conclusion.
Every original one-chart C1 timelike piece is proved to provide such an arc.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual global smooth chart representative, from regularity at every point
of a displayed larger CLOSED interval. No openness of the infinity locus is used. -/
theorem c2_exists_global_smooth_extension_on_cell {f : ℝ → E}
    {A a b B : ℝ} (hAa : A < a) (hab : a < b) (hbB : b < B)
    (hf : ∀ t ∈ Icc A B, ContDiffAt ℝ (⊤ : ℕ∞) f t) :
    ∃ F : ℝ → E, ContDiff ℝ (⊤ : ℕ∞) F ∧
      ∀ t ∈ Icc a b, F =ᶠ[𝓝 t] f := by
  obtain ⟨χ, hχ1, hχ0, hχrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, ℝ))
      (n := (⊤ : ℕ∞)) (s := Icc a b) (t := Ioo A B) isClosed_Icc
      (by rw [isOpen_Ioo.interior_eq]; exact fun t ht => ⟨hAa.trans_le ht.1, ht.2.trans_lt hbB⟩)
  have hsupp : Function.support (χ : ℝ → ℝ) ⊆ Ioo A B := by
    intro t ht
    by_contra htv
    exact ht (hχ0 t htv)
  have htsupp : tsupport (χ : ℝ → ℝ) ⊆ Icc A B :=
    (closure_mono hsupp).trans (closure_minimal Ioo_subset_Icc_self isClosed_Icc)
  let F : ℝ → E := fun t => χ t • f t
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t ∈ tsupport (χ : ℝ → ℝ)
    · exact χ.contMDiff.contDiff.contDiffAt.smul (hf t (htsupp ht))
    · have hzero : F =ᶠ[𝓝 t] (fun _ => (0 : E)) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with r hr
        simp only [F, hr, Pi.zero_apply, zero_smul]
      exact (contDiffAt_const : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : ℝ => (0 : E)) t).congr_of_eventuallyEq hzero
  refine ⟨F, hF, fun t ht => ?_⟩
  filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet ht)] with r hr
  simp only [F, hr, one_smul]

variable [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable (S : LorentzSpacetimeC2 E X)

/-- Raw actual smooth strictly future timelike point condition. -/
abbrev C2SmoothTLAt (σ : ℝ → X) (t : ℝ) : Prop :=
  ContinuousAt σ t ∧ ContDiffAt ℝ (⊤ : ℕ∞) (fun r => chartAt E (σ t) (σ r)) t ∧
    S.gA σ (vel σ) (vel σ) t < 0 ∧ S.IsFutureVecC2 (σ t) (vel σ t)

/-- The desired endpoints are interior points of one ACTUAL larger smooth TL
segment, with the WHOLE larger image in the displayed open region. -/
def C2SmoothArcChronIn (G : Set X) (x y : X) : Prop :=
  ∃ (σ : ℝ → X) (a b A B : ℝ), A < a ∧ a < b ∧ b < B ∧
    S.C2SmoothTLPiece σ A B ∧ σ a = x ∧ σ b = y ∧
      ∀ t ∈ Icc A B, σ t ∈ G

variable {S}

theorem C2SmoothArcChronIn.smoothChronIn {G : Set X} {x y : X}
    (h : S.C2SmoothArcChronIn G x y) : S.C2SmoothChronIn G x y := by
  obtain ⟨σ,a,b,A,B,hAa,hab,hbB,hσ,hx,hy,him⟩ := h
  exact ⟨σ,a,b,⟨hab,fun t ht => hσ.2 t ⟨hAa.le.trans ht.1,ht.2.trans hbB.le⟩⟩,
    hx,hy,fun t ht => him t ⟨hAa.le.trans ht.1,ht.2.trans hbB.le⟩⟩

theorem C2SmoothTLAt.congr {σ τ : ℝ → X} {t : ℝ}
    (hσ : S.C2SmoothTLAt σ t) (heq : τ =ᶠ[𝓝 t] σ) : S.C2SmoothTLAt τ t := by
  have hp : τ t = σ t := heq.self_of_nhds
  have hread : (fun r => chartAt E (τ t) (τ r)) =ᶠ[𝓝 t]
      (fun r => chartAt E (σ t) (σ r)) := by
    filter_upwards [heq] with r hr
    rw [hp,hr]
  refine ⟨hσ.1.congr_of_eventuallyEq heq,
    hσ.2.1.congr_of_eventuallyEq hread, ?_, ?_⟩
  · simpa only [gA,vel_congr (E := E) heq,hp] using hσ.2.2.1
  · simpa only [vel_congr (E := E) heq,hp] using hσ.2.2.2

theorem C2SmoothTLAt.comp_add {σ : ℝ → X} {u : ℝ}
    (hσ : S.C2SmoothTLAt σ u) (k : ℝ) :
    S.C2SmoothTLAt (fun r => σ (r+k)) (u-k) := by
  have hu : u-k+k=u := by ring
  have hvel : vel (E := E) (fun r => σ (r+k)) (u-k) = vel σ u := by
    simpa only [one_mul,one_smul,hu] using vel_comp_affine_local σ 1 k (u-k)
  refine ⟨?_,?_,?_,?_⟩
  · have hc : ContinuousAt σ ((u-k)+k) := by rw [hu]; exact hσ.1
    simpa only [Function.comp_def, id_eq, hu] using hc.comp
      (f := fun r : ℝ => r+k) (continuousAt_id.add continuousAt_const)
  · have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => chartAt E (σ u) (σ r)) ((u-k)+k) := by
      rw [hu]
      exact hσ.2.1
    have hcd := hs.comp (u-k)
      (contDiffAt_id.add contDiffAt_const : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ => r+k) (u-k))
    simpa only [Function.comp_def, id_eq, hu] using hcd
  · simpa only [gA,hvel,hu] using hσ.2.2.1
  · simpa only [hvel,hu] using hσ.2.2.2

theorem c2_contDiffAt_smooth_chart_read {σ : ℝ → X} {t : ℝ}
    (hσ : S.C2SmoothTLAt σ t) {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (hs : σ t ∈ e.source) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun r => e (σ r)) t := by
  have hτ := transition_contDiffAt (chart_mem_atlas E (σ t)) he
    (mem_transition_source (mem_chart_source E (σ t)) hs)
  exact (hτ.comp t hσ.2.1).congr_of_eventuallyEq
    (chart_curve_eventuallyEq hσ.1 (mem_chart_source E _))

/-- Actual one-chart smoothing gives the stronger open-germ arc class.
The longer parameter segment is constructed from the genuine open phase trace;
regularity near the endpoints is not added to the original input. -/
theorem TLPiece.smoothArcChronIn_of_chart {σ : ℝ → X} {a b : ℝ}
    (hσ : S.TLPiece σ a b) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hsrc : ∀ t ∈ Icc a b, σ t ∈ e.source)
    {G : Set X} (hG : IsOpen G) (him : ∀ t ∈ Icc a b, σ t ∈ G) :
    S.C2SmoothArcChronIn G (σ a) (σ b) := by
  obtain ⟨F,hF,hFcpt,hFeq,hFnear⟩ := c2_exists_global_c1_extension_on_cell
    (fun t ht => contDiffAt_chart_of_pref (hσ.2 t ht).1 (hσ.2 t ht).2.1 he (hsrc t ht))
  let P : Set (E × E) := {q | q.1 ∈ e.target ∧ S.coneT e he q.1 q.2} ∩
    Prod.fst ⁻¹' (e.target ∩ e.symm ⁻¹' G)
  have hP : IsOpen P := (isOpen_c2ChartT he).inter
    ((e.isOpen_inter_preimage_symm hG).preimage continuous_fst)
  have hphase : ∀ t ∈ Icc a b, (F t,deriv F t) ∈ P := by
    intro t ht
    have hd : deriv F t = deriv (fun r => e (σ r)) t := (hFnear t ht).deriv_eq
    have hh := hσ.2 t ht
    have hcone := piece_chart_coneT he (hsrc t ht) hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
    change (F t ∈ e.target ∧ S.coneT e he (F t) (deriv F t)) ∧
      F t ∈ e.target ∧ e.symm (F t) ∈ G
    rw [hFeq ht,hd]
    exact ⟨⟨e.map_source (hsrc t ht),hcone⟩,e.map_source (hsrc t ht),
      by change e.symm (e (σ t)) ∈ G; rw [e.left_inv (hsrc t ht)]; exact him t ht⟩
  obtain ⟨ξ,hξ,hξa,hξb,hξP⟩ := c2_exists_smooth_phase_same_endpoints hF hσ.1 hP hphase
  let U : Set ℝ := (fun t => (ξ t,deriv ξ t)) ⁻¹' P
  have hU : IsOpen U := hP.preimage (hξ.continuous.prodMk (hξ.continuous_deriv (by simp)))
  obtain ⟨δ,hδ,hδU⟩ := isCompact_Icc.exists_thickening_subset_open hU hξP
  let A : ℝ := a-δ/2
  let B : ℝ := b+δ/2
  have hAU : ∀ t ∈ Icc A B, (ξ t,deriv ξ t) ∈ P := by
    intro t ht
    apply hδU
    rw [Metric.mem_thickening_iff]
    by_cases hta : t < a
    · refine ⟨a,⟨le_rfl,hσ.1.le⟩,?_⟩
      rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hta)]
      dsimp only [A] at ht
      linarith [ht.1]
    · by_cases hbt : b < t
      · refine ⟨b,⟨hσ.1.le,le_rfl⟩,?_⟩
        rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hbt)]
        dsimp only [B] at ht
        linarith [ht.2]
      · exact ⟨t,⟨not_lt.mp hta,not_lt.mp hbt⟩,by simpa only [dist_self] using hδ⟩
  refine ⟨fun t => e.symm (ξ t),a,b,A,B,by dsimp [A]; linarith,hσ.1,
    by dsimp [B]; linarith,
    c2SmoothTLPiece_chart he hξ (by dsimp [A,B]; linarith [hσ.1])
      (fun t ht => (hAU t ht).1.1) (fun t ht => (hAU t ht).1.2),?_,?_,
    fun t ht => (hAU t ht).2.2⟩
  · change e.symm (ξ a)=σ a
    rw [hξa,hFeq ⟨le_rfl,hσ.1.le⟩,e.left_inv (hsrc a ⟨le_rfl,hσ.1.le⟩)]
  · change e.symm (ξ b)=σ b
    rw [hξb,hFeq ⟨hσ.1.le,le_rfl⟩,e.left_inv (hsrc b ⟨hσ.1.le,le_rfl⟩)]

end LorentzSpacetimeC2
end SingularityLab.Geometry
