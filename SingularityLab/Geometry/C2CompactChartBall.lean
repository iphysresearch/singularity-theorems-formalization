import SingularityLab.Geometry.C2LocalCausalClosed

/-!
Actual compact inner chart balls and curve exits for independent C² metrics.
All metric/causal facts come from existing LocalComparisonAt. CB/SB/OB are
plain sets; no causal convexity or global causal bridge is stored or assumed.
The exit theorem uses only continuity of a curve on its closed parameter interval.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace C2ChartBall

/-- A closed chart ball, pulled back by the partial chart inverse. -/
def CB (e : OpenPartialHomeomorph X E) (p : X) (r : ℝ) : Set X :=
  e.symm '' Metric.closedBall (e p) r

/-- The corresponding chart sphere. -/
def SB (e : OpenPartialHomeomorph X E) (p : X) (r : ℝ) : Set X :=
  e.symm '' Metric.sphere (e p) r

/-- The corresponding open chart ball. -/
def OB (e : OpenPartialHomeomorph X E) (p : X) (r : ℝ) : Set X :=
  chartBallSet e (e p) r

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E}
  {he : e ∈ atlas E X} {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}

/-- The centre lies in the chart source; this is read from the proved local data. -/
theorem center_mem_source (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ) : p ∈ e.source := by
  rcases hcmp.1 with ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hL,hR,hG,hRO,hUO,hpU,hUR,hT,hlegal⟩
  exact hpU.1

/-- Every closed ball strictly smaller than the inner radius is in the actual chart target. -/
theorem closedBall_sub_target (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) : Metric.closedBall (e p) r ⊆ e.target := by
  rcases hcmp.1 with ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hL,hR,hG,hRO,hUO,hpU,hUR,hT,hlegal⟩
  intro y hy
  exact hD.1 (Metric.ball_subset_ball (hriro.trans hroρ) (Metric.closedBall_subset_ball hr hy))

/-- Finite-dimensional compactness is transferred through the actual chart inverse. -/
theorem isCompact_CB (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) : IsCompact (CB e p r) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono (closedBall_sub_target hcmp hr))

theorem isCompact_SB (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) : IsCompact (SB e p r) :=
  (isCompact_sphere _ _).image_of_continuousOn (e.continuousOn_symm.mono
    (Metric.sphere_subset_closedBall.trans (closedBall_sub_target hcmp hr)))

theorem isOpen_OB (e : OpenPartialHomeomorph X E) (p : X) (r : ℝ) : IsOpen (OB e p r) :=
  e.isOpen_inter_preimage Metric.isOpen_ball

theorem OB_sub_CB (e : OpenPartialHomeomorph X E) (p : X) (r : ℝ) : OB e p r ⊆ CB e p r :=
  fun x hx => ⟨e x,Metric.ball_subset_closedBall hx.2,e.left_inv hx.1⟩

/-- The actual compact set lies inside the inner comparison domain. -/
theorem CB_sub_inner (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) : CB e p r ⊆ chartBallSet e (e p) ri := by
  rintro _ ⟨y,hy,rfl⟩
  have hyt := closedBall_sub_target hcmp hr hy
  refine ⟨e.map_target hyt,?_⟩
  change e (e.symm y) ∈ Metric.ball (e p) ri
  rw [e.right_inv hyt]
  exact Metric.closedBall_subset_ball hr hy

theorem CB_sub_outer (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) : CB e p r ⊆ chartBallSet e (e p) ro := by
  rcases hcmp.1 with ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hL,hR,hG,hRO,hUO,hpU,hUR,hT,hlegal⟩
  exact (CB_sub_inner hcmp hr).trans hUR

theorem SB_sub_CB (e : OpenPartialHomeomorph X E) (p : X) (r : ℝ) : SB e p r ⊆ CB e p r :=
  image_mono Metric.sphere_subset_closedBall

theorem OB_mem_nhds (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : 0 < r) : OB e p r ∈ 𝓝 p :=
  (isOpen_OB e p r).mem_nhds ⟨center_mem_source hcmp,Metric.mem_ball_self hr⟩

theorem not_mem_OB_of_SB (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) {x : X} (hx : x ∈ SB e p r) : x ∉ OB e p r := by
  obtain ⟨y,hy,rfl⟩ := hx
  intro h
  have h' := h.2
  change e (e.symm y) ∈ Metric.ball (e p) r at h'
  rw [e.right_inv (closedBall_sub_target hcmp hr (Metric.sphere_subset_closedBall hy))] at h'
  exact (Metric.mem_sphere.1 hy).not_lt (Metric.mem_ball.1 h')

theorem SB_center_ne (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr0 : 0 < r) (hr : r < ri) {x : X} (hx : x ∈ SB e p r) : x ≠ p := by
  rintro rfl
  exact not_mem_OB_of_SB hcmp hr hx ⟨center_mem_source hcmp,Metric.mem_ball_self hr0⟩

/-- One can choose the compact inner ball inside any prescribed neighbourhood. -/
theorem exists_CB_subset_nhds (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {U : Set X} (hU : U ∈ 𝓝 p) :
    ∃ r > 0, r < ri ∧ CB e p r ⊆ U := by
  have hp := center_mem_source hcmp
  have hpt := e.map_source hp
  have hpre : e.symm ⁻¹' U ∈ 𝓝 (e p) := by
    apply (e.continuousAt_symm hpt).preimage_mem_nhds
    rwa [e.left_inv hp]
  obtain ⟨ε,hε,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hpre
  rcases hcmp.1 with ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hL,hR,hG,hRO,hUO,hpU,hUR,hT,hlegal⟩
  refine ⟨min ε (ri/2),lt_min hε (half_pos hri),
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hri),?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hball (Metric.closedBall_subset_closedBall (min_le_left _ _) hy)

/-- A continuous curve starting in the open ball and ending outside it has a first
sphere exit, and its whole initial segment remains in the actual compact closed ball. -/
theorem first_exit (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) {c : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn c (Icc a b)) (ha : c a ∈ OB e p r) (hb : c b ∉ OB e p r) :
    ∃ t ∈ Ioc a b, c t ∈ SB e p r ∧ ∀ u ∈ Icc a t, c u ∈ CB e p r := by
  classical
  set A := {u | u ∈ Icc a b ∧ c u ∉ OB e p r}
  have hAne : A.Nonempty := ⟨b,⟨hab,le_rfl⟩,hb⟩
  have hAc : IsClosed A := by
    have hpre := hc.preimage_isClosed_of_isClosed isClosed_Icc (isOpen_OB e p r).isClosed_compl
    have hAeq : A = Icc a b ∩ c ⁻¹' (OB e p r)ᶜ := by ext u; simp [A]
    rw [hAeq]
    exact hpre
  have hAb : BddBelow A := ⟨a,fun u hu => hu.1.1⟩
  set t := sInf A
  have htA : t ∈ A := hAc.csInf_mem hAne hAb
  have hbefore : ∀ u ∈ Ico a t, c u ∈ OB e p r := by
    intro u hu
    by_contra h
    exact absurd (csInf_le hAb ⟨⟨hu.1,hu.2.le.trans htA.1.2⟩,h⟩) (not_le.2 hu.2)
  have hat : a < t := lt_of_le_of_ne htA.1.1 fun h => htA.2 (h ▸ ha)
  have htCB : c t ∈ CB e p r := by
    have hcl : IsClosed (CB e p r) := (isCompact_CB hcmp hr).isClosed
    have hcw : ContinuousWithinAt c (Ico a t) t :=
      (hc t htA.1).mono fun u hu => ⟨hu.1,hu.2.le.trans htA.1.2⟩
    have hmem : t ∈ closure (Ico a t) := by
      rw [closure_Ico hat.ne]
      exact ⟨hat.le,le_rfl⟩
    have hsub : c '' Ico a t ⊆ CB e p r := by
      rintro _ ⟨u,hu,rfl⟩
      exact OB_sub_CB e p r (hbefore u hu)
    exact hcl.closure_subset_iff.2 hsub (hcw.mem_closure_image hmem)
  refine ⟨t,⟨hat,htA.1.2⟩,?_,fun u hu => ?_⟩
  · obtain ⟨y,hy,hyt⟩ := htCB
    refine ⟨y,Metric.mem_sphere.2 (le_antisymm (Metric.mem_closedBall.1 hy) ?_),hyt⟩
    by_contra hlt
    push Not at hlt
    apply htA.2
    refine ⟨hyt ▸ e.map_target (closedBall_sub_target hcmp hr hy),?_⟩
    change e (c t) ∈ Metric.ball (e p) r
    rw [← hyt,e.right_inv (closedBall_sub_target hcmp hr hy)]
    exact Metric.mem_ball.2 hlt
  · rcases eq_or_lt_of_le hu.2 with h | h
    · rw [h]
      exact htCB
    · exact OB_sub_CB e p r (hbefore u ⟨hu.1,h⟩)

/-- A last entry follows by reversing the real parameter; the spacetime time orientation
and causal definitions are unchanged. -/
theorem last_entry (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) {c : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn c (Icc a b)) (ha : c a ∉ OB e p r) (hb : c b ∈ OB e p r) :
    ∃ t ∈ Ico a b, c t ∈ SB e p r ∧ ∀ u ∈ Icc t b, c u ∈ CB e p r := by
  have hc' : ContinuousOn (fun u => c (-u)) (Icc (-b) (-a)) :=
    hc.comp continuous_neg.continuousOn fun u hu => ⟨by linarith [hu.2],by linarith [hu.1]⟩
  obtain ⟨t,ht,hS,hC⟩ := first_exit hcmp hr (neg_le_neg hab) hc'
    (by simpa using hb) (by simpa using ha)
  refine ⟨-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,hS,fun u hu => ?_⟩
  have h := hC (-u) ⟨by linarith [hu.2],by linarith [hu.1]⟩
  simpa using h

/-- The concrete compact chart ball supplies both closedness and the endpoint-domain condition. -/
theorem isClosed_causIn_CB (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) :
    IsClosed {q : X × X | q.1 ∈ CB e p r ∧ q.2 ∈ CB e p r ∧
      S.CausIn (chartBallSet e (e p) ro) q.1 q.2} :=
  LorentzSpacetimeC2.isClosed_local_causIn hcmp (isCompact_CB hcmp hr).isClosed
    (CB_sub_inner hcmp hr)

/-- Limits of actual segments in the compact ball admit an actual outer-ball connection. -/
theorem causIn_of_segment_tendsto (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) {ι : Type*} {F : Filter ι} [F.NeBot]
    {c : ι → ℝ → X} {a b : ι → ℝ} {x y : X}
    (hx : Tendsto (fun i => c i (a i)) F (𝓝 x))
    (hy : Tendsto (fun i => c i (b i)) F (𝓝 y))
    (hc : ∀ᶠ i in F, S.IsPWFutureCausalC2 (c i) (a i) (b i) ∧
      ∀ t ∈ Icc (a i) (b i), c i t ∈ CB e p r) :
    x ∈ CB e p r ∧ y ∈ CB e p r ∧ S.CausIn (chartBallSet e (e p) ro) x y :=
  LorentzSpacetimeC2.local_causIn_of_segment_tendsto hcmp
    (isCompact_CB hcmp hr).isClosed (CB_sub_inner hcmp hr) hx hy hc

private theorem exists_tendsto_in_compact {α : Type*} [TopologicalSpace α] {ι : Type*}
    (𝒰 : Ultrafilter ι) {f : ι → α} {K : Set α} (hK : IsCompact K)
    (h : ∀ᶠ i in 𝒰, f i ∈ K) : ∃ z ∈ K, Tendsto f 𝒰 (𝓝 z) := by
  obtain ⟨z, hz, hle⟩ := hK.ultrafilter_le_nhds (𝒰.map f) (by
    rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
    exact h)
  exact ⟨z, hz, by rw [Tendsto, ← Ultrafilter.coe_map]; exact hle⟩

/-- One actual quasi-limit step. Eventually exiting curves have convergent sphere exit points
and their limit vertices admit an actual outer-ball causal connection. No infinite chain or
inextendibility is asserted. The original marked subsegments, rather than the limit connection,
are guaranteed to stay in the compact closed ball. -/
theorem exists_exit_limit (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) {ι : Type*} (𝒰 : Ultrafilter ι)
    {c : ι → ℝ → X} {a b t : ι → ℝ} {y : X}
    (hc : ∀ᶠ i in 𝒰, S.IsPWFutureCausalC2 (c i) (a i) (b i) ∧
      a i ≤ t i ∧ t i ≤ b i)
    (hy : Tendsto (fun i => c i (t i)) 𝒰 (𝓝 y)) (hyO : y ∈ OB e p r)
    (hex : ∀ᶠ i in 𝒰, ∃ s ∈ Icc (t i) (b i), c i s ∉ OB e p r) :
    ∃ (t' : ι → ℝ) (z : X), z ∈ SB e p r ∧
      Tendsto (fun i => c i (t' i)) 𝒰 (𝓝 z) ∧
      (∀ᶠ i in 𝒰, t i < t' i ∧ t' i ≤ b i ∧
        ∀ u ∈ Icc (t i) (t' i), c i u ∈ CB e p r) ∧
      S.CausIn (chartBallSet e (e p) ro) y z ∧ y ≠ z := by
  classical
  have hyOB : ∀ᶠ i in 𝒰, c i (t i) ∈ OB e p r :=
    hy ((isOpen_OB e p r).mem_nhds hyO)
  have hexit : ∀ i, ∃ t' : ℝ,
      ((S.IsPWFutureCausalC2 (c i) (a i) (b i) ∧ a i ≤ t i ∧ t i ≤ b i) ∧
        (∃ s ∈ Icc (t i) (b i), c i s ∉ OB e p r) ∧ c i (t i) ∈ OB e p r) →
      t i < t' ∧ t' ≤ b i ∧ c i t' ∈ SB e p r ∧
        ∀ u ∈ Icc (t i) t', c i u ∈ CB e p r := by
    intro i
    by_cases h : (S.IsPWFutureCausalC2 (c i) (a i) (b i) ∧ a i ≤ t i ∧ t i ≤ b i) ∧
        (∃ s ∈ Icc (t i) (b i), c i s ∉ OB e p r) ∧ c i (t i) ∈ OB e p r
    · obtain ⟨⟨hci, hai, _⟩, ⟨s, hs, hsO⟩, hO⟩ := h
      have hcont : ContinuousOn (c i) (Icc (t i) s) :=
        hci.continuousOn.mono (Icc_subset_Icc hai hs.2)
      obtain ⟨t', ht', hS, hC⟩ := first_exit hcmp hr hs.1 hcont hO hsO
      exact ⟨t', fun _ => ⟨ht'.1, ht'.2.trans hs.2, hS, hC⟩⟩
    · exact ⟨t i, fun h' => absurd h' h⟩
  choose t' ht' using hexit
  have hev : ∀ᶠ i in 𝒰, t i < t' i ∧ t' i ≤ b i ∧ c i (t' i) ∈ SB e p r ∧
      ∀ u ∈ Icc (t i) (t' i), c i u ∈ CB e p r := by
    filter_upwards [hc, hex, hyOB] with i h1 h2 h3 using ht' i ⟨h1, h2, h3⟩
  obtain ⟨z, hzS, hz⟩ := exists_tendsto_in_compact 𝒰 (isCompact_SB hcmp hr)
    (hev.mono fun _ h => h.2.2.1)
  have hsegments : ∀ᶠ i in 𝒰, S.IsPWFutureCausalC2 (c i) (t i) (t' i) ∧
      ∀ u ∈ Icc (t i) (t' i), c i u ∈ CB e p r := by
    filter_upwards [hc, hev] with i hci hevi
    exact ⟨hci.1.restrict hci.2.1 hevi.1 hevi.2.1, hevi.2.2.2⟩
  have hrel := causIn_of_segment_tendsto hcmp hr hy hz hsegments
  refine ⟨t', z, hzS, hz, hev.mono (fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩), hrel.2.2, ?_⟩
  intro heq
  exact not_mem_OB_of_SB hcmp hr hzS (heq ▸ hyO)

end C2ChartBall
end SingularityLab.Geometry
