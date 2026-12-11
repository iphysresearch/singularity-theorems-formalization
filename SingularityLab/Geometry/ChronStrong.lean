import SingularityLab.Geometry.MaxGeodesic

/-!
# SG-03 C1: chronology and null conjugate points imply strong causality (HP 1970, (2.10))

* `JBar = closure {(x,y) | x ≤ y}`; `not_chronological_of_jbar`: `x ≪ y` with `(y,x) ∈ J̄`
  contradicts chronology; `jbar_left`: `x ≤ y`, `(y,z) ∈ J̄ ⇒ (x,z) ∈ J̄`.
* `LCChart.first_exit`, `LCChart.last_entry`: exit/entry points of causal curves on chart spheres.
* `IsMaximalSpacetimeGeodesic.extend`: a geodesic meeting a maximal one with the same data is a
  restriction of it.
* `relT_of_radRho_pos`: positive radial proper time forces a timelike radial vector.
* `jbar_propagate`: along a future null maximal geodesic `β` of a chronological space-time, the
  property `(β t, β s) ∈ J̄` propagates forward in `t`.
* `jbar_initial`: if strong causality fails at `p`, a future null maximal geodesic through `p`
  carries points `β tr`, `β ts` (`ts < 0 < tr`) with `(β tr, β ts) ∈ J̄`.
* `stronglyCausal_of_null_conj` (**(2.10)**): a chronological space-time in which every maximal
  future null geodesic has a pair of conjugate points is strongly causal everywhere.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- The closure of the causal relation. -/
def JBar : Set (X × X) := closure {q : X × X | S.Caus q.1 q.2}

variable {S}

theorem caus_mem_jbar {x y : X} (h : S.Caus x y) : (x, y) ∈ S.JBar := subset_closure h

/-- `x ≪ y` and `(y, x) ∈ J̄` give a closed timelike curve. -/
theorem not_chronological_of_jbar {x y : X} (hxy : S.Chron x y) (hJ : (y, x) ∈ S.JBar) :
    ¬ S.IsChronological := by
  intro hchr
  obtain ⟨U, hU, V, hV, hUV⟩ := S.chron_open hxy
  obtain ⟨⟨y', x'⟩, hmem, hcaus⟩ := mem_closure_iff_nhds.1 hJ (V ×ˢ U) (prod_mem_nhds hV hU)
  exact hchr x' ((hUV x' hmem.2 y' hmem.1).trans_caus hcaus)

/-- `x ≤ y` and `(y,z) ∈ J̄` give `(x,z) ∈ J̄`. -/
theorem jbar_left {x y z : X} (hxy : S.Caus x y) (hJ : (y, z) ∈ S.JBar) : (x, z) ∈ S.JBar := by
  rw [JBar, mem_closure_iff_nhds]
  intro W hW
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hW
  obtain ⟨x', hx'A, hx'x⟩ := S.exists_chron_near_past x A hA
  have hx'y : S.Chron x' y := hx'x.trans_caus hxy
  obtain ⟨U, hU, V, hV, hUV⟩ := S.chron_open hx'y
  obtain ⟨⟨y', z'⟩, hmem, hcaus⟩ := mem_closure_iff_nhds.1 hJ (V ×ˢ B) (prod_mem_nhds hV hB)
  exact ⟨(x', z'), hAB ⟨hx'A, hmem.2⟩,
    ((hUV x' (mem_of_mem_nhds hU) y' hmem.1).trans_caus hcaus).caus⟩

theorem isClosed_jbar : IsClosed S.JBar := isClosed_closure

theorem rev_jbar {x y : X} : (x, y) ∈ S.rev.JBar ↔ (y, x) ∈ S.JBar := by
  have h1 : S.rev.JBar = (Homeomorph.prodComm X X) ⁻¹' S.JBar := by
    simp only [JBar]
    rw [Homeomorph.preimage_closure]
    congr 1
    ext q; simp [rev_caus]
  rw [h1]; rfl

/-- A cluster point of a sequence in a closed set lies in it. -/
theorem mem_of_mapClusterPt {α : Type*} [TopologicalSpace α] {C : Set α} (hC : IsClosed C)
    {u : ℕ → α} {z : α} (hz : MapClusterPt z atTop u) (hu : ∀ n, u n ∈ C) : z ∈ C := by
  by_contra hzC
  have := (mapClusterPt_iff_frequently.1 hz) Cᶜ (hC.isOpen_compl.mem_nhds hzC)
  exact this.exists.elim fun n hn => hn (hu n)

theorem mapClusterPt_prod_left {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {x : ℕ → α} {u : ℕ → β} {p : α} {z : β} (hx : Tendsto x atTop (𝓝 p))
    (hz : MapClusterPt z atTop u) : MapClusterPt (p, z) atTop fun n => (x n, u n) := by
  rw [mapClusterPt_iff_frequently]
  intro W hW
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hW
  exact ((mapClusterPt_iff_frequently.1 hz) B hB |>.and_eventually (hx hA)).mono
    fun n hn => hAB ⟨hn.2, hn.1⟩

/-- **Positive radial proper time** forces a timelike radial vector. -/
theorem LCChart.relT_of_radRho_pos {p : X} (L : S.LCChart p) {x y : X} (hx : x ∈ L.R)
    (h : L.Rel x y) (hpos : 0 < radRho L.D (L.e x) (L.e y)) : L.RelT x y := by
  refine chartT_of_cb (target_of_W L.D (L.mem_ball hx)) h ?_
  by_contra hge
  push Not at hge
  simp only [radRho, Real.sqrt_eq_zero'.2 (by linarith : -((S.metric L.e L.he).g (L.e x)
    (L.D.Φ (L.e x) (L.e y)) (L.D.Φ (L.e x) (L.e y))) ≤ 0)] at hpos
  exact lt_irrefl 0 hpos

/-! ### Exit points on chart spheres -/

namespace LCChart

variable {p : X} (L : S.LCChart p)

/-- The closed chart ball of radius `ρ` around the centre. -/
def CB (ρ : ℝ) : Set X := L.e.symm '' Metric.closedBall (L.e p) ρ
/-- The chart sphere of radius `ρ` around the centre. -/
def SB (ρ : ℝ) : Set X := L.e.symm '' Metric.sphere (L.e p) ρ
/-- The open chart ball of radius `ρ` around the centre. -/
def OB (ρ : ℝ) : Set X := L.e.source ∩ L.e ⁻¹' Metric.ball (L.e p) ρ

theorem closedBall_sub {ρ : ℝ} (hρ : ρ < L.D.r) :
    Metric.closedBall (L.e p) ρ ⊆ L.e.target := fun _ hy =>
  target_of_W L.D (Metric.closedBall_subset_ball hρ hy)

theorem isCompact_CB {ρ : ℝ} (hρ : ρ < L.D.r) : IsCompact (L.CB ρ) :=
  (isCompact_closedBall _ _).image_of_continuousOn (L.e.continuousOn_symm.mono (L.closedBall_sub hρ))

theorem isCompact_SB {ρ : ℝ} (hρ : ρ < L.D.r) : IsCompact (L.SB ρ) :=
  (isCompact_sphere _ _).image_of_continuousOn (L.e.continuousOn_symm.mono
    (Metric.sphere_subset_closedBall.trans (L.closedBall_sub hρ)))

theorem isOpen_OB (ρ : ℝ) : IsOpen (L.OB ρ) :=
  L.e.continuousOn.isOpen_inter_preimage L.e.open_source Metric.isOpen_ball

theorem OB_sub_CB (ρ : ℝ) : L.OB ρ ⊆ L.CB ρ := fun x hx =>
  ⟨L.e x, Metric.ball_subset_closedBall hx.2, L.e.left_inv hx.1⟩

theorem CB_sub_R {ρ : ℝ} (hρ : ρ < L.D.r) : L.CB ρ ⊆ L.R := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨L.e.map_target (L.closedBall_sub hρ hy),
    by rw [mem_preimage, L.e.right_inv (L.closedBall_sub hρ hy)]
       exact Metric.closedBall_subset_ball hρ hy⟩

theorem SB_sub_CB (ρ : ℝ) : L.SB ρ ⊆ L.CB ρ :=
  image_mono Metric.sphere_subset_closedBall

theorem OB_mem_nhds {ρ : ℝ} (hρ : 0 < ρ) : L.OB ρ ∈ 𝓝 p :=
  (L.isOpen_OB ρ).mem_nhds ⟨L.hp, Metric.mem_ball_self hρ⟩

theorem not_mem_OB_of_SB {ρ : ℝ} (hρ : ρ < L.D.r) {x : X} (hx : x ∈ L.SB ρ) : x ∉ L.OB ρ := by
  obtain ⟨y, hy, rfl⟩ := hx
  intro h
  have := h.2
  rw [mem_preimage, L.e.right_inv (L.closedBall_sub hρ (Metric.sphere_subset_closedBall hy))] at this
  exact (Metric.mem_sphere.1 hy).not_lt (Metric.mem_ball.1 this) |>.elim

theorem SB_center_ne {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < L.D.r) {x : X} (hx : x ∈ L.SB ρ) : x ≠ p := by
  rintro rfl
  exact L.not_mem_OB_of_SB hρr hx ⟨L.hp, Metric.mem_ball_self hρ⟩

/-- **First exit.** -/
theorem first_exit {ρ : ℝ} (hρ : ρ < L.D.r) {c : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn c (Icc a b)) (ha : c a ∈ L.OB ρ) (hb : c b ∉ L.OB ρ) :
    ∃ t ∈ Ioc a b, c t ∈ L.SB ρ ∧ ∀ u ∈ Icc a t, c u ∈ L.CB ρ := by
  classical
  set A := {u | u ∈ Icc a b ∧ c u ∉ L.OB ρ}
  have hAne : A.Nonempty := ⟨b, ⟨hab, le_rfl⟩, hb⟩
  have hAc : IsClosed A := by
    have := hc.preimage_isClosed_of_isClosed isClosed_Icc (L.isOpen_OB ρ).isClosed_compl
    have hA : A = Icc a b ∩ c ⁻¹' (L.OB ρ)ᶜ := by ext u; simp [A]
    rw [hA]; exact this
  have hAb : BddBelow A := ⟨a, fun u hu => hu.1.1⟩
  set t := sInf A
  have htA : t ∈ A := hAc.csInf_mem hAne hAb
  have hbefore : ∀ u ∈ Ico a t, c u ∈ L.OB ρ := fun u hu => by
    by_contra h
    exact absurd (csInf_le hAb ⟨⟨hu.1, hu.2.le.trans htA.1.2⟩, h⟩) (not_le.2 hu.2)
  have hat : a < t := lt_of_le_of_ne htA.1.1 fun h => htA.2 (h ▸ ha)
  -- `c t ∈ CB` as a limit from the left
  have htCB : c t ∈ L.CB ρ := by
    have hcl : IsClosed (L.CB ρ) := (L.isCompact_CB hρ).isClosed
    have hcw : ContinuousWithinAt c (Ico a t) t :=
      (hc t htA.1).mono fun u hu => ⟨hu.1, hu.2.le.trans htA.1.2⟩
    have hmem : t ∈ closure (Ico a t) := by
      rw [closure_Ico hat.ne]; exact ⟨hat.le, le_rfl⟩
    have hsub : c '' Ico a t ⊆ L.CB ρ := by
      rintro _ ⟨u, hu, rfl⟩; exact L.OB_sub_CB ρ (hbefore u hu)
    exact hcl.closure_subset_iff.2 hsub (hcw.mem_closure_image hmem)
  refine ⟨t, ⟨hat, htA.1.2⟩, ?_, fun u hu => ?_⟩
  · obtain ⟨y, hy, hyt⟩ := htCB
    show c t ∈ L.e.symm '' Metric.sphere (L.e p) ρ
    refine ⟨y, Metric.mem_sphere.2 (le_antisymm (Metric.mem_closedBall.1 hy) ?_), hyt⟩
    by_contra hlt
    push Not at hlt
    apply htA.2
    refine ⟨hyt ▸ L.e.map_target (L.closedBall_sub hρ hy), ?_⟩
    rw [mem_preimage, ← hyt, L.e.right_inv (L.closedBall_sub hρ hy)]
    exact Metric.mem_ball.2 hlt
  · rcases eq_or_lt_of_le hu.2 with h | h
    · rw [h]; exact htCB
    · exact L.OB_sub_CB ρ (hbefore u ⟨hu.1, h⟩)

/-- **Last entry** (time reversal of `first_exit`). -/
theorem last_entry {ρ : ℝ} (hρ : ρ < L.D.r) {c : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn c (Icc a b)) (ha : c a ∉ L.OB ρ) (hb : c b ∈ L.OB ρ) :
    ∃ t ∈ Ico a b, c t ∈ L.SB ρ ∧ ∀ u ∈ Icc t b, c u ∈ L.CB ρ := by
  have hc' : ContinuousOn (fun u => c (-u)) (Icc (-b) (-a)) :=
    hc.comp (continuous_neg.continuousOn) fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  obtain ⟨t, ht, hS, hC⟩ := L.first_exit hρ (neg_le_neg hab) hc' (by simpa using hb)
    (by simpa using ha)
  refine ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, hS, fun u hu => ?_⟩
  have := hC (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  simpa using this

end LCChart

/-! ### Maximal geodesics: extension -/

theorem IsMaximalSpacetimeGeodesic.extend {G : ℝ → X} {D : Set ℝ}
    (hG : S.IsMaximalSpacetimeGeodesic G D) {ψ : ℝ → X} {J : Set ℝ}
    (hψ : S.IsSpacetimeGeodesic ψ J) {t₂ : ℝ} (ht₂J : t₂ ∈ J) (ht₂ : t₂ ∈ D) (hx : ψ t₂ = G t₂)
    (hvel : vel (E := E) ψ t₂ = vel G t₂) : J ⊆ D ∧ EqOn ψ G J := by
  classical
  have hagree := (hψ.eqOn S hG.1 ht₂J ht₂ hx hvel).1
  set ψ' : ℝ → X := fun t => if t ∈ D then G t else ψ t
  have hψ'D : EqOn G ψ' D := fun t ht => by simp [ψ', ht]
  have hψ'J : EqOn ψ' ψ J := fun t ht => by
    by_cases h : t ∈ D
    · simp only [ψ', h, if_true]; exact (hagree ⟨ht, h⟩).symm
    · simp [ψ', h]
  have hgeo : S.IsSpacetimeGeodesic ψ' (D ∪ J) := by
    refine ⟨hG.1.1.union hψ.1, IsPreconnected.union t₂ ht₂ ht₂J hG.1.2.1 hψ.2.1,
      ⟨t₂, Or.inr ht₂J⟩, fun t ht => ?_⟩
    rcases ht with ht | ht
    · obtain ⟨e, he, K, htK, hKI, hKe, hK⟩ :=
        (hG.1.congr_mono S hG.1.1 hG.1.2.1 hG.1.2.2.1 subset_rfl hψ'D).2.2.2 t ht
      exact ⟨e, he, K, htK, hKI.trans subset_union_left, hKe, hK⟩
    · obtain ⟨e, he, K, htK, hKJ, hKe, hK⟩ :=
        (hψ.congr_mono S hψ.1 hψ.2.1 hψ.2.2.1 subset_rfl fun r hr => (hψ'J hr).symm).2.2.2 t ht
      exact ⟨e, he, K, htK, hKJ.trans subset_union_right, hKe, hK⟩
  have hsub := hG.2 ψ' (D ∪ J) hgeo subset_union_left hψ'D
  refine ⟨subset_union_right.trans hsub, fun t ht => ?_⟩
  exact hagree ⟨ht, hsub (Or.inr ht)⟩

theorem mem_of_mapClusterPt' {α : Type*} [TopologicalSpace α] {C : Set α} (hC : IsClosed C)
    {u : ℕ → α} {z : α} (hz : MapClusterPt z atTop u) (hu : ∀ᶠ n in atTop, u n ∈ C) : z ∈ C := by
  by_contra hzC
  have := (mapClusterPt_iff_frequently.1 hz) Cᶜ (hC.isOpen_compl.mem_nhds hzC)
  obtain ⟨n, hn1, hn2⟩ := (this.and_eventually hu).exists
  exact hn1 hn2

theorem mapClusterPt_fst {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {u : ℕ → α × β} {z : α × β} (hz : MapClusterPt z atTop u) :
    MapClusterPt z.1 atTop fun n => (u n).1 := by
  rw [mapClusterPt_iff_frequently] at hz ⊢
  intro A hA
  exact (hz (A ×ˢ univ) (prod_mem_nhds hA univ_mem)).mono fun n hn => hn.1

theorem mapClusterPt_snd {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {u : ℕ → α × β} {z : α × β} (hz : MapClusterPt z atTop u) :
    MapClusterPt z.2 atTop fun n => (u n).2 := by
  rw [mapClusterPt_iff_frequently] at hz ⊢
  intro A hA
  exact (hz (univ ×ˢ A) (prod_mem_nhds univ_mem hA)).mono fun n hn => hn.2

theorem mapClusterPt_prod_right {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {x : ℕ → α} {u : ℕ → β} {p : α} {z : β} (hx : Tendsto x atTop (𝓝 p))
    (hz : MapClusterPt z atTop u) : MapClusterPt (z, p) atTop fun n => (u n, x n) := by
  rw [mapClusterPt_iff_frequently]
  intro W hW
  obtain ⟨B, hB, A, hA, hAB⟩ := mem_nhds_prod_iff.1 hW
  exact ((mapClusterPt_iff_frequently.1 hz) B hB |>.and_eventually (hx hA)).mono
    fun n hn => hAB ⟨hn.1, hn.2⟩

/-- A future causal geodesic segment gives a causal relation. -/
theorem caus_geodesic {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ I) (hC : ∀ t ∈ Icc a b, S.CCone (γ t) (vel γ t)) :
    S.Caus (γ a) (γ b) :=
  (causLen_geodesic hγ hab hsub hC).caus

/-- The shifted copy of a piece (`u ↦ γ (u + m)`). -/
theorem IsPiece.shift {K : X → E → Prop} {γ : ℝ → X} {a b : ℝ} (h : IsPiece K γ a b) (m : ℝ)
    (hK : ∀ x v (l : ℝ), 0 < l → K x v → K x (l • v)) :
    IsPiece K (fun u => γ (u + m)) (a - m) (b - m) := by
  have := h.comp_affine hK (l := 1) (m := m) one_pos
  simpa using this

theorem vel_shift (σ : ℝ → X) (m t : ℝ) :
    vel (E := E) (fun u => σ (u + m)) t = vel σ (t + m) := by
  have := vel_comp_affine (E := E) σ 1 m t
  simpa using this

/-- **Propagation along a null maximal geodesic.** -/
theorem jbar_propagate (hchr : S.IsChronological) {G : ℝ → X} {D : Set ℝ}
    (hG : S.IsMaximalSpacetimeGeodesic G D) (hC : ∀ t ∈ D, S.CCone (G t) (vel G t))
    {s t : ℝ} (hs : s ∈ D) (ht : t ∈ D) (hst : s < t) (hJ : (G t, G s) ∈ S.JBar) :
    ∃ δ > 0, t + δ ∈ D ∧ ∀ t' ∈ Icc t (t + δ), (G t', G s) ∈ S.JBar := by
  classical
  have hGg := hG.1
  have hDc := hGg.2.1
  have hsubD : ∀ {a b}, a ∈ D → b ∈ D → Icc a b ⊆ D := fun ha hb => hDc.Icc_subset ha hb
  have hcausG : ∀ {a b}, a ∈ D → b ∈ D → a ≤ b → S.Caus (G a) (G b) := fun ha hb hab =>
    caus_geodesic hGg hab (hsubD ha hb) fun u hu => hC u (hsubD ha hb hu)
  have hscale : ∀ (x : X) (v : E) (l : ℝ), 0 < l → S.CCone x v → S.CCone x (l • v) :=
    fun _ _ _ hl hv => hv.smul S hl
  -- a left segment `[t - ε, t]` inside `D` and after `s`
  obtain ⟨ε, hε, hεD, hεs⟩ : ∃ ε > 0, t - ε ∈ D ∧ s < t - ε :=
    ⟨(t - s) / 2, by linarith, hsubD hs ht ⟨by linarith, by linarith⟩, by linarith⟩
  have hpieceG : IsPiece S.CCone G (t - ε) t :=
    hGg.isPiece S (by linarith) (hsubD hεD ht) fun u hu => hC u (hsubD hεD ht hu)
  have hcorner : ∀ {γ₂ : ℝ → X} {b₂ : ℝ}, IsPiece S.CCone γ₂ t b₂ → γ₂ t = G t →
      (∀ c : ℝ, 0 < c → vel (E := E) γ₂ t ≠ c • vel G t) →
      ∃ a' ∈ Ico (t - ε) t, ∃ b' ∈ Ioc t b₂, S.Chron (G a') (γ₂ b') := by
    intro γ₂ b₂ h₂ hj hnot
    obtain ⟨a', ha', b', hb', L', hxR, hyR, hrel, hstrict⟩ :=
      corner_improve hpieceG h₂ hj.symm hnot
    have h1 := S.pw_properTime_nonneg (PW.piece _ (hpieceG.restrict ha'.1 ha'.2 le_rfl)
      fun _ _ => rfl : S.IsCausalCurve G a' t)
    have h2 := S.pw_properTime_nonneg (PW.piece _ (h₂.restrict le_rfl hb'.1 hb'.2)
      fun _ _ => rfl : S.IsCausalCurve γ₂ t b')
    exact ⟨a', ha', b', hb', L'.chron_of_relT hxR hyR
      (L'.relT_of_radRho_pos hxR hrel (by linarith))⟩
  by_cases hloop : G t = G s
  · by_cases hal : ∃ c : ℝ, 0 < c ∧ vel (E := E) G s = c • vel G t
    · -- smooth closed loop: points after `t` are `≤ G s`
      obtain ⟨c, hc, hceq⟩ := hal
      have hψg := hGg.comp_affine S (inv_ne_zero hc.ne') (s - c⁻¹ * t)
      have he : ∀ u, c⁻¹ * u + (s - c⁻¹ * t) = s + c⁻¹ * (u - t) := fun u => by ring
      have hTmem : t ∈ (fun u => c⁻¹ * u + (s - c⁻¹ * t)) ⁻¹' D := by
        show c⁻¹ * t + (s - c⁻¹ * t) ∈ D; rw [he, sub_self, mul_zero, add_zero]; exact hs
      have hψx : G (c⁻¹ * t + (s - c⁻¹ * t)) = G t := by
        rw [he, sub_self, mul_zero, add_zero, hloop]
      have hψv : vel (E := E) (fun u => G (c⁻¹ * u + (s - c⁻¹ * t))) t = vel G t := by
        rw [vel_comp_affine, he, sub_self, mul_zero, add_zero, hceq, smul_smul,
          inv_mul_cancel₀ hc.ne', one_smul]
      obtain ⟨hJD, hEq⟩ := hG.extend hψg hTmem ht hψx hψv
      obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.1 hψg.1 t hTmem
      set δ := min (δ₁ / 2) (c * (t - s))
      have hδ : 0 < δ := lt_min (by linarith) (mul_pos hc (sub_pos.2 hst))
      have hmem : ∀ t' ∈ Icc t (t + δ), t' ∈ (fun u => c⁻¹ * u + (s - c⁻¹ * t)) ⁻¹' D :=
        fun t' ht' => hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [ht'.1, ht'.2, min_le_left (δ₁ / 2) (c * (t - s))])
      refine ⟨δ, hδ, hJD (hmem (t + δ) ⟨by linarith, le_rfl⟩), fun t' ht' => ?_⟩
      have h1 : G t' = G (s + c⁻¹ * (t' - t)) := by
        rw [← hEq (hmem t' ht')]; simp only [he]
      have hu1 : s ≤ s + c⁻¹ * (t' - t) := by
        have : 0 ≤ c⁻¹ * (t' - t) := mul_nonneg (inv_nonneg.2 hc.le) (by linarith [ht'.1])
        linarith
      have hu2 : s + c⁻¹ * (t' - t) ≤ t := by
        have h3 : c⁻¹ * (t' - t) ≤ c⁻¹ * (c * (t - s)) :=
          mul_le_mul_of_nonneg_left (by linarith [ht'.2, min_le_right (δ₁ / 2) (c * (t - s))])
            (inv_nonneg.2 hc.le)
        rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h3
        linarith
      have hu : s + c⁻¹ * (t' - t) ∈ D := hsubD hs ht ⟨hu1, hu2⟩
      rw [h1]
      exact caus_mem_jbar (hloop ▸ hcausG hu ht hu2)
    · -- corner at the loop point: a closed timelike curve
      push Not at hal
      exfalso
      set ε₂ := (t - ε - s) / 2
      have hε₂ : 0 < ε₂ := by simp only [ε₂]; linarith
      have hsε₂ : s + ε₂ ∈ D := hsubD hs ht ⟨by linarith, by simp only [ε₂]; linarith⟩
      have hshift := (hGg.isPiece S (show s < s + ε₂ by linarith) (hsubD hs hsε₂)
        fun u hu => hC u (hsubD hs hsε₂ hu)).shift (s - t) hscale
      rw [show s - (s - t) = t by ring, show s + ε₂ - (s - t) = t + ε₂ by ring] at hshift
      obtain ⟨a', ha', b', hb', hch⟩ := hcorner hshift (by simp [hloop])
        (fun c hc heq => by
          rw [vel_shift, show t + (s - t) = s by ring] at heq
          exact hal c hc heq)
      have hb'D : b' + (s - t) ∈ D :=
        hsubD hs hsε₂ ⟨by linarith [hb'.1], by linarith [hb'.2]⟩
      have hb's : b' + (s - t) ≤ a' := by simp only [ε₂] at hb'; linarith [hb'.2, ha'.1]
      have hcaus := hcausG hb'D (hsubD hεD ht ⟨ha'.1, ha'.2.le⟩) hb's
      exact hchr _ (hch.trans_caus hcaus)
  · -- the main case: exit points on a small chart sphere around `G t`
    obtain ⟨L⟩ := S.exists_lcChart (G t)
    obtain ⟨ρ, hρ0, hρr, hsnot⟩ : ∃ ρ > 0, ρ < L.D.r ∧ G s ∉ L.CB ρ := by
      by_cases hsrc : G s ∈ L.e.source
      · have hne : L.e (G s) ≠ L.e (G t) := fun h => hloop (L.e.injOn L.hp hsrc h.symm)
        set d := dist (L.e (G s)) (L.e (G t))
        have hd : 0 < d := dist_pos.2 hne
        have hρr : min (L.D.r / 2) (d / 2) < L.D.r :=
          lt_of_le_of_lt (min_le_left _ _) (half_lt_self L.D.r_pos)
        refine ⟨min (L.D.r / 2) (d / 2), lt_min (half_pos L.D.r_pos) (half_pos hd), hρr, ?_⟩
        rintro ⟨y, hy, hys⟩
        have hyt := L.closedBall_sub hρr hy
        have hey : L.e (G s) = y := by rw [← hys, L.e.right_inv hyt]
        have h3 := Metric.mem_closedBall.1 hy
        have hdy : d = dist y (L.e (G t)) := by simp only [d, hey]
        linarith [min_le_right (L.D.r / 2) (d / 2)]
      · refine ⟨L.D.r / 2, half_pos L.D.r_pos, half_lt_self L.D.r_pos, fun h => hsrc ?_⟩
        obtain ⟨y, hy, hys⟩ := h
        rw [← hys]; exact L.e.map_target (L.closedBall_sub (half_lt_self L.D.r_pos) hy)
    -- sequences from `(G t, G s) ∈ J̄`
    obtain ⟨q, hqC, hqlim⟩ := mem_closure_iff_seq_limit.1 hJ
    have hq1 : Tendsto (fun n => (q n).1) atTop (𝓝 (G t)) := (continuous_fst.tendsto _).comp hqlim
    have hq2 : Tendsto (fun n => (q n).2) atTop (𝓝 (G s)) := (continuous_snd.tendsto _).comp hqlim
    have hev1 : ∀ᶠ n in atTop, (q n).1 ∈ L.OB ρ := hq1 (L.OB_mem_nhds hρ0)
    have hev2 : ∀ᶠ n in atTop, (q n).2 ∉ L.CB ρ :=
      hq2 ((L.isCompact_CB hρr).isClosed.isOpen_compl.mem_nhds hsnot)
    -- exit points
    have hexit : ∀ n, ∃ u : X, (q n).1 ∈ L.OB ρ → (q n).2 ∉ L.CB ρ →
        u ∈ L.SB ρ ∧ L.Rel (q n).1 u ∧ S.Caus u (q n).2 := by
      intro n
      by_cases h : (q n).1 ∈ L.OB ρ ∧ (q n).2 ∉ L.CB ρ
      · obtain ⟨h1, h2⟩ := h
        rcases hqC n with heq | ⟨κ, a₀, b₀, hκ, hκa, hκb⟩
        · exact absurd (heq ▸ L.OB_sub_CB ρ h1) h2
        obtain ⟨u, hu, huS, huC⟩ := L.first_exit hρr hκ.lt.le hκ.continuousOn (hκa ▸ h1)
          (fun h' => h2 (hκb ▸ L.OB_sub_CB ρ h'))
        have hR : ∀ v ∈ Icc a₀ u, κ v ∈ L.R := fun v hv => L.CB_sub_R hρr (huC v hv)
        have hx : (q n).1 ∈ L.R := hκa ▸ hR a₀ ⟨le_rfl, hu.1.le⟩
        obtain ⟨hrel, -, -⟩ := L.causal_curve hx (hκ.restrict le_rfl hu.1 hu.2) hR
          (by rw [hκa]; exact L.rel_self hx)
        refine ⟨κ u, fun _ _ => ⟨huS, hrel, ?_⟩⟩
        rw [← hκb]; exact (causLen_restrict hκ hu.1.le hu.2 le_rfl).caus
      · exact ⟨G t, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose u hu using hexit
    have hevu : ∀ᶠ n in atTop, u n ∈ L.SB ρ ∧ L.Rel (q n).1 (u n) ∧ S.Caus (u n) (q n).2 ∧
        (q n).1 ∈ L.OB ρ :=
      (hev1.and hev2).mono fun n hn => ⟨(hu n hn.1 hn.2).1, (hu n hn.1 hn.2).2.1,
        (hu n hn.1 hn.2).2.2, hn.1⟩
    obtain ⟨us, husS, hus⟩ := (L.isCompact_SB hρr).exists_mapClusterPt (f := atTop)
      (u := u) (by
        rw [le_principal_iff, mem_map]
        exact Filter.mem_of_superset hevu fun n hn => hn.1)
    -- the limit relations
    have hrel : L.Rel (G t) us := by
      have hcl := L.isClosed_rel (L.isCompact_CB hρr).isClosed (L.CB_sub_R hρr)
      have := mem_of_mapClusterPt' hcl (mapClusterPt_prod_left hq1 hus)
        (hevu.mono fun n hn => ⟨L.OB_sub_CB ρ hn.2.2.2, L.SB_sub_CB ρ hn.1, hn.2.1⟩)
      exact this.2.2
    have hJ' : (us, G s) ∈ S.JBar :=
      mem_of_mapClusterPt' isClosed_jbar (mapClusterPt_prod_right hq2 hus)
        (hevu.mono fun n hn => caus_mem_jbar hn.2.2.1)
    have husR : us ∈ L.R := L.CB_sub_R hρr (L.SB_sub_CB ρ husS)
    have hpR : G t ∈ L.R := L.mem_R_self
    have hus_ne : us ≠ G t := L.SB_center_ne hρ0 hρr husS
    have hsC : S.Caus (G s) (G t) := hcausG hs ht hst.le
    -- not timelike
    have hnotT : ¬ L.RelT (G t) us := fun hT =>
      not_chronological_of_jbar (hsC.trans_chron (L.chron_of_relT hpR husR hT)) hJ' hchr
    -- the radial geodesic from `G t` to `us`
    obtain ⟨hρg, hρsub, hρ0', hρ1, -, hρval⟩ := L.radial_geodesic hpR husR
    obtain ⟨ρu, hρdef⟩ : ∃ ρu, ρu = L.radialCurve (G t) us := ⟨_, rfl⟩
    rw [← hρdef] at hρg hρ0' hρ1 hρval
    obtain ⟨J, hJdef⟩ : ∃ J, J = ((S.metric L.e L.he).maxG
        (L.e (G t), L.D.Φ (L.e (G t)) (L.e us))).2 := ⟨_, rfl⟩
    rw [← hJdef] at hρg hρsub hρval
    have hJ0 : (0 : ℝ) ∈ J := hρsub ⟨le_rfl, zero_le_one⟩
    have hJ1 : (1 : ℝ) ∈ J := hρsub ⟨zero_le_one, le_rfl⟩
    have hw0 : L.D.Φ (L.e (G t)) (L.e us) ≠ 0 := by
      intro h0
      have hxU := L.D.mem_U (L.D.ball_r_sub (L.mem_ball hpR))
      have := L.D.exp_Φ _ (L.mem_ball hpR) _ (L.mem_ball husR)
      rw [h0, LorentzMetric.expC_zero hxU] at this
      exact hus_ne (L.e.injOn husR.1 hpR.1 this.symm)
    have hρC0 : S.CCone (ρu 0) (vel ρu 0) := by
      have hcd := hρg.curveDiffAt S hJ0
      have hsrc := (hρval 0 hJ0).1
      rw [S.cCone_vel_iff_chart hcd L.he hsrc]
      have hev : (fun v => L.e (ρu v)) =ᶠ[𝓝 0] fun v =>
          (S.metric L.e L.he).expC (L.e (G t)) (v • L.D.Φ (L.e (G t)) (L.e us)) :=
        Filter.mem_of_superset (hρg.1.mem_nhds hJ0) fun v hv => (hρval v hv).2
      have hfl := L.D.flowDom_Φ (L.mem_ball hpR) (L.mem_ball husR)
      have hfl0 := LorentzMetric.flowDom_smul hfl ⟨le_rfl, zero_le_one⟩
      rw [hev.deriv_eq, (LorentzMetric.hasDerivAt_radial hfl0).deriv, zero_smul,
        LorentzMetric.fderiv_expC_zero (hfl.1), hρ0']
      exact chartC_of_cb (target_of_W L.D (L.mem_ball hpR)) hrel hw0
    have hρC : ∀ v ∈ J, S.CCone (ρu v) (vel ρu v) := fun v hv => hρg.cCone_const S hJ0 hρC0 v hv
    -- alignment
    have hshift := (hρg.isPiece S zero_lt_one hρsub fun v hv => hρC v (hρsub hv)).shift (-t) hscale
    rw [show (0 : ℝ) - -t = t by ring, show (1 : ℝ) - -t = t + 1 by ring] at hshift
    have hal : ∃ c : ℝ, 0 < c ∧ vel (E := E) ρu 0 = c • vel G t := by
      by_contra hnot
      push Not at hnot
      obtain ⟨a', ha', b', hb', hch⟩ := hcorner hshift (by simp [hρ0'])
        (fun c hc heq => by
          rw [vel_shift, add_neg_cancel] at heq
          exact hnot c hc heq)
      have hsa : S.Caus (G s) (G a') := hcausG hs (hsubD hεD ht ⟨ha'.1, ha'.2.le⟩)
        (by linarith [ha'.1])
      have hbu : S.Caus (ρu (b' + -t)) us := by
        rw [← hρ1]
        exact caus_geodesic hρg (by linarith [hb'.2]) (hρg.2.1.Icc_subset
          (hρsub ⟨by linarith [hb'.1], by linarith [hb'.2]⟩) hJ1) fun v hv => hρC v
            (hρg.2.1.Icc_subset (hρsub ⟨by linarith [hb'.1], by linarith [hb'.2]⟩) hJ1 hv)
      exact not_chronological_of_jbar ((hsa.trans_chron hch).trans_caus hbu) hJ' hchr
    obtain ⟨c, hc, hceq⟩ := hal
    -- the radial geodesic continues `G`
    have hψg := hρg.comp_affine S (inv_ne_zero hc.ne') (-(c⁻¹ * t))
    have hTmem : t ∈ (fun v => c⁻¹ * v + -(c⁻¹ * t)) ⁻¹' J := by
      show c⁻¹ * t + -(c⁻¹ * t) ∈ J; rw [add_neg_cancel]; exact hJ0
    have hT'mem : t + c ∈ (fun v => c⁻¹ * v + -(c⁻¹ * t)) ⁻¹' J := by
      show c⁻¹ * (t + c) + -(c⁻¹ * t) ∈ J
      rw [show c⁻¹ * (t + c) + -(c⁻¹ * t) = 1 by field_simp; ring]; exact hJ1
    have hψx : ρu (c⁻¹ * t + -(c⁻¹ * t)) = G t := by rw [add_neg_cancel, hρ0']
    have hψv : vel (E := E) (fun v => ρu (c⁻¹ * v + -(c⁻¹ * t))) t = vel G t := by
      rw [vel_comp_affine, add_neg_cancel, hceq, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    obtain ⟨hsub', hEqψ⟩ := hG.extend hψg hTmem ht hψx hψv
    have hT'd : t + c ∈ D := hsub' hT'mem
    have hGT' : G (t + c) = us := by
      rw [← hEqψ hT'mem]; simp only
      rw [show c⁻¹ * (t + c) + -(c⁻¹ * t) = 1 by field_simp; ring, hρ1]
    refine ⟨c, hc, hT'd, fun t' ht' => ?_⟩
    have hcaus := hcausG (hsubD ht hT'd ⟨ht'.1, ht'.2⟩) hT'd ht'.2
    rw [hGT'] at hcaus
    exact jbar_left hcaus hJ'

/-- **Initial step**: failure of strong causality at `p` produces a future null maximal geodesic
through `p` with points `G tr`, `G ts` (`ts < 0 < tr`) such that `(G tr, G ts) ∈ J̄`. -/
theorem jbar_initial (hchr : S.IsChronological) {p : X} (hfail : ¬ S.StronglyCausalAt p) :
    ∃ (G : ℝ → X) (D : Set ℝ) (ts tr : ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ (∀ t ∈ D, S.gA G (vel G) (vel G) t = 0) ∧
      ts ∈ D ∧ tr ∈ D ∧ ts < 0 ∧ 0 < tr ∧ G 0 = p ∧ (G tr, G ts) ∈ S.JBar := by
  classical
  simp only [StronglyCausalAt, not_forall, not_exists, not_and, exists_prop] at hfail
  obtain ⟨U, hU, hfail⟩ := hfail
  obtain ⟨L⟩ := S.exists_lcChart p
  have hpt : L.e p ∈ L.e.target := L.e.map_source L.hp
  -- a closed chart ball inside `U`
  obtain ⟨ρ, hρ0, hρr, hCBU⟩ : ∃ ρ > 0, ρ < L.D.r ∧ L.CB ρ ⊆ U := by
    have hpre : L.e.symm ⁻¹' U ∈ 𝓝 (L.e p) :=
      (L.e.continuousAt_symm hpt).preimage_mem_nhds (by rw [L.e.left_inv L.hp]; exact hU)
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hpre
    refine ⟨min ε (L.D.r / 2), lt_min hε (half_pos L.D.r_pos),
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self L.D.r_pos), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hball (Metric.closedBall_subset_closedBall (min_le_left _ _) hy)
  have hOBU : L.OB ρ ⊆ U := (L.OB_sub_CB ρ).trans hCBU
  -- the violating curves
  have hcurves : ∀ n : ℕ, ∃ (c : ℝ → X) (a b t' : ℝ), S.IsCausalCurve c a b ∧
      c a ∈ L.OB (ρ / (n + 2)) ∧ c b ∈ L.OB (ρ / (n + 2)) ∧ t' ∈ Icc a b ∧ c t' ∉ L.OB ρ := by
    intro n
    have hsub : L.OB (ρ / (n + 2)) ⊆ U := fun x hx => hOBU ⟨hx.1, Metric.ball_subset_ball
      (div_le_self hρ0.le (by linarith [n.cast_nonneg (α := ℝ)])) hx.2⟩
    obtain ⟨c, a, b, hc, ha, hb, t', ht', hout⟩ :=
      hfail (L.OB (ρ / (n + 2))) (L.OB_mem_nhds (by positivity)) hsub
    exact ⟨c, a, b, t', hc, ha, hb, ht', fun h => hout (hOBU h)⟩
  choose c a b t' hc ha hb ht' hout using hcurves
  have hsmall : ∀ n : ℕ, L.OB (ρ / (n + 2)) ⊆ L.OB ρ := fun n x hx => ⟨hx.1,
    Metric.ball_subset_ball (div_le_self hρ0.le (by linarith [n.cast_nonneg (α := ℝ)])) hx.2⟩
  -- exits and entries
  have hex : ∀ n, ∃ te tl, te ∈ Ioc (a n) (t' n) ∧ tl ∈ Ico (t' n) (b n) ∧
      c n te ∈ L.SB ρ ∧ c n tl ∈ L.SB ρ ∧ (∀ u ∈ Icc (a n) te, c n u ∈ L.CB ρ) ∧
      ∀ u ∈ Icc tl (b n), c n u ∈ L.CB ρ := by
    intro n
    have hcc := (hc n).continuousOn
    obtain ⟨te, hte, hteS, hteC⟩ := L.first_exit hρr (ht' n).1
      (hcc.mono (Icc_subset_Icc le_rfl (ht' n).2)) (hsmall n (ha n)) (hout n)
    obtain ⟨tl, htl, htlS, htlC⟩ := L.last_entry hρr (ht' n).2
      (hcc.mono (Icc_subset_Icc (ht' n).1 le_rfl)) (hout n) (hsmall n (hb n))
    exact ⟨te, tl, hte, htl, hteS, htlS, hteC, htlC⟩
  choose te tl hte htl hteS htlS hteC htlC using hex
  have hR : ∀ {x}, x ∈ L.CB ρ → x ∈ L.R := fun hx => L.CB_sub_R hρr hx
  -- the local relations along the curves
  have hrelr : ∀ n, L.Rel (c n (a n)) (c n (te n)) := fun n => by
    have hx := hR (L.OB_sub_CB ρ (hsmall n (ha n)))
    exact (L.causal_curve hx ((hc n).restrict le_rfl (hte n).1 ((hte n).2.trans (ht' n).2))
      (fun u hu => hR (hteC n u hu)) (L.rel_self hx)).1
  have hrels : ∀ n, L.Rel (c n (tl n)) (c n (b n)) := fun n => by
    have hx := hR (htlC n (tl n) ⟨le_rfl, (htl n).2.le⟩)
    exact (L.causal_curve hx ((hc n).restrict ((ht' n).1.trans (htl n).1) (htl n).2 le_rfl)
      (fun u hu => hR (htlC n u hu)) (L.rel_self hx)).1
  have hcausrs : ∀ n, S.Caus (c n (te n)) (c n (tl n)) := fun n =>
    (causLen_restrict (hc n) (hte n).1.le ((hte n).2.trans (htl n).1) (htl n).2.le).caus
  -- convergence of the end points
  have hlim : ∀ {x : ℕ → X}, (∀ n : ℕ, x n ∈ L.OB (ρ / ((n : ℝ) + 2))) →
      Tendsto x atTop (𝓝 p) := by
    intro x hx
    have he : Tendsto (fun n => L.e (x n)) atTop (𝓝 (L.e p)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (ρ / ε)
      refine ⟨N, fun n hn => ?_⟩
      have h1 := Metric.mem_ball.1 (hx n).2
      have h2 : ρ / ((n : ℝ) + 2) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h4 : ρ < ε * N := by rwa [div_lt_iff₀ hε, mul_comm] at hN
        have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
        have h5 : ε * N ≤ ε * n := mul_le_mul_of_nonneg_left hn' hε.le
        have h6 : ε * (n : ℝ) < ε * (n + 2) := mul_lt_mul_of_pos_left (by linarith) hε
        linarith
      linarith
    have := ((L.e.continuousAt_symm hpt).tendsto.comp he)
    rw [L.e.left_inv L.hp] at this
    refine this.congr fun n => ?_
    simp [L.e.left_inv (hx n).1]
  have hxlim := hlim ha
  have hylim := hlim hb
  -- cluster points on the sphere
  obtain ⟨rs, hrsS, hrs⟩ := ((L.isCompact_SB hρr).prod (L.isCompact_SB hρr)).exists_mapClusterPt
    (f := atTop) (u := fun n => (c n (te n), c n (tl n)))
    (by
      rw [le_principal_iff, mem_map]
      exact Filter.Eventually.of_forall (fun n => ⟨hteS n, htlS n⟩))
  set r := rs.1
  set s₀ := rs.2
  have hrS : r ∈ L.SB ρ := hrsS.1
  have hsS : s₀ ∈ L.SB ρ := hrsS.2
  have hcl := L.isClosed_rel (L.isCompact_CB hρr).isClosed (L.CB_sub_R hρr)
  have hpr : L.Rel p r := (mem_of_mapClusterPt hcl (mapClusterPt_prod_left hxlim
    (mapClusterPt_fst hrs)) fun n => ⟨L.OB_sub_CB ρ (hsmall n (ha n)), hteC n _
      ⟨(hte n).1.le, le_rfl⟩, hrelr n⟩).2.2
  have hsp : L.Rel s₀ p := (mem_of_mapClusterPt hcl (mapClusterPt_prod_right hylim
    (mapClusterPt_snd hrs)) fun n => ⟨htlC n _ ⟨le_rfl, (htl n).2.le⟩,
      L.OB_sub_CB ρ (hsmall n (hb n)), hrels n⟩).2.2
  have hJrs : (r, s₀) ∈ S.JBar :=
    mem_of_mapClusterPt isClosed_jbar hrs fun n => caus_mem_jbar (hcausrs n)
  have hpR : p ∈ L.R := L.mem_R_self
  have hrR : r ∈ L.R := hR (L.SB_sub_CB ρ hrS)
  have hsR : s₀ ∈ L.R := hR (L.SB_sub_CB ρ hsS)
  have hrp : r ≠ p := L.SB_center_ne hρ0 hρr hrS
  have hsp' : s₀ ≠ p := L.SB_center_ne hρ0 hρr hsS
  -- the chronological conclusion to be excluded
  have hkey : ¬ S.Chron s₀ r := fun h => not_chronological_of_jbar h hJrs hchr
  have hsC : S.Caus s₀ p := L.caus_of_rel hsR hpR hsp
  have hpC : S.Caus p r := L.caus_of_rel hpR hrR hpr
  have hnT1 : ¬ L.RelT p r := fun hT => hkey (hsC.trans_chron (L.chron_of_relT hpR hrR hT))
  have hnT2 : ¬ L.RelT s₀ p := fun hT => hkey ((L.chron_of_relT hsR hpR hT).trans_caus hpC)
  -- radial geodesics
  obtain ⟨hgr, hrsub, hr0, hr1, hrlen, hrval⟩ := L.radial_geodesic hpR hrR
  obtain ⟨hgs, hssub, hs0, hs1, -, hsval⟩ := L.radial_geodesic hsR hpR
  obtain ⟨ρr, hρrdef⟩ : ∃ f, f = L.radialCurve p r := ⟨_, rfl⟩
  obtain ⟨ρs, hρsdef⟩ : ∃ f, f = L.radialCurve s₀ p := ⟨_, rfl⟩
  rw [← hρrdef] at hgr hr0 hr1 hrlen hrval
  rw [← hρsdef] at hgs hs0 hs1 hsval
  obtain ⟨Jr, hJrdef⟩ : ∃ J, J = ((S.metric L.e L.he).maxG (L.e p, L.D.Φ (L.e p) (L.e r))).2 :=
    ⟨_, rfl⟩
  obtain ⟨Js, hJsdef⟩ : ∃ J, J = ((S.metric L.e L.he).maxG (L.e s₀, L.D.Φ (L.e s₀) (L.e p))).2 :=
    ⟨_, rfl⟩
  rw [← hJrdef] at hgr hrsub hrval
  rw [← hJsdef] at hgs hssub hsval
  have hJr0 : (0 : ℝ) ∈ Jr := hrsub ⟨le_rfl, zero_le_one⟩
  have hJs0 : (0 : ℝ) ∈ Js := hssub ⟨le_rfl, zero_le_one⟩
  have hJs1 : (1 : ℝ) ∈ Js := hssub ⟨zero_le_one, le_rfl⟩
  have hJr1 : (1 : ℝ) ∈ Jr := hrsub ⟨zero_le_one, le_rfl⟩
  -- causal velocities of the radial geodesics
  have hrad_cone : ∀ {x y : X} {f : ℝ → X} {J : Set ℝ}, x ∈ L.R → y ∈ L.R → y ≠ x → L.Rel x y →
      S.IsSpacetimeGeodesic f J → (0 : ℝ) ∈ J → f 0 = x →
      (∀ v ∈ J, f v ∈ L.e.source ∧ L.e (f v) =
        (S.metric L.e L.he).expC (L.e x) (v • L.D.Φ (L.e x) (L.e y))) →
      ∀ v ∈ J, S.CCone (f v) (vel f v) := by
    intro x y f J hx hy hyx hrel hg hJ0 hf0 hval
    have hw0 : L.D.Φ (L.e x) (L.e y) ≠ 0 := by
      intro h0
      have hxU := L.D.mem_U (L.D.ball_r_sub (L.mem_ball hx))
      have := L.D.exp_Φ _ (L.mem_ball hx) _ (L.mem_ball hy)
      rw [h0, LorentzMetric.expC_zero hxU] at this
      exact hyx (L.e.injOn hy.1 hx.1 this.symm)
    have h0 : S.CCone (f 0) (vel f 0) := by
      have hcd := hg.curveDiffAt S hJ0
      have hsrc := (hval 0 hJ0).1
      rw [S.cCone_vel_iff_chart hcd L.he hsrc]
      have hev : (fun v => L.e (f v)) =ᶠ[𝓝 0] fun v =>
          (S.metric L.e L.he).expC (L.e x) (v • L.D.Φ (L.e x) (L.e y)) :=
        Filter.mem_of_superset (hg.1.mem_nhds hJ0) fun v hv => (hval v hv).2
      have hfl := L.D.flowDom_Φ (L.mem_ball hx) (L.mem_ball hy)
      have hfl0 := LorentzMetric.flowDom_smul hfl ⟨le_rfl, zero_le_one⟩
      rw [hev.deriv_eq, (LorentzMetric.hasDerivAt_radial hfl0).deriv, zero_smul,
        LorentzMetric.fderiv_expC_zero (hfl.1), hf0]
      exact chartC_of_cb (target_of_W L.D (L.mem_ball hx)) hrel hw0
    exact fun v hv => hg.cCone_const S hJ0 h0 v hv
  have hrC := hrad_cone hpR hrR hrp hpr hgr hJr0 hr0 hrval
  have hsC' := hrad_cone hsR hpR hsp'.symm hsp hgs hJs0 hs0 hsval
  have hscale : ∀ (x : X) (v : E) (l : ℝ), 0 < l → S.CCone x v → S.CCone x (l • v) :=
    fun _ _ _ hl hv => hv.smul S hl
  -- alignment at `p`
  have hal : ∃ c : ℝ, 0 < c ∧ vel (E := E) ρr 0 = c • vel ρs 1 := by
    by_contra hnot
    push Not at hnot
    have hp₁ : IsPiece S.CCone ρs 0 1 := hgs.isPiece S zero_lt_one hssub fun v hv => hsC' v (hssub hv)
    have hp₂ := (hgr.isPiece S zero_lt_one hrsub fun v hv => hrC v (hrsub hv)).shift (-1) hscale
    rw [show (0 : ℝ) - -1 = 1 by ring, show (1 : ℝ) - -1 = 2 by ring] at hp₂
    obtain ⟨a', ha', b', hb', L', hxR, hyR, hrel', hstrict⟩ := corner_improve hp₁ hp₂
      (by simp [hs1, hr0]) (fun c hc heq => by
        rw [vel_shift, show (1 : ℝ) + -1 = 0 by ring] at heq
        exact hnot c hc heq)
    have h1 := S.pw_properTime_nonneg (PW.piece _ (hp₁.restrict ha'.1 ha'.2 le_rfl)
      fun _ _ => rfl : S.IsCausalCurve ρs a' 1)
    have h2 := S.pw_properTime_nonneg (PW.piece _ (hp₂.restrict le_rfl hb'.1 hb'.2)
      fun _ _ => rfl : S.IsCausalCurve (fun u => ρr (u + -1)) 1 b')
    have hch := L'.chron_of_relT hxR hyR (L'.relT_of_radRho_pos hxR hrel' (by linarith))
    have hc1 : S.Caus s₀ (ρs a') := by
      rw [← hs0]; exact caus_geodesic hgs ha'.1 (fun v hv => hssub ⟨hv.1, hv.2.trans ha'.2.le⟩)
        fun v hv => hsC' v (hssub ⟨hv.1, hv.2.trans ha'.2.le⟩)
    have hc2 : S.Caus (ρr (b' + -1)) r := by
      rw [← hr1]
      exact caus_geodesic hgr (by linarith [hb'.2]) (fun v hv => hrsub ⟨by linarith [hv.1, hb'.1],
        hv.2⟩) fun v hv => hrC v (hrsub ⟨by linarith [hv.1, hb'.1], hv.2⟩)
    exact hkey ((hc1.trans_chron hch).trans_caus hc2)
  obtain ⟨cc, hcc, hcceq⟩ := hal
  -- the maximal geodesic through `p`
  obtain ⟨hG0, hGp, hGv, hGmax, hGall⟩ := S.geodAt_spec p (vel ρr 0)
  set G := S.geodAt p (vel ρr 0)
  set D := S.geodDom p (vel ρr 0)
  obtain ⟨hJrD, hEqr⟩ := hGall ρr Jr hgr hJr0 hr0 rfl
  -- backward: `ψ u = ρs (cc u + 1)`
  have hψg := hgs.comp_affine S hcc.ne' 1
  have hψ0 : (0 : ℝ) ∈ (fun u => cc * u + 1) ⁻¹' Js := by
    show cc * 0 + 1 ∈ Js; simpa using hJs1
  obtain ⟨hJψD, hEqψ⟩ := hGall _ _ hψg hψ0 (by simp [hs1])
    (by rw [vel_comp_affine, mul_zero, zero_add, ← hcceq])
  have hts : -cc⁻¹ ∈ (fun u => cc * u + 1) ⁻¹' Js := by
    show cc * -cc⁻¹ + 1 ∈ Js; rw [mul_neg, mul_inv_cancel₀ hcc.ne']; simpa using hJs0
  have hGC0 : S.CCone (G 0) (vel G 0) := by rw [hGp, hGv, ← hr0]; exact hrC 0 hJr0
  have hGC : ∀ t ∈ D, S.CCone (G t) (vel G t) := fun t ht =>
    hGmax.1.cCone_const S hG0 hGC0 t ht
  -- nullness from the vanishing radial proper time
  have hQ : (S.metric L.e L.he).g (L.e p) (L.D.Φ (L.e p) (L.e r)) (L.D.Φ (L.e p) (L.e r)) = 0 :=
    le_antisymm hpr.1 (not_lt.1 fun hlt => hnT1 (chartT_of_cb hpt hpr hlt))
  have hgr0 : S.gA ρr (vel ρr) (vel ρr) 0 = 0 := by
    have h1 := hgr.properTime_eq S zero_le_one hrsub
    rw [hrlen, sub_zero, one_mul] at h1
    simp only [radRho, hQ, neg_zero, Real.sqrt_zero] at h1
    have h2 : S.gA ρr (vel ρr) (vel ρr) 0 ≤ 0 := (hrC 0 hJr0).2.1
    have h3 : 0 ≤ -S.gA ρr (vel ρr) (vel ρr) 0 := by linarith
    rw [eq_comm, Real.sqrt_eq_zero h3] at h1
    linarith
  have hGnull : ∀ t ∈ D, S.gA G (vel G) (vel G) t = 0 := by
    intro t ht
    rw [hGmax.1.gA_vel_const S ht hG0]
    have hv0 : vel (E := E) G 0 = vel ρr 0 := hGv
    simp only [gA, hv0, hGp, ← hr0]
    exact hgr0
  refine ⟨G, D, -cc⁻¹, 1, hGmax, hGC, hGnull, hJψD hts, hJrD hJr1, by
    simp only [neg_lt_zero]; exact inv_pos.2 hcc, one_pos, hGp, ?_⟩
  rw [← hEqr hJr1, hr1, ← hEqψ hts]
  simp only
  rw [mul_neg, mul_inv_cancel₀ hcc.ne', neg_add_cancel, hs0]
  exact hJrs

theorem rev_isSpacetimeGeodesic {γ : ℝ → X} {I : Set ℝ} :
    S.rev.IsSpacetimeGeodesic γ I ↔ S.IsSpacetimeGeodesic γ I := Iff.rfl

/-- Time reversal of a maximal geodesic. -/
theorem IsMaximalSpacetimeGeodesic.reverse {G : ℝ → X} {D : Set ℝ}
    (h : S.IsMaximalSpacetimeGeodesic G D) :
    S.rev.IsMaximalSpacetimeGeodesic (fun u => G (-u)) ((fun u => -u) ⁻¹' D) := by
  have hrev : ∀ {γ : ℝ → X} {I : Set ℝ}, S.IsSpacetimeGeodesic γ I →
      S.IsSpacetimeGeodesic (fun u => γ (-u)) ((fun u => -u) ⁻¹' I) := by
    intro γ I hγ
    have := hγ.comp_affine S (l := -1) (by norm_num) 0
    have e1 : (fun s => γ (-1 * s + 0)) = fun u => γ (-u) := funext fun s => by ring_nf
    have e2 : (fun s : ℝ => -1 * s + 0) ⁻¹' I = (fun u => -u) ⁻¹' I := by
      ext s; simp
    rwa [e1, e2] at this
  refine ⟨hrev h.1, fun γ' J hγ' hsub heq => ?_⟩
  have h1 := hrev (rev_isSpacetimeGeodesic.1 hγ')
  have h2 : D ⊆ (fun u => -u) ⁻¹' J := fun u hu => hsub (by simpa using hu)
  have h3 : EqOn G (fun u => γ' (-u)) D := fun u hu => by
    have := heq (show -u ∈ (fun u => -u) ⁻¹' D by simpa using hu)
    simpa using this
  have := h.2 _ _ h1 h2 h3
  intro u hu
  have := this (show -u ∈ (fun u => -u) ⁻¹' J by simpa using hu)
  simpa using this

theorem rev_cCone_vel {G : ℝ → X} {t : ℝ} (h : S.CCone (G (-t)) (vel G (-t))) :
    S.rev.CCone ((fun u => G (-u)) t) (vel (fun u => G (-u)) t) := by
  rw [S.rev_cCone, vel_comp_neg, neg_neg]; exact h

/-- **HP 1970 (2.10).**  If the space-time is chronological and every maximal future null
geodesic has a pair of conjugate points, then strong causality holds at every point. -/
theorem stronglyCausal_of_null_conj (hchr : S.IsChronological)
    (hconj : ∀ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D →
      (∀ t ∈ D, S.CCone (G t) (vel G t)) → (∀ t ∈ D, S.gA G (vel G) (vel G) t = 0) →
      ∃ t₀ ∈ D, ∃ t₁ ∈ D, t₀ < t₁ ∧ S.IsConjugateAlong G D t₀ t₁) (p : X) :
    S.StronglyCausalAt p := by
  classical
  by_contra hfail
  obtain ⟨G, D, ts, tr, hGmax, hGC, hGnull, hts, htr, hts0, htr0, -, hJ⟩ := jbar_initial hchr hfail
  obtain ⟨t₀, ht₀, t₁, ht₁, ht₀₁, hcj⟩ := hconj G D hGmax hGC hGnull
  have hGg := hGmax.1
  have hDc := hGg.2.1
  set a := min ts t₀
  have ha : a ∈ D := by
    rcases min_choice ts t₀ with h | h <;> simp only [a, h] <;> assumption
  obtain ⟨bb, hbD, hbgt⟩ : ∃ bb ∈ D, max tr t₁ < bb := by
    have hm : max tr t₁ ∈ D := by
      rcases max_choice tr t₁ with h | h <;> rw [h] <;> assumption
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hGg.1 _ hm
    refine ⟨max tr t₁ + δ / 2, hball ?_, by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hIcc : Icc a bb ⊆ D := hDc.Icc_subset ha hbD
  have hcont : ∀ {u v : ℝ}, Icc u v ⊆ D → ContinuousOn G (Icc u v) := fun hsub t ht =>
    (hGg.continuousAt S (hsub ht)).continuousWithinAt
  -- forward propagation of the first argument
  have hfwd : Icc tr bb ⊆ {t | (G t, G ts) ∈ S.JBar} := by
    have hsub : Icc tr bb ⊆ D := hDc.Icc_subset htr hbD
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ hJ fun t ht => ?_
    · have hf : ContinuousOn (fun t => (G t, G ts)) (Icc tr bb) :=
        (hcont hsub).prodMk continuousOn_const
      have := hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_jbar (S := S))
      rwa [inter_comm] at this
    · obtain ⟨δ, hδ, -, hprop⟩ := jbar_propagate hchr hGmax hGC hts (hsub ⟨ht.2.1, ht.2.2.le⟩)
        (by linarith [ht.2.1]) ht.1
      exact Filter.mem_of_superset (Ioo_mem_nhdsGT (by linarith : t < t + δ))
        fun u hu => hprop u ⟨hu.1.le, hu.2.le⟩
  have hJb : (G bb, G ts) ∈ S.JBar := hfwd ⟨by linarith [le_max_left tr t₁], le_rfl⟩
  -- backward propagation of the second argument, in the time-reversed space-time
  have hrmax := hGmax.reverse
  have hrC : ∀ u ∈ (fun u => -u) ⁻¹' D, S.rev.CCone ((fun u => G (-u)) u)
      (vel (fun u => G (-u)) u) := fun u hu => rev_cCone_vel (hGC (-u) hu)
  have hrchr : S.rev.IsChronological := S.rev_isChronological.2 hchr
  have hbwd : Icc (-ts) (-a) ⊆ {u | ((fun u => G (-u)) u, (fun u => G (-u)) (-bb)) ∈ S.rev.JBar} := by
    have hsub : Icc (-ts) (-a) ⊆ (fun u => -u) ⁻¹' D := fun u hu =>
      hIcc ⟨by linarith [hu.2], by linarith [hu.1, min_le_left ts t₀, le_max_left tr t₁]⟩
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ fun u hu => ?_
    · have hc : ContinuousOn (fun u => G (-u)) (Icc (-ts) (-a)) := fun u hu =>
        ((hGg.continuousAt S (hsub hu)).comp (f := fun u : ℝ => -u)
          continuous_neg.continuousAt).continuousWithinAt
      have hf : ContinuousOn (fun u => (G (-u), G (-(-bb)))) (Icc (-ts) (-a)) :=
        hc.prodMk continuousOn_const
      have := hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_jbar (S := S.rev))
      rwa [inter_comm] at this
    · show (G (-(-ts)), G (-(-bb))) ∈ S.rev.JBar
      rw [neg_neg, neg_neg, rev_jbar]; exact hJb
    · obtain ⟨δ, hδ, -, hprop⟩ := jbar_propagate hrchr hrmax hrC
        (show -bb ∈ (fun u => -u) ⁻¹' D by simpa using hbD) (hsub ⟨hu.2.1, hu.2.2.le⟩)
        (by linarith [hu.2.1, le_max_left tr t₁]) hu.1
      exact Filter.mem_of_superset (Ioo_mem_nhdsGT (by linarith : u < u + δ))
        fun v hv => hprop v ⟨hv.1.le, hv.2.le⟩
  have hJa : (G bb, G a) ∈ S.JBar := by
    have := hbwd ⟨by linarith [min_le_left ts t₀], le_rfl⟩
    simp only [mem_ofPred_eq, neg_neg] at this
    exact rev_jbar.1 this
  -- the conjugate pair gives `G a ≪ G bb`
  have hch : S.Chron (G a) (G bb) := by
    have hnull0 : S.gA G (vel G) (vel G) t₀ = 0 := hGnull t₀ ht₀
    exact S.chron_of_conjugate_null hGg hIcc (min_le_right _ _)
      (by linarith [le_max_right tr t₁]) hcj hnull0 (hGC t₀ ht₀).1
      fun t ht => (hGC t (hIcc ht)).2.2
  exact not_chronological_of_jbar hch hJa hchr

end LorentzSpacetime

end SingularityLab.Geometry
