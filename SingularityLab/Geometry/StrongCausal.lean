import SingularityLab.Geometry.GeodesicCausal

/-!
# SG-03 B2: strong causality, causal connections with length, strict corner improvement

* `StronglyCausalAt p` (causal-curve formulation, as in Graf–Grant–Kunzinger–Steinbauer
  2018 (arXiv:1706.08426), appendix; its equivalence with the Hawking–Ellis / HP formulations
  through causally convex neighbourhoods is standard but not formalised): every neighbourhood `U` of
  `p` contains a neighbourhood `V` such that every causal curve with both end points in `V` lies in
  `U`.  `StronglyCausalAt.not_chron_self`: no closed timelike curve through such a point.
* `CausLen x y ℓ`: `x = y` and `ℓ = 0`, or a causal curve from `x` to `y` of proper time `ℓ`;
  transitivity with additive lengths; radial geodesics of local charts realise `radRho`.
* `corner_improve`: two causal `C¹` pieces meeting at `z` with non-proportional velocities can be
  replaced, near `z`, by a radial geodesic of strictly larger proper time.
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

/-- **Strong causality at `p`.** -/
def StronglyCausalAt (p : X) : Prop :=
  ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ ∀ (c : ℝ → X) (a b : ℝ), S.IsCausalCurve c a b →
    c a ∈ V → c b ∈ V → ∀ t ∈ Icc a b, c t ∈ U

variable {S}

theorem StronglyCausalAt.not_chron_self {p : X} (h : S.StronglyCausalAt p) : ¬ S.Chron p p := by
  rintro ⟨c, a, b, hc, hca, hcb⟩
  obtain ⟨L⟩ := S.exists_lcChart p
  obtain ⟨V, hV, -, hVc⟩ := h L.R L.R_mem_nhds
  have hR : ∀ t ∈ Icc a b, c t ∈ L.R :=
    hVc c a b hc.causal (hca ▸ mem_of_mem_nhds hV) (hcb ▸ mem_of_mem_nhds hV)
  have hpR : p ∈ L.R := L.mem_R_self
  have := L.timelike_curve hpR hc hR (by rw [hca]; exact L.rel_self hpR)
  rw [hcb] at this
  have h0 := this.1
  simp only [L.D.Φ_self (L.mem_ball hpR), map_zero] at h0
  exact lt_irrefl _ h0

variable (S)

/-! ### Causal connections with prescribed length -/

/-- `x = y` with `ℓ = 0`, or a causal curve from `x` to `y` of proper time `ℓ`. -/
def CausLen (x y : X) (ℓ : ℝ) : Prop :=
  (x = y ∧ ℓ = 0) ∨ ∃ (c : ℝ → X) (a b : ℝ), S.IsCausalCurve c a b ∧ c a = x ∧ c b = y ∧
    S.properTime c a b = ℓ

variable {S}

theorem CausLen.refl (x : X) : S.CausLen x x 0 := Or.inl ⟨rfl, rfl⟩

theorem CausLen.caus {x y : X} {ℓ : ℝ} (h : S.CausLen x y ℓ) : S.Caus x y := by
  rcases h with ⟨rfl, -⟩ | ⟨c, a, b, hc, rfl, rfl, -⟩
  · exact Caus.refl _
  · exact Or.inr ⟨c, a, b, hc, rfl, rfl⟩

theorem CausLen.nonneg {x y : X} {ℓ : ℝ} (h : S.CausLen x y ℓ) : 0 ≤ ℓ := by
  rcases h with ⟨-, rfl⟩ | ⟨c, a, b, hc, -, -, rfl⟩
  · exact le_rfl
  · exact S.pw_properTime_nonneg hc

theorem CausLen.trans {x y z : X} {ℓ₁ ℓ₂ : ℝ} (h₁ : S.CausLen x y ℓ₁) (h₂ : S.CausLen y z ℓ₂) :
    S.CausLen x z (ℓ₁ + ℓ₂) := by
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨c₁, a, b, hc₁, rfl, rfl, rfl⟩
  · simpa using h₂
  rcases h₂ with ⟨rfl, rfl⟩ | ⟨c₂, a', b', hc₂, hy, rfl, rfl⟩
  · rw [add_zero]; exact Or.inr ⟨c₁, a, b, hc₁, rfl, rfl, rfl⟩
  obtain ⟨c, hc, hca, hcb, heq1, heq2⟩ := hc₁.concat hc₂ hy.symm
  refine Or.inr ⟨c, a, b + (b' - a'), hc, hca, hcb, ?_⟩
  have hab := hc₁.lt
  have hb' : b < b + (b' - a') := by linarith [hc₂.lt]
  rw [S.pw_properTime_add (hc.restrict le_rfl hab hb'.le) (hc.restrict hab.le hb' le_rfl),
    S.properTime_congr hab.le heq1]
  congr 1
  rw [S.properTime_congr hb'.le heq2]
  have := S.properTime_shift c₂ (a' - b) a' b'
  rw [show a' - (a' - b) = b by ring, show b' - (a' - b) = b + (b' - a') by ring] at this
  exact this

theorem causLen_restrict {c : ℝ → X} {a b s t : ℝ} (hc : S.IsCausalCurve c a b) (has : a ≤ s)
    (hst : s ≤ t) (htb : t ≤ b) : S.CausLen (c s) (c t) (S.properTime c s t) := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · left; simp [properTime]
  · exact Or.inr ⟨c, s, t, hc.restrict has hlt htb, rfl, rfl, rfl⟩

/-- A future causal geodesic segment realises its proper time. -/
theorem causLen_geodesic {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ I) (hC : ∀ t ∈ Icc a b, S.CCone (γ t) (vel γ t)) :
    S.CausLen (γ a) (γ b) (S.properTime γ a b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · left; simp [properTime]
  · exact Or.inr ⟨γ, a, b, hγ.isCausalCurve S hlt hsub hC, rfl, rfl, rfl⟩

namespace LCChart

variable {p : X} (L : S.LCChart p)

theorem radRho_self {x : X} (hx : x ∈ L.R) : radRho L.D (L.e x) (L.e x) = 0 := by
  simp [radRho, L.D.Φ_self (L.mem_ball hx)]

/-- The radial geodesic realises the radial proper time. -/
theorem causLen_of_rel {x y : X} (hx : x ∈ L.R) (hy : y ∈ L.R) (h : L.Rel x y) :
    S.CausLen x y (radRho L.D (L.e x) (L.e y)) := by
  by_cases hw : L.D.Φ (L.e x) (L.e y) = 0
  · left
    have hxU : L.e x ∈ (S.metric L.e L.he).U := L.D.mem_U (L.D.ball_r_sub (L.mem_ball hx))
    have := L.D.exp_Φ _ (L.mem_ball hx) _ (L.mem_ball hy)
    rw [hw, LorentzMetric.expC_zero hxU] at this
    refine ⟨L.e.injOn hx.1 hy.1 this, by simp [radRho, hw]⟩
  right
  obtain ⟨hgeo, hsub, h0, h1, hlen, hval⟩ := L.radial_geodesic hx hy
  obtain ⟨-, -, hfl⟩ := L.radial_curve hx hy
  obtain ⟨hd1, hd2, hd3⟩ := S.radial_chart_data L.he hfl
  have hC : S.ChartC L.e L.he (L.e x) (L.D.Φ (L.e x) (L.e y)) :=
    chartC_of_cb (target_of_W L.D (L.mem_ball hx)) h hw
  have hpiece := S.isPiece_chartC L.he zero_lt_one hd1 hd2 fun s hs => by
    rw [hd3 s hs]; exact (S.radial_vel_cone L.he hfl hs).2 hC
  refine ⟨_, 0, 1, PW.piece _ hpiece fun _ _ => rfl, h0, h1, ?_⟩
  exact hlen

end LCChart

/-! ### Strict corner improvement -/

/-- **Strict corner improvement.**  Two future causal `C¹` pieces `γ₁` on `[a,m]` and `γ₂` on
`[m,b]` meeting at `γ₁ m = γ₂ m` with velocities there not positively proportional: close to the
corner, a radial geodesic of a local causal chart joins `γ₁ a'` to `γ₂ b'` with strictly larger
proper time than the two pieces. -/
theorem corner_improve {γ₁ γ₂ : ℝ → X} {a m b : ℝ} (h₁ : IsPiece S.CCone γ₁ a m)
    (h₂ : IsPiece S.CCone γ₂ m b) (hjoin : γ₁ m = γ₂ m)
    (hnot : ∀ c : ℝ, 0 < c → vel (E := E) γ₂ m ≠ c • vel γ₁ m) :
    ∃ a' ∈ Ico a m, ∃ b' ∈ Ioc m b, ∃ L : S.LCChart (γ₁ m), γ₁ a' ∈ L.R ∧ γ₂ b' ∈ L.R ∧
      L.Rel (γ₁ a') (γ₂ b') ∧
      S.properTime γ₁ a' m + S.properTime γ₂ m b' < radRho L.D (L.e (γ₁ a')) (L.e (γ₂ b')) := by
  classical
  obtain ⟨L⟩ := S.exists_lcChart (γ₁ m)
  have hm₁ : m ∈ Icc a m := ⟨h₁.lt.le, le_rfl⟩
  have hm₂ : m ∈ Icc m b := ⟨le_rfl, h₂.lt.le⟩
  have hzR : γ₁ m ∈ L.R := L.mem_R_self
  -- the chart curves
  set η₁ : ℝ → E := fun t => L.e (γ₁ t)
  set η₂ : ℝ → E := fun t => L.e (γ₂ t)
  have hc1 : C1At (E := E) γ₁ m := h₁.c1 m hm₁
  have hc2 : C1At (E := E) γ₂ m := h₂.c1 m hm₂
  have hzs : γ₁ m ∈ L.e.source := hzR.1
  have hzs₂ : γ₂ m ∈ L.e.source := hjoin ▸ hzs
  have hd₁ : HasDerivAt η₁ (deriv η₁ m) m :=
    (differentiableAt_chart hc1.curveDiffAt L.he hzs).hasDerivAt
  -- `η₁ t ≠ η₁ m` for `t < m` close to `m`
  have hu : deriv η₁ m ≠ 0 := by
    rw [← trD_vel hc1.curveDiffAt L.he hzs]
    intro h0
    exact (h₁.cone m hm₁).1 (trD_injective (chart_mem_atlas E _) L.he (mem_chart_source E _) hzs
      (h0.trans (map_zero _).symm))
  have hne : ∀ᶠ t in 𝓝[<] m, η₁ t ≠ η₁ m := by
    have hsl := hd₁.tendsto_slope.mono_left (nhdsLT_le_nhdsNE m)
    filter_upwards [hsl.eventually (eventually_ne_nhds hu), self_mem_nhdsWithin] with t ht htm
    intro heq
    apply ht
    rw [slope_def_module, heq, sub_self, smul_zero]
  -- segments inside the chart region
  have hR₁ : ∀ᶠ t in 𝓝[<] m, ∀ s ∈ Icc t m, γ₁ s ∈ L.R := by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
      ((h₁.continuousOn m hm₁).preimage_mem_nhdsWithin L.R_mem_nhds)
    filter_upwards [Ioo_mem_nhdsLT (show max a (m - δ) < m from max_lt h₁.lt (by linarith))]
      with t ht s hs
    refine hball ⟨?_, ⟨(le_max_left _ _).trans ht.1.le |>.trans hs.1, hs.2⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2, ht.1, le_max_right a (m - δ)]
  have hR₂ : ∀ᶠ t in 𝓝[>] m, ∀ s ∈ Icc m t, γ₂ s ∈ L.R := by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
      ((h₂.continuousOn m hm₂).preimage_mem_nhdsWithin (by rw [← hjoin]; exact L.R_mem_nhds))
    filter_upwards [Ioo_mem_nhdsGT (show m < min b (m + δ) from lt_min h₂.lt (by linarith))]
      with t ht s hs
    refine hball ⟨?_, ⟨hs.1, hs.2.trans (ht.2.le.trans (min_le_left _ _))⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2, ht.2, min_le_right b (m + δ)]
  obtain ⟨a', ha'1, ha'2, ha'3⟩ := (hne.and (hR₁.and (Ioo_mem_nhdsLT h₁.lt))).exists
  obtain ⟨b', hb'1, hb'2⟩ := (hR₂.and (Ioo_mem_nhdsGT h₂.lt)).exists
  have hp₁ := h₁.restrict ha'3.1.le ha'3.2 le_rfl
  have hp₂ := h₂.restrict le_rfl hb'2.1 hb'2.2.le
  obtain ⟨hη₁, -⟩ := L.piece_chart hp₁ ha'2
  obtain ⟨hη₂, -⟩ := L.piece_chart hp₂ hb'1
  have hx : γ₁ a' ∈ L.R := ha'2 a' ⟨le_rfl, ha'3.2.le⟩
  have hcone₁ : ∀ t ∈ Icc a' m, S.ChartCb L.e L.he (η₁ t) (deriv η₁ t) := fun t ht =>
    ((S.cCone_vel_iff_chart (hp₁.c1 t ht).curveDiffAt L.he (ha'2 t ht).1).1 (hp₁.cone t ht)).cb
  have hcone₂ : ∀ t ∈ Icc m b', S.ChartCb L.e L.he (η₂ t) (deriv η₂ t) := fun t ht =>
    ((S.cCone_vel_iff_chart (hp₂.c1 t ht).curveDiffAt L.he (hb'1 t ht).1).1 (hp₂.cone t ht)).cb
  have hzΦ : L.D.Φ (L.e (γ₁ a')) (η₁ m) ≠ 0 := by
    intro h0
    have hxU := L.D.mem_U (L.D.ball_r_sub (L.mem_ball hx))
    have := L.D.exp_Φ _ (L.mem_ball hx) _ (L.mem_ball hzR)
    rw [h0, LorentzMetric.expC_zero hxU] at this
    exact ha'1 this
  have hv₂ : deriv η₂ m ≠ 0 := by
    rw [← trD_vel hc2.curveDiffAt L.he hzs₂]
    intro h0
    exact (h₂.cone m hm₂).1 (trD_injective (chart_mem_atlas E _) L.he (mem_chart_source E _) hzs₂
      (h0.trans (map_zero _).symm))
  have hnot' : ∀ c : ℝ, 0 < c → deriv η₂ m ≠ c • deriv η₁ m := by
    intro c hc heq
    apply hnot c hc
    have h1 := trD_vel hc1.curveDiffAt L.he hzs
    have hcongr : ∀ (e' : OpenPartialHomeomorph X E) {u v : X}, u = v →
        trD (chartAt E u) e' u = trD (chartAt E v) e' v := by
      intro e' u v huv; subst huv; rfl
    have h2' : trD (chartAt E (γ₁ m)) L.e (γ₁ m) (vel γ₂ m) = deriv η₂ m := by
      rw [hcongr L.e hjoin]; exact trD_vel hc2.curveDiffAt L.he hzs₂
    apply trD_injective (chart_mem_atlas E (γ₁ m)) L.he (mem_chart_source E _) hzs
    rw [map_smul, h1, h2', heq]
  obtain ⟨hrel, hlt⟩ := local_corner_strict L.D L.hT (L.mem_ball hx) ha'3.2 hb'2.1 hη₁
    (fun t ht => L.mem_ball (ha'2 t ht)) hcone₁ hη₂ (fun t ht => L.mem_ball (hb'1 t ht)) hcone₂
    rfl (by simp only [hjoin]) hzΦ hu hv₂ hnot'
  refine ⟨a', ⟨ha'3.1.le, ha'3.2⟩, b', ⟨hb'2.1, hb'2.2.le⟩, L, hx, hb'1 b' ⟨hb'2.1.le, le_rfl⟩,
    hrel, ?_⟩
  rw [L.properTime_piece hp₁ ha'2, L.properTime_piece hp₂ hb'1]
  exact hlt

end LorentzSpacetime

end SingularityLab.Geometry
