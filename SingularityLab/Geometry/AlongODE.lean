import SingularityLab.Geometry.Along

/-!
# SG-02 closeout 1: ODE objects along space-time curves (existence, uniqueness, gluing)

All statements are on arbitrary open (connected) parameter intervals; the curve is **not** assumed
to lie in one chart.  Local chart solutions are glued by a general argument (`glue_exists`:
local solvability with arbitrary data on uniform neighbourhoods + uniqueness on connected
intervals ⇒ global solvability) and uniqueness is propagated by an open–closed argument
(`subset_of_open_closed`).

* Space-time geodesics: local existence with arbitrary initial data in `X × E`
  (`exists_spacetimeGeodesic`), **uniqueness across charts** on the whole common interval
  (`IsSpacetimeGeodesic.eqOn`, uses `T2Space X`), and the **maximal space-time geodesic** with the
  same affine parameter (`exists_maximal_spacetimeGeodesic`): every space-time geodesic with the same
  initial data is a restriction of it.  Maximality is in `X` (leaving a chart is not an endpoint).
* Parallel transport along a space-time geodesic on the whole interval (`exists_parallelAlong`,
  `IsParallelAlong.eqOn`), preservation of the pairing (`IsParallelAlong.gA_const`).
* Jacobi fields along a space-time geodesic on the whole interval with arbitrary initial data
  `(J(t₀), D_tJ(t₀))` (`exists_jacobiAlong`), uniqueness (`IsJacobiAlong.eqOn`), linearity
  (`IsJacobiAlong.sum`), and the chart dictionary (`isJacobiAlong_iff_chart`).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

/-! ### Abstract gluing -/

section Glue

theorem isPreconnected_inter_real {K L : Set ℝ} (hK : IsPreconnected K) (hL : IsPreconnected L) :
    IsPreconnected (K ∩ L) :=
  isPreconnected_iff_ordConnected.2
    ((isPreconnected_iff_ordConnected.1 hK).inter (isPreconnected_iff_ordConnected.1 hL))

/-- **Open–closed propagation.**  On a preconnected set, a property that propagates to
neighbourhoods and is closed under accumulation holds everywhere once it holds at one point. -/
theorem subset_of_open_closed {K A : Set ℝ} (hKc : IsPreconnected K)
    (hopen : ∀ s ∈ K, s ∈ A → ∀ᶠ r in 𝓝 s, r ∈ A)
    (hclosed : ∀ s ∈ K, (∃ᶠ r in 𝓝 s, r ∈ A) → s ∈ A) {s₀ : ℝ} (h₀ : s₀ ∈ K)
    (hA₀ : s₀ ∈ A) : K ⊆ A := by
  set u : Set ℝ := {s | ∀ᶠ r in 𝓝 s, r ∈ A}
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have huA : u ⊆ A := fun s hs => hs.self_of_nhds
  have hsub : K ⊆ u := hKc.subset_of_closure_inter_subset hu ⟨s₀, h₀, hopen s₀ h₀ hA₀⟩
    fun s ⟨hs, hsK⟩ => hopen s hsK (hclosed s hsK
      ((mem_closure_iff_frequently.1 hs).mono fun r hr => huA hr))
  exact hsub.trans huA

variable {α β : Type*}

/-- **Gluing of local solutions.**  `Q f t` is a germ property of `f` at `t` ("`f` solves the
equation at `t`"), `init f t` a germ functional (initial data).  If on a neighbourhood interval of
every point of `I` there are solutions with arbitrary data at any of its points, and solutions on
connected subintervals are determined by their data at one point, then there are global solutions on
the connected open `I` with arbitrary data. -/
theorem glue_exists {I : Set ℝ} (hIc : IsPreconnected I) (Q : (ℝ → α) → ℝ → Prop)
    (init : (ℝ → α) → ℝ → β) (hQ : ∀ {f g : ℝ → α} {t : ℝ}, f =ᶠ[𝓝 t] g → Q f t → Q g t)
    (hinit : ∀ {f g : ℝ → α} {t : ℝ}, f =ᶠ[𝓝 t] g → init f t = init g t)
    (hex : ∀ t ∈ I, ∃ K, IsOpen K ∧ IsPreconnected K ∧ t ∈ K ∧ K ⊆ I ∧
      ∀ s ∈ K, ∀ b, ∃ f, (∀ r ∈ K, Q f r) ∧ init f s = b)
    (huniq : ∀ {K : Set ℝ} {f g : ℝ → α}, IsOpen K → IsPreconnected K → K ⊆ I →
      (∀ r ∈ K, Q f r) → (∀ r ∈ K, Q g r) → ∀ s ∈ K, init f s = init g s → EqOn f g K)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (b : β) : ∃ f, (∀ r ∈ I, Q f r) ∧ init f t₀ = b := by
  classical
  -- good parameters: reachable from `t₀` by one solution on a connected open subinterval
  set u : Set ℝ := {t | ∃ K f, IsOpen K ∧ IsPreconnected K ∧ t₀ ∈ K ∧ t ∈ K ∧ K ⊆ I ∧
    (∀ r ∈ K, Q f r) ∧ init f t₀ = b}
  have hu : IsOpen u := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨K, f, hKo, hKc, h0K, htK, hKI, hQf, hif⟩
    exact Filter.mem_of_superset (hKo.mem_nhds htK) fun r hr =>
      ⟨K, f, hKo, hKc, h0K, hr, hKI, hQf, hif⟩
  have h0u : t₀ ∈ u := by
    obtain ⟨K, hKo, hKc, htK, hKI, hsol⟩ := hex t₀ ht₀
    obtain ⟨f, hQf, hif⟩ := hsol t₀ htK b
    exact ⟨K, f, hKo, hKc, htK, htK, hKI, hQf, hif⟩
  have hclosed : closure u ∩ I ⊆ u := by
    rintro t ⟨htc, htI⟩
    obtain ⟨L, hLo, hLc, htL, hLI, hsolL⟩ := hex t htI
    obtain ⟨t', ht'L, ht'u⟩ := mem_closure_iff_nhds.1 htc L (hLo.mem_nhds htL)
    obtain ⟨K, f, hKo, hKc, h0K, ht'K, hKI, hQf, hif⟩ := ht'u
    obtain ⟨g, hQg, hig⟩ := hsolL t' ht'L (init f t')
    have hfg : EqOn f g (K ∩ L) :=
      huniq (hKo.inter hLo) (isPreconnected_inter_real hKc hLc)
        (inter_subset_left.trans hKI) (fun r hr => hQf r hr.1) (fun r hr => hQg r hr.2) t'
        ⟨ht'K, ht'L⟩ hig.symm
    set h : ℝ → α := fun r => if r ∈ K then f r else g r
    have hhf : EqOn h f K := fun r hr => by simp [h, hr]
    have hhg : EqOn h g L := fun r hr => by
      by_cases hrK : r ∈ K
      · simp only [h, hrK, if_true]; exact hfg ⟨hrK, hr⟩
      · simp [h, hrK]
    refine ⟨K ∪ L, h, hKo.union hLo, IsPreconnected.union t' ht'K ht'L hKc hLc,
      Or.inl h0K, Or.inr htL, union_subset hKI hLI, fun r hr => ?_, ?_⟩
    · rcases hr with hr | hr
      · exact hQ (Filter.mem_of_superset (hKo.mem_nhds hr) fun r' hr' => (hhf hr').symm)
          (hQf r hr)
      · exact hQ (Filter.mem_of_superset (hLo.mem_nhds hr) fun r' hr' => (hhg hr').symm)
          (hQg r hr)
    · rw [hinit (Filter.mem_of_superset (hKo.mem_nhds h0K) fun r' hr' => hhf hr')]
      exact hif
  have hIu : I ⊆ u := hIc.subset_of_closure_inter_subset hu ⟨t₀, ht₀, h0u⟩
    (by rw [inter_comm]; exact fun t ⟨h1, h2⟩ => hclosed ⟨h2, h1⟩)
  -- one global solution
  have hu' : ∀ t, ∃ K f, t ∈ I → (IsOpen K ∧ IsPreconnected K ∧ t₀ ∈ K ∧ t ∈ K ∧ K ⊆ I ∧
      (∀ r ∈ K, Q f r) ∧ init f t₀ = b) := by
    intro t
    by_cases ht : t ∈ I
    · obtain ⟨K, f, hK⟩ := hIu ht; exact ⟨K, f, fun _ => hK⟩
    · obtain ⟨K, f, -⟩ := h0u; exact ⟨K, f, fun h => absurd h ht⟩
  choose Kf fF hKf using hu'
  refine ⟨fun r => fF r r, fun t ht => ?_, ?_⟩
  · obtain ⟨hKo, hKc, h0K, htK, hKI, hQf, hif⟩ := hKf t ht
    have heq : EqOn (fun r => fF r r) (fF t) (Kf t) := fun r hr => by
      obtain ⟨hKo', hKc', h0K', hrK', hKI', hQf', hif'⟩ := hKf r (hKI hr)
      exact huniq (hKo'.inter hKo) (isPreconnected_inter_real hKc' hKc)
        (inter_subset_left.trans hKI') (fun r' hr' => hQf' r' hr'.1)
        (fun r' hr' => hQf r' hr'.2) t₀ ⟨h0K', h0K⟩ (hif'.trans hif.symm) ⟨hrK', hr⟩
    exact hQ (Filter.mem_of_superset (hKo.mem_nhds htK) fun r hr => (heq hr).symm) (hQf t htK)
  · obtain ⟨hKo, hKc, h0K, htK, hKI, hQf, hif⟩ := hKf t₀ ht₀
    have heq : EqOn (fun r => fF r r) (fF t₀) (Kf t₀) := fun r hr => by
      obtain ⟨hKo', hKc', h0K', hrK', hKI', hQf', hif'⟩ := hKf r (hKI hr)
      exact huniq (hKo'.inter hKo) (isPreconnected_inter_real hKc' hKc)
        (inter_subset_left.trans hKI') (fun r' hr' => hQf' r' hr'.1)
        (fun r' hr' => hQf r' hr'.2) t₀ ⟨h0K', h0K⟩ (hif'.trans hif.symm) ⟨hrK', hr⟩
    rw [hinit (Filter.mem_of_superset (hKo.mem_nhds htK) fun r hr => heq hr)]
    exact hif

end Glue

/-! ### Linear ODE: local uniqueness -/

theorem linear_eventuallyEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ → F →L[ℝ] F} {t₀ : ℝ} (hA : ContinuousAt A t₀) {α β : ℝ → F}
    (hα : ∀ᶠ t in 𝓝 t₀, HasDerivAt α (A t (α t)) t)
    (hβ : ∀ᶠ t in 𝓝 t₀, HasDerivAt β (A t (β t)) t) (h0 : α t₀ = β t₀) : α =ᶠ[𝓝 t₀] β := by
  have hb : ∀ᶠ t in 𝓝 t₀, ‖A t‖₊ ≤ ‖A t₀‖₊ + 1 := by
    exact (hA.nnnorm.eventually (eventually_lt_nhds (lt_add_one _))).mono fun t ht => ht.le
  refine ODE_solution_unique_of_eventually (v := fun t x => A t x) (s := fun _ => univ)
    (K := ‖A t₀‖₊ + 1) (hb.mono fun t ht => ((A t).lipschitz.weaken ht).lipschitzOnWith)
    (hα.mono fun t ht => ⟨ht, mem_univ _⟩) (hβ.mono fun t ht => ⟨ht, mem_univ _⟩) h0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E}

/-- Geodesics only depend on the curve on the (open) interval. -/
theorem IsGeodesic.congr {γ γ' : ℝ → E} {I : Set ℝ} (h : M.IsGeodesic γ I) (heq : EqOn γ γ' I) :
    M.IsGeodesic γ' I :=
  IsGeodesic.of_local h.isOpen h.isPreconnected h.nonempty fun _ ht =>
    ⟨γ, I, ht, h, heq.symm⟩

/-- Jacobi fields only depend on the field on an open set. -/
theorem IsJacobiField.congr {γ J J' : ℝ → E} {K : Set ℝ} (hK : IsOpen K)
    (h : M.IsJacobiField γ J K) (heq : EqOn J J' K) : M.IsJacobiField γ J' K := by
  intro t ht
  have hev : J =ᶠ[𝓝 t] J' := Filter.mem_of_superset (hK.mem_nhds ht) heq
  have hcov : M.covD γ J =ᶠ[𝓝 t] M.covD γ J' := by
    filter_upwards [hev.eventuallyEq_nhds] with s hs
    exact covD_congr Filter.EventuallyEq.rfl hs
  obtain ⟨h1, h2, h3⟩ := h t ht
  refine ⟨h1.congr_of_eventuallyEq hev.symm, h2.congr_of_eventuallyEq hcov.symm, ?_⟩
  rw [← covD_congr Filter.EventuallyEq.rfl hcov, ← hev.self_of_nhds]
  exact h3

/-- Restriction of a Jacobi field to a subset. -/
theorem IsJacobiField.mono {γ J : ℝ → E} {K K' : Set ℝ} (h : M.IsJacobiField γ J K)
    (hK : K' ⊆ K) : M.IsJacobiField γ J K' := fun t ht => h t (hK ht)

/-- The first-order linear system `(J, D_tJ)` of the Jacobi equation. -/
noncomputable def jacobiSys (M : LorentzMetric E) (γ : ℝ → E) (t : ℝ) :
    (E × E) →L[ℝ] (E × E) :=
  (ContinuousLinearMap.snd ℝ E E - M.Γ (γ t) (deriv γ t) ∘L ContinuousLinearMap.fst ℝ E E).prod
    (-(M.riemL (γ t) (deriv γ t) (deriv γ t) ∘L ContinuousLinearMap.fst ℝ E E) -
      M.Γ (γ t) (deriv γ t) ∘L ContinuousLinearMap.snd ℝ E E)

theorem jacobiSys_apply (γ : ℝ → E) (t : ℝ) (q : E × E) :
    M.jacobiSys γ t q = (q.2 - M.Γ (γ t) (deriv γ t) q.1,
      -M.riem (γ t) q.1 (deriv γ t) (deriv γ t) - M.Γ (γ t) (deriv γ t) q.2) := rfl

theorem continuousAt_jacobiSys {γ : ℝ → E} {I : Set ℝ} (h : M.IsGeodesic γ I) {t : ℝ}
    (ht : t ∈ I) : ContinuousAt (M.jacobiSys γ) t := by
  rw [continuousAt_clm_apply]
  intro q
  have hγc : ContinuousAt γ t := (h.hasDerivAt t ht).continuousAt
  have hTc : ContinuousAt (deriv γ) t := (h.hasDerivAt_deriv t ht).continuousAt
  have hG : ContinuousAt (fun s => M.Γ (γ s)) t :=
    (M.differentiableAt_Γ (h.mem_U t ht)).continuousAt.comp hγc
  simp only [jacobiSys_apply]
  refine ContinuousAt.prodMk ?_ ?_
  · exact continuousAt_const.sub ((hG.clm_apply hTc).clm_apply continuousAt_const)
  · exact (M.continuousAt_riem_along (h.mem_U t ht) hγc continuousAt_const hTc hTc).neg.sub
      ((hG.clm_apply hTc).clm_apply continuousAt_const)

end LorentzMetric

end SingularityLab.Geometry

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E}

/-- **Local uniqueness of chart Jacobi fields** from `(J, D_tJ)` at one point. -/
theorem IsJacobiField.eventuallyEq {γ J₁ J₂ : ℝ → E} {I K : Set ℝ} (hγ : M.IsGeodesic γ I)
    (hK : IsOpen K) (hKI : K ⊆ I) (h₁ : M.IsJacobiField γ J₁ K) (h₂ : M.IsJacobiField γ J₂ K)
    {t₀ : ℝ} (ht₀ : t₀ ∈ K) (hJ : J₁ t₀ = J₂ t₀) (hP : M.covD γ J₁ t₀ = M.covD γ J₂ t₀) :
    J₁ =ᶠ[𝓝 t₀] J₂ := by
  have hsys : ∀ {J : ℝ → E}, M.IsJacobiField γ J K → ∀ t ∈ K,
      HasDerivAt (fun s => (J s, M.covD γ J s)) (M.jacobiSys γ t (J t, M.covD γ J t)) t := by
    intro J hJ t ht
    obtain ⟨d1, d2, heq⟩ := hJ t ht
    have e1 : deriv J t = M.covD γ J t - M.Γ (γ t) (deriv γ t) (J t) := by
      simp [covD]
    have e2 : deriv (M.covD γ J) t =
        -M.riem (γ t) (J t) (deriv γ t) (deriv γ t) - M.Γ (γ t) (deriv γ t) (M.covD γ J t) := by
      have : M.covD γ (M.covD γ J) t = deriv (M.covD γ J) t +
          M.Γ (γ t) (deriv γ t) (M.covD γ J t) := rfl
      rw [eq_neg_of_add_eq_zero_left heq] at this
      linear_combination (norm := module) -this
    have := d1.hasDerivAt.prodMk d2.hasDerivAt
    rw [e1, e2] at this
    exact this
  have ev : ∀ᶠ t in 𝓝 t₀, t ∈ K := hK.mem_nhds ht₀
  have hq := linear_eventuallyEq (continuousAt_jacobiSys hγ (hKI ht₀))
    (ev.mono fun t ht => hsys h₁ t ht) (ev.mono fun t ht => hsys h₂ t ht)
    (by rw [hJ, hP])
  exact hq.mono fun t ht => congrArg Prod.fst ht

end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

theorem rep_congr {e : OpenPartialHomeomorph X E} {γ : ℝ → X} {V W : ℝ → E} {t : ℝ}
    (h : V =ᶠ[𝓝 t] W) : rep e γ V =ᶠ[𝓝 t] rep e γ W :=
  h.mono fun s hs => by simp only [rep, hs]

theorem vel_congr {γ γ' : ℝ → X} {t : ℝ} (h : γ =ᶠ[𝓝 t] γ') : vel (E := E) γ t = vel γ' t := by
  simp only [vel, h.self_of_nhds]
  exact (h.fun_comp (chartAt E (γ' t))).deriv_eq

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

theorem covDA_congr {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (h : V =ᶠ[𝓝 t] W) :
    S.covDA γ V t = S.covDA γ W t :=
  LorentzMetric.covD_congr Filter.EventuallyEq.rfl (rep_congr h)

theorem covDA_eventuallyEq {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (h : V =ᶠ[𝓝 t] W) :
    S.covDA γ V =ᶠ[𝓝 t] S.covDA γ W :=
  h.eventuallyEq_nhds.mono fun _ hs => S.covDA_congr hs

/-! ### Space-time geodesics: uniqueness, existence, maximal extension -/

/-- Two space-time geodesics through the same point, read in one chart near that parameter. -/
theorem geodesic_chart_pair {γ₁ γ₂ : ℝ → X} {I₁ I₂ : Set ℝ} (h₁ : S.IsSpacetimeGeodesic γ₁ I₁)
    (h₂ : S.IsSpacetimeGeodesic γ₂ I₂) {s : ℝ} (hs₁ : s ∈ I₁) (hs₂ : s ∈ I₂)
    (hx : γ₁ s = γ₂ s) :
    ∃ ε > 0, Ioo (s - ε) (s + ε) ⊆ I₁ ∩ I₂ ∧
      (∀ r ∈ Ioo (s - ε) (s + ε), γ₁ r ∈ (chartAt E (γ₁ s)).source ∧
        γ₂ r ∈ (chartAt E (γ₁ s)).source) ∧
      (S.metric _ (chart_mem_atlas E (γ₁ s))).IsGeodesic (fun r => chartAt E (γ₁ s) (γ₁ r))
        (Ioo (s - ε) (s + ε)) ∧
      (S.metric _ (chart_mem_atlas E (γ₁ s))).IsGeodesic (fun r => chartAt E (γ₁ s) (γ₂ r))
        (Ioo (s - ε) (s + ε)) := by
  set c := chartAt E (γ₁ s)
  have hc : c ∈ atlas E X := chart_mem_atlas E (γ₁ s)
  have h1c : γ₁ s ∈ c.source := mem_chart_source E (γ₁ s)
  have h2c : γ₂ s ∈ c.source := hx ▸ h1c
  obtain ⟨ε₁, hε₁, hsub₁, hse₁⟩ := exists_Ioo_chart h₁.1 hs₁ (h₁.continuousAt S hs₁) h1c
  obtain ⟨ε₂, hε₂, hsub₂, hse₂⟩ := exists_Ioo_chart h₂.1 hs₂ (h₂.continuousAt S hs₂) h2c
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hI₁ : Ioo (s - ε) (s + ε) ⊆ Ioo (s - ε₁) (s + ε₁) :=
    Ioo_subset_Ioo (by linarith [min_le_left ε₁ ε₂]) (by linarith [min_le_left ε₁ ε₂])
  have hI₂ : Ioo (s - ε) (s + ε) ⊆ Ioo (s - ε₂) (s + ε₂) :=
    Ioo_subset_Ioo (by linarith [min_le_right ε₁ ε₂]) (by linarith [min_le_right ε₁ ε₂])
  refine ⟨ε, hε, fun r hr => ⟨hsub₁ (hI₁ hr), hsub₂ (hI₂ hr)⟩,
    fun r hr => ⟨hse₁ r (hI₁ hr), hse₂ r (hI₂ hr)⟩,
    h₁.chart_Ioo S hc hε (hI₁.trans hsub₁) fun r hr => hse₁ r (hI₁ hr),
    h₂.chart_Ioo S hc hε (hI₂.trans hsub₂) fun r hr => hse₂ r (hI₂ hr)⟩

/-- Velocities at a common point agree iff their readings in a common chart agree. -/
theorem vel_eq_iff_deriv {γ₁ γ₂ : ℝ → X} {r : ℝ} (hd₁ : CurveDiffAt (E := E) γ₁ r)
    (hd₂ : CurveDiffAt (E := E) γ₂ r) (hx : γ₁ r = γ₂ r) {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (h1e : γ₁ r ∈ e.source) :
    deriv (fun s => e (γ₁ s)) r = deriv (fun s => e (γ₂ s)) r ↔
      vel (E := E) γ₁ r = vel γ₂ r := by
  have h2e : γ₂ r ∈ e.source := hx ▸ h1e
  rw [deriv_chart hd₁ he h1e, deriv_chart hd₂ he h2e]
  simp only [rep, ← hx]
  exact (trD_injective (chart_mem_atlas E (γ₁ r)) he (mem_chart_source E (γ₁ r)) h1e).eq_iff

/-- **Uniqueness of space-time geodesics across charts** (`X` Hausdorff): equal position and
velocity at one parameter imply equality on the whole common interval. -/
theorem IsSpacetimeGeodesic.eqOn {γ₁ γ₂ : ℝ → X} {I₁ I₂ : Set ℝ}
    (h₁ : S.IsSpacetimeGeodesic γ₁ I₁) (h₂ : S.IsSpacetimeGeodesic γ₂ I₂) {t₀ : ℝ}
    (ht₁ : t₀ ∈ I₁) (ht₂ : t₀ ∈ I₂) (hx : γ₁ t₀ = γ₂ t₀) (hv : vel (E := E) γ₁ t₀ = vel γ₂ t₀) :
    EqOn γ₁ γ₂ (I₁ ∩ I₂) ∧ EqOn (vel (E := E) γ₁) (vel γ₂) (I₁ ∩ I₂) := by
  set A : Set ℝ := {s | γ₁ s = γ₂ s ∧ vel (E := E) γ₁ s = vel γ₂ s}
  have key : I₁ ∩ I₂ ⊆ A := by
    refine subset_of_open_closed (isPreconnected_inter_real h₁.2.1 h₂.2.1) ?_ ?_ ⟨ht₁, ht₂⟩
      ⟨hx, hv⟩
    · rintro s ⟨hs₁, hs₂⟩ ⟨hxs, hvs⟩
      obtain ⟨ε, hε, hsub, hmem, hg₁, hg₂⟩ := S.geodesic_chart_pair h₁ h₂ hs₁ hs₂ hxs
      have hsL : s ∈ Ioo (s - ε) (s + ε) := ⟨by linarith, by linarith⟩
      have hc := chart_mem_atlas E (γ₁ s)
      have hd := (vel_eq_iff_deriv (h₁.curveDiffAt S hs₁) (h₂.curveDiffAt S hs₂) hxs hc
        (mem_chart_source E (γ₁ s))).2 hvs
      obtain ⟨e1, e2⟩ := hg₁.eqOn hg₂ hsL hsL (by simp only [hxs]) hd
      filter_upwards [isOpen_Ioo.mem_nhds hsL] with r hr
      have hxr : γ₁ r = γ₂ r := (chartAt E (γ₁ s)).injOn (hmem r hr).1 (hmem r hr).2 (e1 ⟨hr, hr⟩)
      exact ⟨hxr, (vel_eq_iff_deriv (h₁.curveDiffAt S (hsub hr).1) (h₂.curveDiffAt S (hsub hr).2)
        hxr hc (hmem r hr).1).1 (e2 ⟨hr, hr⟩)⟩
    · rintro s ⟨hs₁, hs₂⟩ hfreq
      have hxs : γ₁ s = γ₂ s :=
        tendsto_nhds_unique_of_frequently_eq (h₁.continuousAt S hs₁) (h₂.continuousAt S hs₂)
          (hfreq.mono fun r hr => hr.1)
      obtain ⟨ε, hε, hsub, hmem, hg₁, hg₂⟩ := S.geodesic_chart_pair h₁ h₂ hs₁ hs₂ hxs
      have hsL : s ∈ Ioo (s - ε) (s + ε) := ⟨by linarith, by linarith⟩
      have hc := chart_mem_atlas E (γ₁ s)
      refine ⟨hxs, (vel_eq_iff_deriv (h₁.curveDiffAt S hs₁) (h₂.curveDiffAt S hs₂) hxs hc
        (mem_chart_source E (γ₁ s))).1 ?_⟩
      refine tendsto_nhds_unique_of_frequently_eq (hg₁.hasDerivAt_deriv s hsL).continuousAt
        (hg₂.hasDerivAt_deriv s hsL).continuousAt ?_
      refine (hfreq.and_eventually (isOpen_Ioo.mem_nhds hsL)).mono fun r ⟨⟨hxr, hvr⟩, hr⟩ => ?_
      exact (vel_eq_iff_deriv (h₁.curveDiffAt S (hsub hr).1) (h₂.curveDiffAt S (hsub hr).2) hxr hc
        (hmem r hr).1).2 hvr
  exact ⟨fun s hs => (key hs).1, fun s hs => (key hs).2⟩

/-- **Local existence** of space-time geodesics with arbitrary initial data. -/
theorem exists_spacetimeGeodesic (p : X) (v : E) (t₀ : ℝ) :
    ∃ ε > 0, ∃ γ : ℝ → X, γ t₀ = p ∧ vel (E := E) γ t₀ = v ∧
      S.IsSpacetimeGeodesic γ (Ioo (t₀ - ε) (t₀ + ε)) := by
  set c := chartAt E p
  have hc : c ∈ atlas E X := chart_mem_atlas E p
  have hpU : c p ∈ (S.metric c hc).U := by rw [S.domain]; exact c.map_source (mem_chart_source E p)
  obtain ⟨ε, hε, σ, hσ0, hσ'0, hσ⟩ := LorentzMetric.exists_geodesic hpU v t₀
  set γ : ℝ → X := fun s => c.symm (σ s)
  have htgt : ∀ s ∈ Ioo (t₀ - ε) (t₀ + ε), σ s ∈ c.target := fun s hs => by
    have := hσ.mem_U s hs; rwa [S.domain] at this
  have hsrc : ∀ s ∈ Ioo (t₀ - ε) (t₀ + ε), γ s ∈ c.source := fun s hs => c.map_target (htgt s hs)
  have hcγ : EqOn σ (fun s => c (γ s)) (Ioo (t₀ - ε) (t₀ + ε)) := fun s hs => by
    simp only [γ, c.right_inv (htgt s hs)]
  have hγ0 : γ t₀ = p := by simp only [γ, hσ0, c.left_inv (mem_chart_source E p)]
  have ht₀ : t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  refine ⟨ε, hε, γ, hγ0, ?_, isOpen_Ioo, isPreconnected_Ioo, ⟨t₀, ht₀⟩, fun t ht =>
    ⟨c, hc, Ioo (t₀ - ε) (t₀ + ε), ht, subset_rfl, hsrc, hσ.congr hcγ⟩⟩
  have hev : (fun s => c (γ s)) =ᶠ[𝓝 t₀] σ :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht₀) fun s hs => (hcγ hs).symm
  simp only [vel, hγ0]
  rw [hev.deriv_eq, hσ'0]

/-- A space-time geodesic restricted (or congruent) on a connected open subinterval. -/
theorem IsSpacetimeGeodesic.congr_mono {γ γ' : ℝ → X} {I J : Set ℝ}
    (h : S.IsSpacetimeGeodesic γ I) (hJ : IsOpen J) (hJc : IsPreconnected J) (hJn : J.Nonempty)
    (hJI : J ⊆ I) (heq : EqOn γ γ' J) : S.IsSpacetimeGeodesic γ' J := by
  refine ⟨hJ, hJc, hJn, fun t ht => ?_⟩
  obtain ⟨e, he, K, htK, -, hKe, hgeo⟩ := h.2.2.2 t (hJI ht)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hgeo.isOpen.inter hJ) t ⟨htK, ht⟩
  set L := Ioo (t - ε) (t + ε)
  have hLsub : L ⊆ K ∩ J := fun s hs => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have htL : t ∈ L := ⟨by linarith, by linarith⟩
  refine ⟨e, he, L, htL, fun s hs => (hLsub hs).2, fun s hs => heq (hLsub hs).2 ▸ hKe s (hLsub hs).1,
    ?_⟩
  exact (hgeo.mono isOpen_Ioo isPreconnected_Ioo ⟨t, htL⟩ fun s hs => (hLsub hs).1).congr
    fun s hs => by simp only [heq (hLsub hs).2]

/-- Maximal space-time geodesic (same affine parameter): no space-time geodesic on a larger
interval extends it. -/
def IsMaximalSpacetimeGeodesic (γ : ℝ → X) (I : Set ℝ) : Prop :=
  S.IsSpacetimeGeodesic γ I ∧ ∀ (γ' : ℝ → X) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → I ⊆ J →
    EqOn γ γ' I → J ⊆ I

/-- **Maximal extension across charts.**  For initial data `(p, v)` at `t₀` there is a maximal
space-time geodesic with these data, and every space-time geodesic with the same data at `t₀` is a
restriction of it. -/
theorem exists_maximal_spacetimeGeodesic (p : X) (v : E) (t₀ : ℝ) :
    ∃ (γ : ℝ → X) (I : Set ℝ), t₀ ∈ I ∧ γ t₀ = p ∧ vel (E := E) γ t₀ = v ∧
      S.IsMaximalSpacetimeGeodesic γ I ∧
      ∀ (γ' : ℝ → X) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → t₀ ∈ J → γ' t₀ = p →
        vel (E := E) γ' t₀ = v → J ⊆ I ∧ EqOn γ' γ J := by
  classical
  set G : Set (Set ℝ) := {J | ∃ γ' : ℝ → X, S.IsSpacetimeGeodesic γ' J ∧ t₀ ∈ J ∧ γ' t₀ = p ∧
    vel (E := E) γ' t₀ = v}
  set I := ⋃₀ G
  have hmem : ∀ t ∈ I, ∃ J γ', S.IsSpacetimeGeodesic γ' J ∧ t₀ ∈ J ∧ γ' t₀ = p ∧
      vel (E := E) γ' t₀ = v ∧ t ∈ J := by
    rintro t ⟨J, ⟨γ', hγ'⟩, htJ⟩; exact ⟨J, γ', hγ'.1, hγ'.2.1, hγ'.2.2.1, hγ'.2.2.2, htJ⟩
  obtain ⟨ε₀, hε₀, γ₀, hγ₀0, hγ₀v, hγ₀⟩ := S.exists_spacetimeGeodesic p v t₀
  have ht₀I₀ : t₀ ∈ Ioo (t₀ - ε₀) (t₀ + ε₀) := ⟨by linarith, by linarith⟩
  have ht₀I : t₀ ∈ I := ⟨_, ⟨γ₀, hγ₀, ht₀I₀, hγ₀0, hγ₀v⟩, ht₀I₀⟩
  have hch : ∀ t, ∃ J γ', t ∈ I → (S.IsSpacetimeGeodesic γ' J ∧ t₀ ∈ J ∧ γ' t₀ = p ∧
      vel (E := E) γ' t₀ = v ∧ t ∈ J) := by
    intro t
    by_cases ht : t ∈ I
    · obtain ⟨J, γ', h⟩ := hmem t ht; exact ⟨J, γ', fun _ => h⟩
    · exact ⟨∅, γ₀, fun h => absurd h ht⟩
  choose Jf γf hf using hch
  set γ : ℝ → X := fun t => γf t t
  -- any member agrees with `γ` on its interval
  have hagree : ∀ (γ' : ℝ → X) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → t₀ ∈ J → γ' t₀ = p →
      vel (E := E) γ' t₀ = v → EqOn γ' γ J := by
    intro γ' J hγ' h0J hp hv t htJ
    have htI : t ∈ I := ⟨J, ⟨γ', hγ', h0J, hp, hv⟩, htJ⟩
    obtain ⟨hg, h0, hp', hv', htJ'⟩ := hf t htI
    exact ((hγ'.eqOn S hg h0J h0 (hp.trans hp'.symm) (hv.trans hv'.symm)).1 ⟨htJ, htJ'⟩)
  have hIo : IsOpen I := isOpen_sUnion fun J ⟨γ', hγ', _⟩ => hγ'.1
  have hIc : IsPreconnected I :=
    isPreconnected_sUnion t₀ G (fun J ⟨_, _, h0, _⟩ => h0) fun J ⟨_, hγ', _⟩ => hγ'.2.1
  have hgeo : S.IsSpacetimeGeodesic γ I := by
    refine ⟨hIo, hIc, ⟨t₀, ht₀I⟩, fun t ht => ?_⟩
    obtain ⟨hg, h0, hp', hv', htJ'⟩ := hf t ht
    have hJI : Jf t ⊆ I := fun r hr => ⟨Jf t, ⟨γf t, hg, h0, hp', hv'⟩, hr⟩
    have hcm := hg.congr_mono S hg.1 hg.2.1 hg.2.2.1 subset_rfl (hagree _ _ hg h0 hp' hv')
    obtain ⟨e, he, K, htK, hKJ, hKe, hK⟩ := hcm.2.2.2 t htJ'
    exact ⟨e, he, K, htK, hKJ.trans hJI, hKe, hK⟩
  have hγ0 : γ t₀ = p := by
    obtain ⟨hg, h0, hp', hv', _⟩ := hf t₀ ht₀I
    rw [← hagree _ _ hg h0 hp' hv' h0]; exact hp'
  have hγv : vel (E := E) γ t₀ = v := by
    obtain ⟨hg, h0, hp', hv', _⟩ := hf t₀ ht₀I
    have hev : γf t₀ =ᶠ[𝓝 t₀] γ :=
      Filter.mem_of_superset (hg.1.mem_nhds h0) (hagree _ _ hg h0 hp' hv')
    rw [← vel_congr hev]; exact hv'
  refine ⟨γ, I, ht₀I, hγ0, hγv, ⟨hgeo, fun γ' J hγ' hIJ heq => ?_⟩, fun γ' J hγ' h0J hp hv =>
    ⟨fun t htJ => ⟨J, ⟨γ', hγ', h0J, hp, hv⟩, htJ⟩, hagree γ' J hγ' h0J hp hv⟩⟩
  have hp' : γ' t₀ = p := (heq ht₀I).symm.trans hγ0
  have hv' : vel (E := E) γ' t₀ = v := by
    have hev : γ =ᶠ[𝓝 t₀] γ' := Filter.mem_of_superset (hIo.mem_nhds ht₀I) heq
    rw [← vel_congr hev]; exact hγv
  exact fun t htJ => ⟨J, ⟨γ', hγ', hIJ ht₀I, hp', hv'⟩, htJ⟩

/-! ### Parallel transport along a space-time geodesic -/

/-- `V` is parallel along `γ` at `t` (differentiable in charts, `D_tV = 0`). -/
def ParallelAt (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : Prop :=
  DifferentiableAt ℝ (rep (chartAt E (γ t)) γ V) t ∧ S.covDA γ V t = 0

def IsParallelAlong (γ : ℝ → X) (V : ℝ → E) (I : Set ℝ) : Prop := ∀ t ∈ I, S.ParallelAt γ V t

theorem ParallelAt.congr {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (h : V =ᶠ[𝓝 t] W)
    (hV : S.ParallelAt γ V t) : S.ParallelAt γ W t :=
  ⟨hV.1.congr_of_eventuallyEq (rep_congr h).symm, (S.covDA_congr h).symm.trans hV.2⟩

/-- **Chart dictionary for parallel fields.** -/
theorem parallelAt_iff_chart {γ : ℝ → X} {V : ℝ → E} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    S.ParallelAt γ V t ↔ HasDerivAt (rep e γ V)
      (-(S.metric e he).Γ (e (γ t)) (deriv (fun s => e (γ s)) t) (rep e γ V t)) t := by
  have hc := chart_mem_atlas E (γ t)
  have htc := mem_chart_source E (γ t)
  constructor
  · rintro ⟨hd, h0⟩
    have hde := differentiableAt_rep hγ hc he htc ht hd
    have h1 := S.rep_covDA hγ hd he ht
    rw [show rep e γ (S.covDA γ V) t = 0 by simp [rep, h0]] at h1
    have : deriv (rep e γ V) t = -(S.metric e he).Γ (e (γ t)) (deriv (fun s => e (γ s)) t)
        (rep e γ V t) := by
      simp only [LorentzMetric.covD] at h1; exact eq_neg_of_add_eq_zero_left h1.symm
    rw [← this]; exact hde.hasDerivAt
  · intro h
    have hd := differentiableAt_rep hγ he hc ht htc h.differentiableAt
    refine ⟨hd, ?_⟩
    have h1 := S.rep_covDA hγ hd he ht
    have h2 : (S.metric e he).covD (fun s => e (γ s)) (rep e γ V) t = 0 := by
      simp only [LorentzMetric.covD, h.deriv, neg_add_cancel]
    rw [h2] at h1
    exact trD_injective hc he htc ht (by simpa [rep] using h1)

/-- **Uniqueness of parallel fields** along a space-time geodesic, on any connected open
subinterval (not assumed inside one chart). -/
theorem IsParallelAlong.eqOn {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {K : Set ℝ} (hKo : IsOpen K) (hKc : IsPreconnected K) (hKI : K ⊆ I) {V W : ℝ → E}
    (hV : S.IsParallelAlong γ V K) (hW : S.IsParallelAlong γ W K) {s : ℝ} (hs : s ∈ K)
    (h0 : V s = W s) : EqOn V W K := by
  refine subset_of_open_closed (A := {r | V r = W r}) hKc ?_ ?_ hs h0
  · intro r hr hVW
    have hc := chart_mem_atlas E (γ r)
    have hrc := mem_chart_source E (γ r)
    obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart hKo hr (hγ.continuousAt S (hKI hr)) hrc
    have hrL : r ∈ Ioo (r - ε) (r + ε) := ⟨by linarith, by linarith⟩
    have hd : ∀ r' ∈ Ioo (r - ε) (r + ε), CurveDiffAt (E := E) γ r' := fun r' hr' =>
      hγ.curveDiffAt S (hKI (hsub hr'))
    have hg := hγ.chart_Ioo S hc hε (hsub.trans hKI) hse
    have hγc : ContinuousAt (fun s => chartAt E (γ r) (γ s)) r := (hg.hasDerivAt r hrL).continuousAt
    have hΓc : ContinuousAt (fun r' => (S.metric _ hc).Γ (chartAt E (γ r) (γ r'))) r :=
      ContinuousAt.comp (g := (S.metric _ hc).Γ) (f := fun s => chartAt E (γ r) (γ s)) (x := r)
        ((S.metric _ hc).differentiableAt_Γ (hg.mem_U r hrL)).continuousAt hγc
    have heq := linear_eventuallyEq (A := fun r' => -(S.metric _ hc).Γ (chartAt E (γ r) (γ r'))
        (deriv (fun s => chartAt E (γ r) (γ s)) r'))
      (α := rep (chartAt E (γ r)) γ V) (β := rep (chartAt E (γ r)) γ W)
      (hΓc.clm_apply (hg.hasDerivAt_deriv r hrL).continuousAt).neg
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hrL) fun r' hr' =>
        (S.parallelAt_iff_chart (hd r' hr') hc (hse r' hr')).1 (hV r' (hsub hr')))
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hrL) fun r' hr' =>
        (S.parallelAt_iff_chart (hd r' hr') hc (hse r' hr')).1 (hW r' (hsub hr')))
      (by simp only [rep]; rw [show V r = W r from hVW])
    filter_upwards [heq, isOpen_Ioo.mem_nhds hrL] with r' h' hr'
    rw [← pref_rep hc (hse r' hr') (V := V), ← pref_rep hc (hse r' hr') (V := W)]
    simp only [pref, h']
  · intro r hr hfreq
    have hrc := mem_chart_source E (γ r)
    have := tendsto_nhds_unique_of_frequently_eq (hV r hr).1.continuousAt (hW r hr).1.continuousAt
      (hfreq.mono fun r' hr' => by simp only [rep]; rw [show V r' = W r' from hr'])
    simpa [rep, trD_self hrc] using this

/-- **Parallel transport along a space-time geodesic on its whole interval**, with arbitrary
initial vector (in the preferred chart at `γ t₀`). -/
theorem exists_parallelAlong {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) (v : E) : ∃ V, S.IsParallelAlong γ V I ∧ V t₀ = v := by
  refine glue_exists hγ.2.1 (S.ParallelAt γ) (fun V t => V t)
    (fun h hV => ParallelAt.congr S h hV) (fun h => h.self_of_nhds) ?_
    (fun hKo hKc hKI hV hW s hs h0 => IsParallelAlong.eqOn S hγ hKo hKc hKI hV hW hs h0) ht₀ v
  intro t ht
  have hc := chart_mem_atlas E (γ t)
  have htc := mem_chart_source E (γ t)
  obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart hγ.1 ht (hγ.continuousAt S ht) htc
  have hg := hγ.chart_Ioo S hc hε hsub hse
  have hK : Ioo (t - ε / 2) (t + ε / 2) ⊆ Ioo (t - ε) (t + ε) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  refine ⟨Ioo (t - ε / 2) (t + ε / 2), isOpen_Ioo, isPreconnected_Ioo,
    ⟨by linarith, by linarith⟩, hK.trans hsub, fun s hs b => ?_⟩
  obtain ⟨W, hW0, hW⟩ := (S.metric _ hc).exists_parallel hg (c := t - ε / 2) (d := t + ε / 2)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (t₀ := s) ⟨hs.1.le, hs.2.le⟩
    (trD (chartAt E (γ s)) (chartAt E (γ t)) (γ s) b)
  refine ⟨pref (chartAt E (γ t)) γ W, fun r hr => ?_, ?_⟩
  · have hrep : rep (chartAt E (γ t)) γ (pref (chartAt E (γ t)) γ W) =ᶠ[𝓝 r] W :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) fun r' hr' => rep_pref hc (hse r' (hK hr'))
    rw [S.parallelAt_iff_chart (hγ.curveDiffAt S (hsub (hK hr))) hc (hse r (hK hr)),
      hrep.self_of_nhds]
    exact (hW r ⟨hr.1.le, hr.2.le⟩).congr_of_eventuallyEq hrep
  · simp only [pref, hW0]
    exact trD_inv (chart_mem_atlas E (γ s)) hc (mem_chart_source E (γ s)) (hse s (hK hs)) b

/-- Parallel transport preserves the pairing. -/
theorem IsParallelAlong.gA_const {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {V W : ℝ → E} (hV : S.IsParallelAlong γ V I) (hW : S.IsParallelAlong γ W I) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) : S.gA γ V W s = S.gA γ V W t := by
  have hd : ∀ u ∈ I, HasDerivAt (S.gA γ V W) 0 u := fun u hu => by
    have := S.hasDerivAt_gA (hγ.curveDiffAt S hu) (hV u hu).1 (hW u hu).1
    rwa [show S.gA γ (S.covDA γ V) W u + S.gA γ V (S.covDA γ W) u = 0 by
      simp [gA, (hV u hu).2, (hW u hu).2]] at this
  exact hγ.1.is_const_of_deriv_eq_zero hγ.2.1 (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u hu).deriv) hs ht

/-! ### Jacobi fields along a space-time geodesic -/

/-- `J` satisfies the Jacobi equation `D_t²J + R(J,γ')γ' = 0` at `t` (intrinsic form). -/
def JacobiAt (γ : ℝ → X) (J : ℝ → E) (t : ℝ) : Prop :=
  DifferentiableAt ℝ (rep (chartAt E (γ t)) γ J) t ∧
    DifferentiableAt ℝ (rep (chartAt E (γ t)) γ (S.covDA γ J)) t ∧
    S.covDA γ (S.covDA γ J) t + S.riemA γ J (vel γ) (vel γ) t = 0

def IsJacobiAlong (γ : ℝ → X) (J : ℝ → E) (I : Set ℝ) : Prop := ∀ t ∈ I, S.JacobiAt γ J t

theorem JacobiAt.congr {γ : ℝ → X} {J J' : ℝ → E} {t : ℝ} (h : J =ᶠ[𝓝 t] J')
    (hJ : S.JacobiAt γ J t) : S.JacobiAt γ J' t := by
  have hc := S.covDA_eventuallyEq (γ := γ) h
  refine ⟨hJ.1.congr_of_eventuallyEq (rep_congr h).symm,
    hJ.2.1.congr_of_eventuallyEq (rep_congr hc).symm, ?_⟩
  rw [← S.covDA_congr hc, show S.riemA γ J' (vel γ) (vel γ) t = S.riemA γ J (vel γ) (vel γ) t by
    simp only [riemA, h.self_of_nhds]]
  exact hJ.2.2

/-- On an open set mapped into a chart, the chart representative of `D_t J` is the chart covariant
derivative of the representative of `J` (germ form). -/
theorem rep_covDA_eventuallyEq {γ : ℝ → X} {I K : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    (hK : IsOpen K) (hKI : K ⊆ I) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hKe : ∀ s ∈ K, γ s ∈ e.source) {J : ℝ → E} (hJ : ∀ s ∈ K, DifferentiableAt ℝ (rep e γ J) s)
    {t : ℝ} (ht : t ∈ K) :
    rep e γ (S.covDA γ J) =ᶠ[𝓝 t] (S.metric e he).covD (fun s => e (γ s)) (rep e γ J) :=
  Filter.mem_of_superset (hK.mem_nhds ht) fun s hs =>
    S.rep_covDA (hγ.curveDiffAt S (hKI hs))
      (differentiableAt_rep (hγ.curveDiffAt S (hKI hs)) he (chart_mem_atlas E (γ s)) (hKe s hs)
        (mem_chart_source E (γ s)) (hJ s hs)) he (hKe s hs)

/-- **Chart dictionary for Jacobi fields**: on an open subinterval mapped into a chart `e`, the
intrinsic Jacobi equation holds iff the chart representative is a chart Jacobi field. -/
theorem isJacobiAlong_iff_chart {γ : ℝ → X} {I K : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    (hK : IsOpen K) (hKI : K ⊆ I) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hKe : ∀ s ∈ K, γ s ∈ e.source) {J : ℝ → E} :
    S.IsJacobiAlong γ J K ↔ (S.metric e he).IsJacobiField (fun s => e (γ s)) (rep e γ J) K := by
  have hd : ∀ s ∈ K, CurveDiffAt (E := E) γ s := fun s hs => hγ.curveDiffAt S (hKI hs)
  have hcs : ∀ s ∈ K, chartAt E (γ s) ∈ atlas E X := fun s _ => chart_mem_atlas E (γ s)
  have hms : ∀ s ∈ K, γ s ∈ (chartAt E (γ s)).source := fun s _ => mem_chart_source E (γ s)
  constructor
  · intro hJ t ht
    have hJe : ∀ s ∈ K, DifferentiableAt ℝ (rep e γ J) s := fun s hs =>
      differentiableAt_rep (hd s hs) (hcs s hs) he (hms s hs) (hKe s hs) (hJ s hs).1
    have hev := S.rep_covDA_eventuallyEq hγ hK hKI he hKe hJe ht
    have hPe : DifferentiableAt ℝ (rep e γ (S.covDA γ J)) t :=
      differentiableAt_rep (hd t ht) (hcs t ht) he (hms t ht) (hKe t ht) (hJ t ht).2.1
    refine ⟨hJe t ht, hPe.congr_of_eventuallyEq hev.symm, ?_⟩
    rw [← LorentzMetric.covD_congr Filter.EventuallyEq.rfl hev,
      ← S.rep_covDA (hd t ht) (hJ t ht).2.1 he (hKe t ht),
      deriv_chart (hd t ht) he (hKe t ht), ← S.riemA_chart he (hKe t ht)]
    simp only [rep, ← map_add, (hJ t ht).2.2, map_zero]
  · intro hJ t ht
    have hJe : ∀ s ∈ K, DifferentiableAt ℝ (rep e γ J) s := fun s hs => (hJ s hs).1
    have hev := S.rep_covDA_eventuallyEq hγ hK hKI he hKe hJe ht
    have hPe : DifferentiableAt ℝ (rep e γ (S.covDA γ J)) t :=
      (hJ t ht).2.1.congr_of_eventuallyEq hev
    have hPc := differentiableAt_rep (hd t ht) he (hcs t ht) (hKe t ht) (hms t ht) hPe
    refine ⟨differentiableAt_rep (hd t ht) he (hcs t ht) (hKe t ht) (hms t ht) (hJe t ht),
      hPc, ?_⟩
    have h3 := (hJ t ht).2.2
    rw [← LorentzMetric.covD_congr Filter.EventuallyEq.rfl hev,
      ← S.rep_covDA (hd t ht) hPc he (hKe t ht),
      deriv_chart (hd t ht) he (hKe t ht), ← S.riemA_chart he (hKe t ht)] at h3
    simp only [rep, ← map_add] at h3
    exact trD_injective (hcs t ht) he (hms t ht) (hKe t ht) (h3.trans (map_zero _).symm)

/-- **Uniqueness of Jacobi fields** along a space-time geodesic from `(J, D_tJ)` at one point, on
any connected open subinterval. -/
theorem IsJacobiAlong.eqOn {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {K : Set ℝ} (hKo : IsOpen K) (hKc : IsPreconnected K) (hKI : K ⊆ I) {J₁ J₂ : ℝ → E}
    (h₁ : S.IsJacobiAlong γ J₁ K) (h₂ : S.IsJacobiAlong γ J₂ K) {s : ℝ} (hs : s ∈ K)
    (hJ : J₁ s = J₂ s) (hP : S.covDA γ J₁ s = S.covDA γ J₂ s) : EqOn J₁ J₂ K := by
  have key : K ⊆ {r | J₁ r = J₂ r ∧ S.covDA γ J₁ r = S.covDA γ J₂ r} := by
    refine subset_of_open_closed hKc ?_ ?_ hs ⟨hJ, hP⟩
    · rintro r hr ⟨hJr, hPr⟩
      have hc := chart_mem_atlas E (γ r)
      have hrc := mem_chart_source E (γ r)
      obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart hKo hr (hγ.continuousAt S (hKI hr)) hrc
      have hrL : r ∈ Ioo (r - ε) (r + ε) := ⟨by linarith, by linarith⟩
      have hg := hγ.chart_Ioo S hc hε (hsub.trans hKI) hse
      have hL := fun {J} (hJ : S.IsJacobiAlong γ J K) =>
        (S.isJacobiAlong_iff_chart hγ isOpen_Ioo (hsub.trans hKI) hc hse (J := J)).1
          fun r' hr' => hJ r' (hsub hr')
      have hcov : ∀ {J}, S.IsJacobiAlong γ J K →
          (S.metric _ hc).covD (fun s => chartAt E (γ r) (γ s)) (rep (chartAt E (γ r)) γ J) r =
            S.covDA γ J r := fun {J} hJ => by
        rw [← S.rep_covDA (hγ.curveDiffAt S (hKI hr)) (hJ r hr).1 hc hrc, rep_chartAt]
      have heq := LorentzMetric.IsJacobiField.eventuallyEq hg isOpen_Ioo subset_rfl (hL h₁) (hL h₂)
        hrL (by simp only [rep, hJr]) (by rw [hcov h₁, hcov h₂, hPr])
      have hJJ : J₁ =ᶠ[𝓝 r] J₂ := by
        filter_upwards [heq, isOpen_Ioo.mem_nhds hrL] with r' h' hr'
        rw [← pref_rep hc (hse r' hr') (V := J₁), ← pref_rep hc (hse r' hr') (V := J₂)]
        simp only [pref, h']
      filter_upwards [hJJ.eventuallyEq_nhds] with r' h'
      exact ⟨h'.self_of_nhds, S.covDA_congr h'⟩
    · intro r hr hfreq
      have hrc := mem_chart_source E (γ r)
      have e1 := tendsto_nhds_unique_of_frequently_eq (h₁ r hr).1.continuousAt
        (h₂ r hr).1.continuousAt
        (hfreq.mono fun r' hr' => by simp only [rep]; rw [hr'.1])
      have e2 := tendsto_nhds_unique_of_frequently_eq (h₁ r hr).2.1.continuousAt
        (h₂ r hr).2.1.continuousAt
        (hfreq.mono fun r' hr' => by simp only [rep]; rw [hr'.2])
      simp only [rep, trD_self hrc, ContinuousLinearMap.id_apply] at e1 e2
      exact ⟨e1, e2⟩
  exact fun r hr => (key hr).1

/-- Local solvability of the Jacobi equation with arbitrary data (chart neighbourhoods). -/
theorem jacobi_local_solvable {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) (t : ℝ)
    (ht : t ∈ I) : ∃ K, IsOpen K ∧ IsPreconnected K ∧ t ∈ K ∧ K ⊆ I ∧
      ∀ s ∈ K, ∀ b : E × E, ∃ J, (∀ r ∈ K, S.JacobiAt γ J r) ∧ (J s, S.covDA γ J s) = b := by
  have hc := chart_mem_atlas E (γ t)
  have htc := mem_chart_source E (γ t)
  obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart hγ.1 ht (hγ.continuousAt S ht) htc
  have hg := hγ.chart_Ioo S hc hε hsub hse
  have hK : Ioo (t - ε / 2) (t + ε / 2) ⊆ Ioo (t - ε) (t + ε) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  refine ⟨Ioo (t - ε / 2) (t + ε / 2), isOpen_Ioo, isPreconnected_Ioo,
    ⟨by linarith, by linarith⟩, hK.trans hsub, fun s hs b => ?_⟩
  obtain ⟨Jc, hJ0, hP0, hJc⟩ := (S.metric _ hc).exists_jacobi hg (c := t - ε / 2)
    (d := t + ε / 2) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (t₀ := s)
    ⟨hs.1.le, hs.2.le⟩ (trD (chartAt E (γ s)) (chartAt E (γ t)) (γ s) b.1)
    (trD (chartAt E (γ s)) (chartAt E (γ t)) (γ s) b.2)
  have hKe : ∀ r ∈ Ioo (t - ε / 2) (t + ε / 2), γ r ∈ (chartAt E (γ t)).source :=
    fun r hr => hse r (hK hr)
  have hrep : EqOn (rep (chartAt E (γ t)) γ (pref (chartAt E (γ t)) γ Jc)) Jc
      (Ioo (t - ε / 2) (t + ε / 2)) := fun r hr => rep_pref hc (hKe r hr)
  have hJac : S.IsJacobiAlong γ (pref (chartAt E (γ t)) γ Jc) (Ioo (t - ε / 2) (t + ε / 2)) :=
    (S.isJacobiAlong_iff_chart hγ isOpen_Ioo (hK.trans hsub) hc hKe).2
      ((hJc.mono Ioo_subset_Icc_self).congr isOpen_Ioo fun r hr => (hrep hr).symm)
  refine ⟨pref (chartAt E (γ t)) γ Jc, hJac, Prod.ext ?_ ?_⟩
  · simp only [pref, hJ0]
    exact trD_inv (chart_mem_atlas E (γ s)) hc (mem_chart_source E (γ s)) (hKe s hs) b.1
  · have hev : rep (chartAt E (γ t)) γ (pref (chartAt E (γ t)) γ Jc) =ᶠ[𝓝 s] Jc :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) fun r hr => hrep hr
    have h1 := S.rep_covDA (hγ.curveDiffAt S (hsub (hK hs))) (hJac s hs).1 hc (hKe s hs)
    rw [LorentzMetric.covD_congr Filter.EventuallyEq.rfl hev, hP0] at h1
    exact trD_injective (chart_mem_atlas E (γ s)) hc (mem_chart_source E (γ s)) (hKe s hs) h1

/-- **Jacobi fields along a space-time geodesic on its whole interval** with arbitrary initial data
`(J(t₀), D_tJ(t₀))`. -/
theorem exists_jacobiAlong {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) (j p : E) : ∃ J, S.IsJacobiAlong γ J I ∧ J t₀ = j ∧ S.covDA γ J t₀ = p := by
  have hex : ∀ t ∈ I, ∃ K, IsOpen K ∧ IsPreconnected K ∧ t ∈ K ∧ K ⊆ I ∧
      ∀ s ∈ K, ∀ b : E × E, ∃ J, (∀ r ∈ K, S.JacobiAt γ J r) ∧ (J s, S.covDA γ J s) = b := by
    intro t ht
    exact S.jacobi_local_solvable hγ t ht
  obtain ⟨J, hJ, h0⟩ := glue_exists hγ.2.1 (S.JacobiAt γ) (fun J t => (J t, S.covDA γ J t))
    (fun h hJ => JacobiAt.congr S h hJ)
    (fun h => by simp only [h.self_of_nhds, S.covDA_congr h]) hex
    (fun hKo hKc hKI hJ₁ hJ₂ s hs h0 => IsJacobiAlong.eqOn S hγ hKo hKc hKI hJ₁ hJ₂ hs
      (congrArg Prod.fst h0) (congrArg Prod.snd h0)) ht₀ (j, p)
  exact ⟨J, hJ, congrArg Prod.fst h0, congrArg Prod.snd h0⟩
/-- **Linearity**: finite linear combinations of Jacobi fields are Jacobi fields, and `D_t` is
linear on them. -/
theorem IsJacobiAlong.sum {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) {J : ι → ℝ → E} (hJ : ∀ j ∈ s, S.IsJacobiAlong γ (J j) I) :
    S.IsJacobiAlong γ (fun τ => ∑ j ∈ s, c j • J j τ) I ∧
      ∀ t ∈ I, S.covDA γ (fun τ => ∑ j ∈ s, c j • J j τ) t = ∑ j ∈ s, c j • S.covDA γ (J j) t := by
  have loc : ∀ t ∈ I, S.JacobiAt γ (fun τ => ∑ j ∈ s, c j • J j τ) t ∧
      S.covDA γ (fun τ => ∑ j ∈ s, c j • J j τ) t = ∑ j ∈ s, c j • S.covDA γ (J j) t := by
    intro t ht
    have hc := chart_mem_atlas E (γ t)
    have htc := mem_chart_source E (γ t)
    obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart hγ.1 ht (hγ.continuousAt S ht) htc
    have htL : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
    have hJc : ∀ j ∈ s, (S.metric _ hc).IsJacobiField (fun r => chartAt E (γ t) (γ r))
        (rep (chartAt E (γ t)) γ (J j)) (Ioo (t - ε) (t + ε)) := fun j hj =>
      (S.isJacobiAlong_iff_chart hγ isOpen_Ioo hsub hc hse).1 fun r hr => hJ j hj r (hsub hr)
    have hrep : rep (chartAt E (γ t)) γ (fun τ => ∑ j ∈ s, c j • J j τ) =
        fun τ => ∑ j ∈ s, c j • rep (chartAt E (γ t)) γ (J j) τ := by
      funext τ; simp [rep, map_sum, map_smul]
    have hsum : (S.metric _ hc).IsJacobiField (fun r => chartAt E (γ t) (γ r))
        (rep (chartAt E (γ t)) γ (fun τ => ∑ j ∈ s, c j • J j τ)) (Ioo (t - ε) (t + ε)) := by
      rw [hrep]; exact LorentzMetric.IsJacobiField.sum _ isOpen_Ioo s c hJc
    have hJa := (S.isJacobiAlong_iff_chart hγ isOpen_Ioo hsub hc hse).2 hsum
    refine ⟨hJa t htL, ?_⟩
    have h1 := S.rep_covDA (hγ.curveDiffAt S ht) (hJa t htL).1 hc htc
    rw [rep_chartAt, hrep, LorentzMetric.covD_sum _ s c _ fun j hj => (hJc j hj t htL).1] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← S.rep_covDA (hγ.curveDiffAt S ht) (hJ j hj t ht).1 hc htc, rep_chartAt]
  exact ⟨fun t ht => (loc t ht).1, fun t ht => (loc t ht).2⟩

end LorentzSpacetime

end SingularityLab.Geometry
