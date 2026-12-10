import SingularityLab.Geometry.C2CompactProp
import SingularityLab.Geometry.SG22Spec

/-!
# SG-22 C: the common family on a compact segment (`FamilyProps`)

* `LocRep.outFlow`: at any `LocRep` point and any output atlas chart `e'` containing the point,
  a fresh SG-21 local flow `Φ'` of `e'` (anchored at that time, with its actual initial-value
  derivative and first variation equation) represents the family's `e'`-readings on a uniform box,
  composed with the actual `C¹` reading map at the anchor (SG-21 uniqueness).
* `exists_compact`: for any space-time geodesic, any `a ≤ b`, `[a,b] ⊆ I`, `t₀ ∈ [a,b]`: a closed
  `[L,R] ⊆ I` with `L < a`, `b < R`, and (finite-cover tube lemma `generalized_tube_lemma` on
  `[L,R] × {z₀}`) one open `V ∋ z₀` with every `(t,z) ∈ [L,R] × V` a `LocRep` point; the family
  `famC` satisfies the SG-22 `FamilyProps` on `J = Ioo L R`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e₀ : OpenPartialHomeomorph X E} {t₀ : ℝ}

/-- The chart reading of a slice of a chart phase flow is the flow itself. -/
theorem phaseRead_phaseCurve {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {t₁ ε : ℝ}
    {W : Set (E × E)} {Φ : ℝ × (E × E) → E × E} (hΦ : (S.metric e he).IsC1PhaseFlow t₁ ε W Φ)
    {z : E × E} (hz : z ∈ W) {t : ℝ} (ht : t ∈ Ioo (t₁ - ε) (t₁ + ε)) :
    phaseRead e (phaseCurve e Φ) z t = Φ (t, z) := by
  have hev : (fun s => e (phaseCurve e Φ z s)) =ᶠ[𝓝 t] fun s => (Φ (s, z)).1 :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs => (phaseCurve_mem hΦ hz hs).2
  refine Prod.ext (phaseCurve_mem hΦ hz ht).2 ?_
  show deriv (fun s => e (phaseCurve e Φ z s)) t = (Φ (t, z)).2
  rw [hev.deriv_eq]
  exact (hasDerivAt_prod_fst (hΦ.ode z hz t ht)).deriv

/-- **Output-chart representation** of the family by a fresh SG-21 flow of that chart. -/
theorem LocRep.outFlow {t₁ : ℝ} {z₁ : E × E} (hL : S.LocRep e₀ t₀ t₁ z₁)
    {e' : OpenPartialHomeomorph X E} (he' : e' ∈ atlas E X)
    (hs : S.famC e₀ t₀ z₁ t₁ ∈ e'.source) :
    ∃ (ε' : ℝ) (W' : Set (E × E)) (Φ' : ℝ × (E × E) → E × E) (κ : ℝ) (U' : Set (E × E)),
      (S.metric e' he').IsC1PhaseFlow t₁ ε' W' Φ' ∧
      (∀ z ∈ W', ∀ t ∈ Ioo (t₁ - ε') (t₁ + ε'),
        HasFDerivAt (fun q => Φ' (t, q)) (initDeriv Φ' t z) z) ∧
      (∀ z ∈ W', initDeriv Φ' t₁ z = ContinuousLinearMap.id ℝ (E × E)) ∧
      (∀ z ∈ W', ∀ t ∈ Ioo (t₁ - ε') (t₁ + ε'), ∀ h : E × E,
        HasDerivAt (fun τ => initDeriv Φ' τ z h)
          (fderiv ℝ (S.metric e' he').geodesicField (Φ' (t, z)) (initDeriv Φ' t z h)) t) ∧
      0 < κ ∧ κ ≤ ε' ∧ IsOpen U' ∧ z₁ ∈ U' ∧
      ContDiffOn ℝ 1 (fun z => phaseRead e' (S.famC e₀ t₀) z t₁) U' ∧
      ∀ z ∈ U', phaseRead e' (S.famC e₀ t₀) z t₁ ∈ W' ∧ ∀ t ∈ Ioo (t₁ - κ) (t₁ + κ),
        S.LocRep e₀ t₀ t z ∧ S.famC e₀ t₀ z t ∈ e'.source ∧
        phaseRead e' (S.famC e₀ t₀) z t = Φ' (t, phaseRead e' (S.famC e₀ t₀) z t₁) ∧
        S.famC e₀ t₀ z t = phaseCurve e' Φ' (phaseRead e' (S.famC e₀ t₀) z t₁) t := by
  obtain ⟨a, b, U, hab, hU, hz₁U, hall⟩ := hL.box
  have hζ₁ : phaseRead e' (S.famC e₀ t₀) z₁ t₁ ∈ (S.metric e' he').phaseDom :=
    ⟨by rw [S.domain]; exact e'.map_source hs, mem_univ _⟩
  obtain ⟨ε', W', Φ', hΦ', hζW', huniq, -, hY, -, hY0, hYd, -⟩ :=
    (S.metric e' he').exists_localPhaseFlow t₁ hζ₁
  have hN : (fun q : ℝ × (E × E) => S.famC e₀ t₀ q.2 q.1) ⁻¹' e'.source ∈
      𝓝 ((t₁, z₁) : ℝ × (E × E)) :=
    hL.continuousAt.preimage_mem_nhds (e'.open_source.mem_nhds hs)
  have hB : Ioo a b ×ˢ U ∈ 𝓝 ((t₁, z₁) : ℝ × (E × E)) :=
    prod_mem_nhds (isOpen_Ioo.mem_nhds hab) (hU.mem_nhds hz₁U)
  obtain ⟨u, v, hu, ht₁u, hv, hz₁v, huv⟩ := mem_nhds_prod_iff'.1 (Filter.inter_mem hN hB)
  obtain ⟨κ₀, hκ₀, hball⟩ := Metric.isOpen_iff.1 hu t₁ ht₁u
  set κ := min κ₀ ε' with hκ_def
  have hκ : 0 < κ := lt_min hκ₀ hΦ'.pos
  have hfc : ContinuousOn (fun z => S.famC e₀ t₀ z t₁) (U ∩ v) := fun z hz =>
    (hall t₁ hab z hz.1).continuousAt_slice.continuousWithinAt
  set U₂ := (U ∩ v) ∩ (fun z => S.famC e₀ t₀ z t₁) ⁻¹' e'.source with hU₂_def
  have hU₂ : IsOpen U₂ := hfc.isOpen_inter_preimage (hU.inter hv) e'.open_source
  have hwC : ContDiffOn ℝ 1 (fun z => phaseRead e' (S.famC e₀ t₀) z t₁) U₂ := fun z hz =>
    ((hall t₁ hab z hz.1.1).read_slice he' hz.2).contDiffWithinAt
  set U' := U₂ ∩ (fun z => phaseRead e' (S.famC e₀ t₀) z t₁) ⁻¹' W' with hU'_def
  have hU' : IsOpen U' := hwC.continuousOn.isOpen_inter_preimage hU₂ hΦ'.isOpen
  have hz₁U' : z₁ ∈ U' := ⟨⟨⟨hz₁U, hz₁v⟩, hs⟩, hζW'⟩
  refine ⟨ε', W', Φ', κ, U', hΦ', hY, hY0, hYd, hκ, min_le_right _ _, hU', hz₁U',
    hwC.mono inter_subset_left, fun z hz => ⟨hz.2, ?_⟩⟩
  have hK : ∀ τ ∈ Ioo (t₁ - κ) (t₁ + κ), S.LocRep e₀ t₀ τ z ∧ S.famC e₀ t₀ z τ ∈ e'.source := by
    intro τ hτ
    have hτu : τ ∈ u := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hτ.1, hτ.2, min_le_left κ₀ ε'])
    have hmem := huv (show ((τ, z) : ℝ × (E × E)) ∈ u ×ˢ v from ⟨hτu, hz.1.1.2⟩)

    exact ⟨hall τ hmem.2.1 z hmem.2.2, hmem.1⟩
  have hKt₁ : t₁ ∈ Ioo (t₁ - κ) (t₁ + κ) := ⟨by linarith, by linarith⟩
  have hKdom : Ioo (t₁ - κ) (t₁ + κ) ⊆ S.domC e₀ t₀ z := fun τ hτ => (hK τ hτ).1.mem_dom
  have hgeo : (S.metric e' he').IsGeodesic (fun s => e' (S.famC e₀ t₀ z s))
      (Ioo (t₁ - κ) (t₁ + κ)) :=
    (famC_spec z).2.2.2.1.chart S he' isOpen_Ioo isPreconnected_Ioo ⟨t₁, hKt₁⟩ hKdom
      fun τ hτ => (hK τ hτ).2
  have hEq := huniq _ hz.2 (fun τ => phaseRead e' (S.famC e₀ t₀) z τ) (Ioo (t₁ - κ) (t₁ + κ))
    isOpen_Ioo isPreconnected_Ioo hKt₁ rfl fun τ hτ => hgeo.hasDerivAt_phase hτ
  intro t ht
  have htε : t ∈ Ioo (t₁ - ε') (t₁ + ε') :=
    ⟨by linarith [ht.1, min_le_right κ₀ ε'], by linarith [ht.2, min_le_right κ₀ ε']⟩
  have hval : phaseRead e' (S.famC e₀ t₀) z t = Φ' (t, phaseRead e' (S.famC e₀ t₀) z t₁) :=
    hEq ⟨ht, htε⟩
  refine ⟨(hK t ht).1, (hK t ht).2, hval, ?_⟩
  show S.famC e₀ t₀ z t = e'.symm (Φ' (t, phaseRead e' (S.famC e₀ t₀) z t₁)).1
  rw [← hval]
  exact (e'.left_inv (hK t ht).2).symm

/-- **The common family on a compact segment.** -/
theorem exists_compact {γ : ℝ → X} {I : Set ℝ} {a b t₀ : ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    (hab : a ≤ b) (habI : Icc a b ⊆ I) (ht₀ : t₀ ∈ Icc a b) :
    ∃ (L R : ℝ) (V : Set (E × E)), Icc L R ⊆ I ∧
      (∀ t ∈ Ioo L R, ∀ z ∈ V, S.LocRep (chartAt E (γ t₀)) t₀ t z) ∧
      EqOn γ (S.famC (chartAt E (γ t₀)) t₀ (SG22Spec.z0 (E := E) γ t₀)) I ∧

      SG22Spec.FamilyProps S γ I a b t₀ L R V (S.famC (chartAt E (γ t₀)) t₀) := by
  set e₀ := chartAt E (γ t₀) with he₀_def
  have he₀ : e₀ ∈ atlas E X := chart_mem_atlas E (γ t₀)
  have hγ₀ : γ t₀ ∈ e₀.source := mem_chart_source E (γ t₀)
  have ht₀I : t₀ ∈ I := habI ht₀
  have hz0 : SG22Spec.z0 (E := E) γ t₀ = (e₀ (γ t₀), deriv (fun t => e₀ (γ t)) t₀) := rfl
  set z₀ := SG22Spec.z0 (E := E) γ t₀ with hz₀_def

  obtain ⟨⟨hID, hEqγ⟩, hloc⟩ := locRep_along (S := S) (t₀ := t₀) he₀ hγ ht₀I hγ₀
  rw [← hz0] at hID hEqγ hloc
  obtain ⟨ε₀, V₀, Φ₀, hΦ₀, hz₀V₀, hbase⟩ :=
    locRep_base (S := S) (t₀ := t₀) he₀ (z₀ := z₀) (e₀.map_source hγ₀)
  -- the closed segment `[L,R] ⊆ I`
  obtain ⟨εa, hεa, hba⟩ := Metric.isOpen_iff.1 hγ.1 a (habI ⟨le_refl a, hab⟩)
  obtain ⟨εb, hεb, hbb⟩ := Metric.isOpen_iff.1 hγ.1 b (habI ⟨hab, le_refl b⟩)
  set L := a - εa / 2 with hL_def
  set R := b + εb / 2 with hR_def
  have hLa : L < a := by linarith
  have hbR : b < R := by linarith
  have hLI : L ∈ I := hba (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hRI : R ∈ I := hbb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hLR : Icc L R ⊆ I := hγ.2.1.Icc_subset hLI hRI
  -- tube lemma on `[L,R] × {z₀}`
  set Wset : Set (ℝ × (E × E)) := {p | S.LocRep e₀ t₀ p.1 p.2} with hWset_def
  have hWo : IsOpen Wset := isOpen_iff_mem_nhds.2 fun p hp =>
    (show S.LocRep e₀ t₀ p.1 p.2 from hp).eventually
  have hsub : Icc L R ×ˢ ({z₀} : Set (E × E)) ⊆ Wset := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    rw [mem_singleton_iff] at hz
    subst hz
    exact hloc t (hLR ht)
  obtain ⟨u, v, -, hv, hLRu, hz₀v, huv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hWo hsub
  set V := v ∩ V₀ with hV_def
  have hz₀V : z₀ ∈ V := ⟨hz₀v rfl, hz₀V₀⟩
  have hLR' : ∀ t ∈ Ioo L R, ∀ z ∈ V, S.LocRep e₀ t₀ t z := fun t ht z hz =>
    huv (show ((t, z) : ℝ × (E × E)) ∈ u ×ˢ v from ⟨hLRu (Ioo_subset_Icc_self ht), hz.1⟩)

  have ht₀J : t₀ ∈ Ioo L R := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hJI : Ioo L R ⊆ I := Ioo_subset_Icc_self.trans hLR
  have hJdom : ∀ z ∈ V, Ioo L R ⊆ S.domC e₀ t₀ z := fun z hz t ht => (hLR' t ht z hz).mem_dom
  have hgeoJ : ∀ z ∈ V, S.IsSpacetimeGeodesic (S.famC e₀ t₀ z) (Ioo L R) := fun z hz =>
    (famC_spec z).2.2.2.1.congr_mono S isOpen_Ioo isPreconnected_Ioo ⟨t₀, ht₀J⟩ (hJdom z hz)
      fun _ _ => rfl
  have hε₀ := hΦ₀.pos
  have ht₀ε : t₀ ∈ Ioo (t₀ - ε₀) (t₀ + ε₀) := ⟨by linarith, by linarith⟩
  refine ⟨L, R, V, hLR, hLR', hEqγ, hLa, hbR, hJI, hv.inter hΦ₀.isOpen, ?_, hz₀V, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro z hz
    have h := hΦ₀.subset hz.2
    simp only [LorentzMetricC2.phaseDom, mem_prod, S.domain] at h
    exact ⟨h.1, mem_univ _⟩
  · intro z hz
    obtain ⟨-, h2, h3, -, -⟩ := famC_spec (S := S) (e₀ := e₀) (t₀ := t₀) z
    refine ⟨hgeoJ z hz, h2, ?_, by rw [h2]; exact h3⟩
    have hev : S.famC e₀ t₀ z =ᶠ[𝓝 t₀] phaseCurve e₀ Φ₀ z :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht₀ε) fun t ht => (hbase z hz.2 t ht).2
    rw [phaseRead_congr_nhds e₀ hev, phaseRead_phaseCurve hΦ₀ hz.2 ht₀ε, hΦ₀.init z hz.2]
  · refine ⟨min ε₀ (min (t₀ - L) (R - t₀)), lt_min hε₀ (lt_min (by linarith [ht₀J.1])
      (by linarith [ht₀J.2])), fun t ht => ⟨?_, ?_⟩, fun z hz t ht => ?_⟩
    · linarith [ht.1, min_le_right ε₀ (min (t₀ - L) (R - t₀)), min_le_left (t₀ - L) (R - t₀)]
    · linarith [ht.2, min_le_right ε₀ (min (t₀ - L) (R - t₀)), min_le_right (t₀ - L) (R - t₀)]
    · have htε : t ∈ Ioo (t₀ - ε₀) (t₀ + ε₀) :=
        ⟨by linarith [ht.1, min_le_left ε₀ (min (t₀ - L) (R - t₀))],
          by linarith [ht.2, min_le_left ε₀ (min (t₀ - L) (R - t₀))]⟩
      rw [(hbase z hz.2 t htε).2]
      exact (phaseCurve_mem hΦ₀ hz.2 htε).1
  · intro t ht
    have hev : S.famC e₀ t₀ z₀ =ᶠ[𝓝 t] γ :=
      Filter.mem_of_superset (hγ.1.mem_nhds (hJI ht)) fun s hs => (hEqγ hs).symm
    exact ⟨hev.self_of_nhds, vel_congr_curve hev⟩
  · intro p hp
    exact (hLR' p.1 hp.1 p.2 hp.2).continuousAt.continuousWithinAt
  · intro e he p hp hpe
    exact (hLR' p.1 hp.1 p.2 hp.2).read he hpe
  · intro e e' he he' p hp hpe hpe'
    exact phaseRead_transition S (hgeoJ p.2 hp.2) hp.1 he he' hpe hpe'
  · intro e he p hp hpe
    obtain ⟨ε', W', Φ', κ, U', hΦ', hY, hY0, hYd, hκ, hκε, hU', hpU', hwC, hrep⟩ :=
      (hLR' p.1 hp.1 p.2 hp.2).outFlow he hpe
    have hp1 : p.1 ∈ Ioo (p.1 - κ) (p.1 + κ) := ⟨by linarith, by linarith⟩
    have hp1ε : p.1 ∈ Ioo (p.1 - ε') (p.1 + ε') := ⟨by linarith, by linarith⟩
    obtain ⟨hwW, hrepp⟩ := hrep p.2 hpU'
    have hwd : HasFDerivAt (fun z => phaseRead e (S.famC e₀ t₀) z p.1) (fderiv ℝ (fun z => phaseRead e (S.famC e₀ t₀) z p.1) p.2) p.2 :=
      ((hwC.contDiffAt (hU'.mem_nhds hpU')).differentiableAt (by norm_num)).hasFDerivAt
    -- the `e`-reading as a function of time near `p.1`
    have hevt : (fun τ => phaseRead e (S.famC e₀ t₀) p.2 τ) =ᶠ[𝓝 p.1]
        fun τ => Φ' (τ, phaseRead e (S.famC e₀ t₀) p.2 p.1) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hp1) fun τ hτ => (hrepp τ hτ).2.2.1
    -- the initial-value derivative near `p.1`
    have hfd : ∀ τ ∈ Ioo (p.1 - κ) (p.1 + κ),
        fderiv ℝ (fun q => phaseRead e (S.famC e₀ t₀) q τ) p.2 =
          (initDeriv Φ' τ (phaseRead e (S.famC e₀ t₀) p.2 p.1)).comp (fderiv ℝ (fun z => phaseRead e (S.famC e₀ t₀) z p.1) p.2) := by
      intro τ hτ
      have hτε : τ ∈ Ioo (p.1 - ε') (p.1 + ε') :=
        ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hev : (fun q => phaseRead e (S.famC e₀ t₀) q τ) =ᶠ[𝓝 p.2]
          fun q => Φ' (τ, phaseRead e (S.famC e₀ t₀) q p.1) :=
        Filter.mem_of_superset (hU'.mem_nhds hpU') fun q hq => ((hrep q hq).2 τ hτ).2.2.1
      rw [hev.fderiv_eq]
      exact ((hY (phaseRead e (S.famC e₀ t₀) p.2 p.1) hwW τ hτε).comp p.2 hwd).fderiv
    refine ⟨?_, hwd, fun h => ?_⟩
    · have hd := hΦ'.ode (phaseRead e (S.famC e₀ t₀) p.2 p.1) hwW p.1 hp1ε
      rw [hΦ'.init _ hwW] at hd
      exact hd.congr_of_eventuallyEq hevt
    · have hd := hYd (phaseRead e (S.famC e₀ t₀) p.2 p.1) hwW p.1 hp1ε (fderiv ℝ (fun z => phaseRead e (S.famC e₀ t₀) z p.1) p.2 h)
      have hev : (fun τ => fderiv ℝ (fun q => phaseRead e (S.famC e₀ t₀) q τ) p.2 h) =ᶠ[𝓝 p.1]
          fun τ => initDeriv Φ' τ (phaseRead e (S.famC e₀ t₀) p.2 p.1) (fderiv ℝ (fun z => phaseRead e (S.famC e₀ t₀) z p.1) p.2 h) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hp1) fun τ hτ => by
          rw [hfd τ hτ, ContinuousLinearMap.comp_apply]



      have h1 : initDeriv Φ' p.1 (phaseRead e (S.famC e₀ t₀) p.2 p.1) (fderiv ℝ (fun z => phaseRead e (S.famC e₀ t₀) z p.1) p.2 h) =
          fderiv ℝ (fun q => phaseRead e (S.famC e₀ t₀) q p.1) p.2 h := by
        rw [hY0 _ hwW, ContinuousLinearMap.id_apply]

      rw [h1, hΦ'.init _ hwW] at hd
      exact hd.congr_of_eventuallyEq hev

end LorentzSpacetimeC2

end SingularityLab.Geometry
