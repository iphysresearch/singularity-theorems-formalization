import SingularityLab.Geometry.C2CompactBase

/-!
# SG-22 B: the compact-segment family and its local representations

For an arbitrary `S : LorentzSpacetimeC2 E X`, an input chart `e₀` and an initial time `t₀`:

* `famC S e₀ t₀ z` (construction): the SG-19 maximal space-time geodesic with initial point
  `e₀.symm z.1` and `e₀`-velocity `z.2` (transported by the actual `trD`) at `t₀`; `domC` its
  maximal domain.  This single total family is the candidate; all regularity is proved.
* `LocRep t z` (auxiliary predicate): near `(t,z)` the family is, on an open box
  `Ioo × U`, an actual SG-21 local `C¹` phase flow `Ψ` of some atlas chart, composed with a `C¹`
  initial-data map `w : U → W`, and the box times lie in the maximal domains.
* `LocRep.read`, `LocRep.continuousAt`: joint continuity and joint `C¹` of every output-chart
  phase reading at such points (germ equality with SG-21 `phaseRead_contDiffAt`).
* `rep_of_flow`, `LocRep.extend`: one propagation step — the phase of the family at an anchor
  `T'`, read in a chart `e`, is fed into a (time-translated) SG-21 flow of `e`; SG-19
  uniqueness/maximality identifies the result with the family on the whole flow interval.
* `locRep_base`, `locRep_along`: the base box at `t₀` and the propagation along the whole
  parameter set `I` of a given space-time geodesic (connectedness, `subset_of_open_closed`).
* `LocRep.outFlow`: at any `LocRep` point and for any output chart, the family's readings
  coincide on a uniform box with a fresh SG-21 flow of that chart (with its actual
  initial-value derivative and first variation equation), composed with the actual `C¹`
  reading map at the anchor time.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem contDiffAt_comp_of_eq {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G} {f : E → F} {x : E} {y : F}
    (hg : ContDiffAt ℝ 1 g y) (hf : ContDiffAt ℝ 1 f x) (hy : f x = y) :
    ContDiffAt ℝ 1 (g ∘ f) x := by
  subst hy
  exact hg.comp x hf

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- Phase readings only depend on the germ of the curve. -/
theorem phaseRead_congr_nhds {P P' : Type*} {C : P → ℝ → X} {C' : P' → ℝ → X} {q : P} {q' : P'}
    {t : ℝ} (e' : OpenPartialHomeomorph X E) (h : C q =ᶠ[𝓝 t] C' q') :
    phaseRead e' C q t = phaseRead e' C' q' t := by
  have h' : (fun τ => e' (C q τ)) =ᶠ[𝓝 t] fun τ => e' (C' q' τ) :=
    h.mono fun τ hτ => congrArg e' hτ

  simp only [phaseRead, h.self_of_nhds, h'.deriv_eq]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) (e₀ : OpenPartialHomeomorph X E) (t₀ : ℝ)

/-- (Construction) **the compact-segment family**: the maximal space-time geodesic with initial
point `e₀.symm z.1` and `e₀`-velocity `z.2` at `t₀`. -/
noncomputable def famC (z : E × E) : ℝ → X :=
  S.maxGeo (e₀.symm z.1) (trD e₀ (chartAt E (e₀.symm z.1)) (e₀.symm z.1) z.2) t₀

/-- (Construction) its maximal domain. -/
noncomputable def domC (z : E × E) : Set ℝ :=
  S.maxDom (e₀.symm z.1) (trD e₀ (chartAt E (e₀.symm z.1)) (e₀.symm z.1) z.2) t₀

/-- (Auxiliary predicate) local representation of the family near `(t₁, z₁)` by an actual
SG-21 local phase flow of an atlas chart and a `C¹` initial-data map. -/
def LocRep (t₁ : ℝ) (z₁ : E × E) : Prop :=
  ∃ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (t₂ ε : ℝ) (W : Set (E × E))
    (Ψ : ℝ × (E × E) → E × E) (U : Set (E × E)) (w : E × E → E × E),
    (S.metric e he).IsC1PhaseFlow t₂ ε W Ψ ∧ t₁ ∈ Ioo (t₂ - ε) (t₂ + ε) ∧ IsOpen U ∧ z₁ ∈ U ∧
    ContDiffOn ℝ 1 w U ∧ MapsTo w U W ∧
    ∀ z ∈ U, Ioo (t₂ - ε) (t₂ + ε) ⊆ S.domC e₀ t₀ z ∧
      EqOn (S.famC e₀ t₀ z) (phaseCurve e Ψ (w z)) (Ioo (t₂ - ε) (t₂ + ε))

variable {S e₀ t₀}

theorem famC_spec (z : E × E) :
    t₀ ∈ S.domC e₀ t₀ z ∧ S.famC e₀ t₀ z t₀ = e₀.symm z.1 ∧
    vel (E := E) (S.famC e₀ t₀ z) t₀ = trD e₀ (chartAt E (e₀.symm z.1)) (e₀.symm z.1) z.2 ∧
    S.IsSpacetimeGeodesic (S.famC e₀ t₀ z) (S.domC e₀ t₀ z) ∧
    ∀ (γ' : ℝ → X) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → t₀ ∈ J → γ' t₀ = e₀.symm z.1 →
      vel (E := E) γ' t₀ = trD e₀ (chartAt E (e₀.symm z.1)) (e₀.symm z.1) z.2 →
      J ⊆ S.domC e₀ t₀ z ∧ EqOn γ' (S.famC e₀ t₀ z) J := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    S.maxGeo_spec (e₀.symm z.1) (trD e₀ (chartAt E (e₀.symm z.1)) (e₀.symm z.1) z.2) t₀
  exact ⟨h1, h2, h3, h4.1, h5⟩

theorem LocRep.box {t₁ : ℝ} {z₁ : E × E} (h : S.LocRep e₀ t₀ t₁ z₁) :
    ∃ (a b : ℝ) (U : Set (E × E)), t₁ ∈ Ioo a b ∧ IsOpen U ∧ z₁ ∈ U ∧
      ∀ t ∈ Ioo a b, ∀ z ∈ U, S.LocRep e₀ t₀ t z := by
  obtain ⟨e, he, t₂, ε, W, Ψ, U, w, hΨ, ht₁, hU, hz₁, hw, hwW, hrep⟩ := h
  exact ⟨t₂ - ε, t₂ + ε, U, ht₁, hU, hz₁, fun t ht z hz =>
    ⟨e, he, t₂, ε, W, Ψ, U, w, hΨ, ht, hU, hz, hw, hwW, hrep⟩⟩

theorem LocRep.eventually {t₁ : ℝ} {z₁ : E × E} (h : S.LocRep e₀ t₀ t₁ z₁) :
    ∀ᶠ p in 𝓝 ((t₁, z₁) : ℝ × (E × E)), S.LocRep e₀ t₀ p.1 p.2 := by
  obtain ⟨a, b, U, ht, hU, hz, hall⟩ := h.box
  filter_upwards [prod_mem_nhds (isOpen_Ioo.mem_nhds ht) (hU.mem_nhds hz)] with p hp
  exact hall p.1 hp.1 p.2 hp.2

theorem LocRep.mem_dom {t₁ : ℝ} {z₁ : E × E} (h : S.LocRep e₀ t₀ t₁ z₁) :
    t₁ ∈ S.domC e₀ t₀ z₁ := by
  obtain ⟨e, he, t₂, ε, W, Ψ, U, w, hΨ, ht₁, hU, hz₁, hw, hwW, hrep⟩ := h
  exact (hrep z₁ hz₁).1 ht₁

/-- **Joint `C¹` of every output-chart phase reading** at a `LocRep` point. -/
theorem LocRep.read {t₁ : ℝ} {z₁ : E × E} (h : S.LocRep e₀ t₀ t₁ z₁)
    {e' : OpenPartialHomeomorph X E} (he' : e' ∈ atlas E X)
    (hs : S.famC e₀ t₀ z₁ t₁ ∈ e'.source) :
    ContDiffAt ℝ 1 (fun q : ℝ × (E × E) => phaseRead e' (S.famC e₀ t₀) q.2 q.1) (t₁, z₁) := by
  obtain ⟨e, he, t₂, ε, W, Ψ, U, w, hΨ, ht₁, hU, hz₁, hw, hwW, hrep⟩ := h
  have hB : Ioo (t₂ - ε) (t₂ + ε) ×ˢ U ∈ 𝓝 ((t₁, z₁) : ℝ × (E × E)) :=
    prod_mem_nhds (isOpen_Ioo.mem_nhds ht₁) (hU.mem_nhds hz₁)
  have hev : (fun q : ℝ × (E × E) => phaseRead e' (S.famC e₀ t₀) q.2 q.1) =ᶠ[𝓝 (t₁, z₁)]
      (fun r : ℝ × (E × E) => phaseRead e' (phaseCurve e Ψ) r.2 r.1) ∘
        (fun q : ℝ × (E × E) => (q.1, w q.2)) := by
    filter_upwards [hB] with q hq
    exact phaseRead_congr_nhds e'
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hq.1) ((hrep q.2 hq.2).2))
  have hp : ((t₁, w z₁) : ℝ × (E × E)) ∈ Ioo (t₂ - ε) (t₂ + ε) ×ˢ W := ⟨ht₁, hwW hz₁⟩
  have hpe : phaseCurve e Ψ ((t₁, w z₁) : ℝ × (E × E)).2 ((t₁, w z₁) : ℝ × (E × E)).1 ∈
      e'.source := by
    show phaseCurve e Ψ (w z₁) t₁ ∈ e'.source
    rw [← (hrep z₁ hz₁).2 ht₁]
    exact hs
  have h1 := (phaseRead_contDiffAt hΨ he' hp hpe).1
  have hg : ContDiffAt ℝ 1 (fun q : ℝ × (E × E) => (q.1, w q.2)) (t₁, z₁) :=
    contDiffAt_fst.prodMk ((hw.contDiffAt (hU.mem_nhds hz₁)).comp _ contDiffAt_snd)
  exact (contDiffAt_comp_of_eq h1 hg rfl).congr_of_eventuallyEq hev

/-- **Joint continuity** of the family at a `LocRep` point. -/
theorem LocRep.continuousAt {t₁ : ℝ} {z₁ : E × E} (h : S.LocRep e₀ t₀ t₁ z₁) :
    ContinuousAt (fun q : ℝ × (E × E) => S.famC e₀ t₀ q.2 q.1) (t₁, z₁) := by
  obtain ⟨e, he, t₂, ε, W, Ψ, U, w, hΨ, ht₁, hU, hz₁, hw, hwW, hrep⟩ := h
  have hB : Ioo (t₂ - ε) (t₂ + ε) ×ˢ U ∈ 𝓝 ((t₁, z₁) : ℝ × (E × E)) :=
    prod_mem_nhds (isOpen_Ioo.mem_nhds ht₁) (hU.mem_nhds hz₁)
  have hev : (fun q : ℝ × (E × E) => S.famC e₀ t₀ q.2 q.1) =ᶠ[𝓝 (t₁, z₁)]
      (fun r : ℝ × (E × E) => e.symm (Ψ r).1) ∘ (fun q : ℝ × (E × E) => (q.1, w q.2)) := by
    filter_upwards [hB] with q hq
    exact (hrep q.2 hq.2).2 hq.1
  have hbox : IsOpen (Ioo (t₂ - ε) (t₂ + ε) ×ˢ W) := isOpen_Ioo.prod hΨ.isOpen
  have hΨc : ContinuousAt Ψ (t₁, w z₁) :=
    hΨ.c1.continuousOn.continuousAt (hbox.mem_nhds ⟨ht₁, hwW hz₁⟩)
  have hsymm : ContinuousAt e.symm (Ψ (t₁, w z₁)).1 :=
    e.continuousAt_symm (mem_target_of_flow hΨ (hwW hz₁) ht₁)
  have hgc : ContinuousAt (fun q : ℝ × (E × E) => (q.1, w q.2)) (t₁, z₁) :=
    continuousAt_fst.prodMk
      ((hw.continuousOn.continuousAt (hU.mem_nhds hz₁)).comp continuousAt_snd)
  have hf : ContinuousAt (fun r : ℝ × (E × E) => e.symm (Ψ r).1) (t₁, w z₁) :=
    hsymm.comp_of_eq hΨc.fst rfl

  exact (hf.comp_of_eq hgc rfl).congr hev.symm

/-- The time slice of the family is continuous on the `z`-set of a `LocRep` box. -/
theorem LocRep.continuousAt_slice {t₁ : ℝ} {z₁ : E × E} (h : S.LocRep e₀ t₀ t₁ z₁) :
    ContinuousAt (fun z => S.famC e₀ t₀ z t₁) z₁ :=
  h.continuousAt.comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl

/-- The time slice of an output-chart reading is `C¹` at a `LocRep` point. -/
theorem LocRep.read_slice {t₁ : ℝ} {z₁ : E × E} (h : S.LocRep e₀ t₀ t₁ z₁)
    {e' : OpenPartialHomeomorph X E} (he' : e' ∈ atlas E X)
    (hs : S.famC e₀ t₀ z₁ t₁ ∈ e'.source) :
    ContDiffAt ℝ 1 (fun z => phaseRead e' (S.famC e₀ t₀) z t₁) z₁ :=
  contDiffAt_comp_of_eq (h.read he' hs) (contDiffAt_const.prodMk contDiffAt_id) rfl

/-- **One identification step**: a (time-anchored) SG-21 flow of an atlas chart `e`, fed with a
`C¹` data map `w` whose values are the actual `e`-data of the family at the anchor, agrees with
the family on the whole flow interval (SG-19 uniqueness + maximality). -/
theorem rep_of_flow {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {T' ε : ℝ}
    {W : Set (E × E)} {Ψ : ℝ × (E × E) → E × E} (hΨ : (S.metric e he).IsC1PhaseFlow T' ε W Ψ)
    {U : Set (E × E)} {w : E × E → E × E} (hwW : MapsTo w U W)
    (hdat : ∀ z ∈ U, T' ∈ S.domC e₀ t₀ z ∧ S.famC e₀ t₀ z T' = e.symm (w z).1 ∧
      vel (E := E) (S.famC e₀ t₀ z) T' =
        trD e (chartAt E (e.symm (w z).1)) (e.symm (w z).1) (w z).2) :
    ∀ z ∈ U, Ioo (T' - ε) (T' + ε) ⊆ S.domC e₀ t₀ z ∧
      EqOn (S.famC e₀ t₀ z) (phaseCurve e Ψ (w z)) (Ioo (T' - ε) (T' + ε)) := by
  intro z hz
  obtain ⟨hT, hx, hv⟩ := hdat z hz
  have hε := hΨ.pos
  have hT' : T' ∈ Ioo (T' - ε) (T' + ε) := ⟨by linarith, by linarith⟩
  have hσ := isSpacetimeGeodesic_phaseCurve hΨ (hwW hz)
  have h0 : phaseCurve e Ψ (w z) T' = S.famC e₀ t₀ z T' := by
    rw [hx]; simp only [phaseCurve, hΨ.init _ (hwW hz)]
  have hv0 : vel (E := E) (phaseCurve e Ψ (w z)) T' = vel (S.famC e₀ t₀ z) T' := by
    rw [vel_phaseCurve_init hΨ (hwW hz), hv]
  obtain ⟨hsub, heq⟩ := S.maxGeo_ext hσ hT' hT h0 hv0
  exact ⟨hsub, fun r hr => (heq hr).symm⟩

theorem LocRep.of_flow {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {T' ε : ℝ}
    {W : Set (E × E)} {Ψ : ℝ × (E × E) → E × E} (hΨ : (S.metric e he).IsC1PhaseFlow T' ε W Ψ)
    {U : Set (E × E)} (hU : IsOpen U) {w : E × E → E × E} (hw : ContDiffOn ℝ 1 w U)
    (hwW : MapsTo w U W)
    (hdat : ∀ z ∈ U, T' ∈ S.domC e₀ t₀ z ∧ S.famC e₀ t₀ z T' = e.symm (w z).1 ∧
      vel (E := E) (S.famC e₀ t₀ z) T' =
        trD e (chartAt E (e.symm (w z).1)) (e.symm (w z).1) (w z).2)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo (T' - ε) (T' + ε)) {z₁ : E × E} (hz₁ : z₁ ∈ U) :
    S.LocRep e₀ t₀ t₁ z₁ :=
  ⟨e, he, T', ε, W, Ψ, U, w, hΨ, ht₁, hU, hz₁, hw, hwW, rep_of_flow he hΨ hwW hdat⟩

/-- **Base box at `t₀`** in the input chart `e₀` (identity data map). -/
theorem locRep_base (he₀ : e₀ ∈ atlas E X) {z₀ : E × E} (hz₀ : z₀.1 ∈ e₀.target) :
    ∃ (ε : ℝ) (V₀ : Set (E × E)) (Φ₀ : ℝ × (E × E) → E × E),
      (S.metric e₀ he₀).IsC1PhaseFlow t₀ ε V₀ Φ₀ ∧ z₀ ∈ V₀ ∧
      ∀ z ∈ V₀, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), S.LocRep e₀ t₀ t z ∧
        S.famC e₀ t₀ z t = phaseCurve e₀ Φ₀ z t := by
  have hz : z₀ ∈ (S.metric e₀ he₀).phaseDom := ⟨by rw [S.domain]; exact hz₀, mem_univ _⟩
  obtain ⟨ε, V₀, Φ₀, hΦ, hz₀V, -⟩ := (S.metric e₀ he₀).exists_localPhaseFlow t₀ hz
  have hdat : ∀ z ∈ V₀, t₀ ∈ S.domC e₀ t₀ z ∧ S.famC e₀ t₀ z t₀ = e₀.symm (id z).1 ∧
      vel (E := E) (S.famC e₀ t₀ z) t₀ =
        trD e₀ (chartAt E (e₀.symm (id z).1)) (e₀.symm (id z).1) (id z).2 := fun z _ =>
    ⟨(famC_spec z).1, (famC_spec z).2.1, (famC_spec z).2.2.1⟩
  refine ⟨ε, V₀, Φ₀, hΦ, hz₀V, fun z hz t ht => ⟨?_, ?_⟩⟩
  · exact LocRep.of_flow he₀ hΦ hΦ.isOpen contDiffOn_id (fun _ h => h) hdat ht hz
  · exact (rep_of_flow he₀ hΦ (fun _ h => h) hdat z hz).2 ht

/-- **Propagation step**: a `LocRep` point `(T', z₁)` and an SG-21 flow of an atlas chart `e`
anchored at `T` with `|T − T'| < ε`, whose data set contains the actual `e`-data of `C z₁` at
`T'`, give a `LocRep` point `(T, z₁)` (variable-anchor time translation). -/
theorem LocRep.extend {T' : ℝ} {z₁ : E × E} (hL : S.LocRep e₀ t₀ T' z₁)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {T ε : ℝ} {W : Set (E × E)}
    {Φ : ℝ × (E × E) → E × E} (hΦ : (S.metric e he).IsC1PhaseFlow T ε W Φ)
    (hT : T ∈ Ioo (T' - ε) (T' + ε)) (hsrc : S.famC e₀ t₀ z₁ T' ∈ e.source)
    (hW : phaseRead e (S.famC e₀ t₀) z₁ T' ∈ W) : S.LocRep e₀ t₀ T z₁ := by
  obtain ⟨a, b, U₁, hT'ab, hU₁, hz₁U₁, hall⟩ := hL.box
  have hLz : ∀ z ∈ U₁, S.LocRep e₀ t₀ T' z := fun z hz => hall T' hT'ab z hz
  have hfc : ContinuousOn (fun z => S.famC e₀ t₀ z T') U₁ := fun z hz =>
    (hLz z hz).continuousAt_slice.continuousWithinAt
  set U₂ := U₁ ∩ (fun z => S.famC e₀ t₀ z T') ⁻¹' e.source with hU₂_def
  have hU₂ : IsOpen U₂ := hfc.isOpen_inter_preimage hU₁ e.open_source
  have hwC : ContDiffOn ℝ 1 (fun z => phaseRead e (S.famC e₀ t₀) z T') U₂ := fun z hz =>
    ((hLz z hz.1).read_slice he hz.2).contDiffWithinAt
  set U := U₂ ∩ (fun z => phaseRead e (S.famC e₀ t₀) z T') ⁻¹' W with hU_def
  have hU : IsOpen U := hwC.continuousOn.isOpen_inter_preimage hU₂ hΦ.isOpen
  have hΨ := hΦ.shift T'
  refine LocRep.of_flow he hΨ hU (hwC.mono inter_subset_left) (fun z hz => hz.2) ?_ hT
    ⟨⟨hz₁U₁, hsrc⟩, hW⟩
  intro z hz
  have hTd : T' ∈ S.domC e₀ t₀ z := (hLz z hz.1.1).mem_dom
  have hs : S.famC e₀ t₀ z T' ∈ e.source := hz.1.2
  have hx : e.symm (phaseRead e (S.famC e₀ t₀) z T').1 = S.famC e₀ t₀ z T' := e.left_inv hs
  refine ⟨hTd, hx.symm, ?_⟩
  rw [hx]
  exact S.vel_eq_trD_deriv (famC_spec z).2.2.2.1 hTd he hs

/-- **Propagation along a whole space-time geodesic** (connectedness of `I`): the family through
the data of `γ` at `t₀` contains `γ` on `I`, and every `(T, z₀)`, `T ∈ I`, is a `LocRep` point. -/
theorem locRep_along (he₀ : e₀ ∈ atlas E X) {γ : ℝ → X} {I : Set ℝ}
    (hγ : S.IsSpacetimeGeodesic γ I) (ht₀ : t₀ ∈ I) (hγ₀ : γ t₀ ∈ e₀.source) :
    (I ⊆ S.domC e₀ t₀ (e₀ (γ t₀), deriv (fun t => e₀ (γ t)) t₀) ∧
      EqOn γ (S.famC e₀ t₀ (e₀ (γ t₀), deriv (fun t => e₀ (γ t)) t₀)) I) ∧
    ∀ T ∈ I, S.LocRep e₀ t₀ T (e₀ (γ t₀), deriv (fun t => e₀ (γ t)) t₀) := by
  set z₀ : E × E := (e₀ (γ t₀), deriv (fun t => e₀ (γ t)) t₀) with hz₀_def
  have hx₀ : e₀.symm z₀.1 = γ t₀ := e₀.left_inv hγ₀
  have hpart1 : I ⊆ S.domC e₀ t₀ z₀ ∧ EqOn γ (S.famC e₀ t₀ z₀) I := by
    refine (famC_spec z₀).2.2.2.2 γ I hγ ht₀ hx₀.symm ?_
    rw [hx₀]
    exact S.vel_eq_trD_deriv hγ ht₀ he₀ hγ₀
  refine ⟨hpart1, ?_⟩
  have hbase : S.LocRep e₀ t₀ t₀ z₀ := by
    obtain ⟨ε, V₀, Φ₀, hΦ, hz₀V, hall⟩ := locRep_base (S := S) (t₀ := t₀) he₀
      (z₀ := z₀) (e₀.map_source hγ₀)
    exact (hall z₀ hz₀V t₀ ⟨by linarith [hΦ.pos], by linarith [hΦ.pos]⟩).1
  set A : Set ℝ := {T | S.LocRep e₀ t₀ T z₀}
  have hopen : ∀ s ∈ I, s ∈ A → ∀ᶠ r in 𝓝 s, r ∈ A := by
    intro s _ hs
    obtain ⟨a, b, U, hsab, -, hz, hall⟩ := (show S.LocRep e₀ t₀ s z₀ from hs).box
    filter_upwards [isOpen_Ioo.mem_nhds hsab] with r hr
    exact hall r hr z₀ hz
  have hclosed : ∀ T ∈ I, (∃ᶠ r in 𝓝 T, r ∈ A) → T ∈ A := by
    intro T hT hfreq
    set e := chartAt E (γ T) with he_def
    have he : e ∈ atlas E X := chart_mem_atlas E (γ T)
    have hγT : γ T ∈ e.source := mem_chart_source E (γ T)
    set ζ : E × E := (e (γ T), deriv (fun t => e (γ t)) T) with hζ_def
    have hζ : ζ ∈ (S.metric e he).phaseDom :=
      ⟨by rw [S.domain]; exact e.map_source hγT, mem_univ _⟩
    obtain ⟨ε, W, Φ, hΦ, hζW, -⟩ := (S.metric e he).exists_localPhaseFlow T hζ
    have hε := hΦ.pos
    have hTI : T ∈ Ioo (T - ε) (T + ε) := ⟨by linarith, by linarith⟩
    have hcur := isSpacetimeGeodesic_phaseCurve hΦ hζW
    have h0 : phaseCurve e Φ ζ T = γ T := by
      simp only [phaseCurve, hΦ.init ζ hζW]
      exact e.left_inv hγT
    have hv0 : vel (E := E) (phaseCurve e Φ ζ) T = vel γ T := by
      rw [vel_phaseCurve_init hΦ hζW]
      have hx : e.symm ζ.1 = γ T := e.left_inv hγT
      rw [hx, ← he_def, trD_self hγT]
      rfl
    have hEq : EqOn (phaseCurve e Φ ζ) γ (Ioo (T - ε) (T + ε) ∩ I) :=
      (hcur.eqOn S hγ hTI hT h0 hv0).1
    have hO : IsOpen (Ioo (T - ε) (T + ε) ∩ I) := isOpen_Ioo.inter hγ.1
    have hph : ∀ t ∈ Ioo (T - ε) (T + ε) ∩ I, γ t ∈ e.source ∧
        (e (γ t), deriv (fun s => e (γ s)) t) = Φ (t, ζ) := by
      intro t ht
      have hev : γ =ᶠ[𝓝 t] phaseCurve e Φ ζ :=
        Filter.mem_of_superset (hO.mem_nhds ht) fun s hs => (hEq hs).symm
      have hm := phaseCurve_mem hΦ hζW ht.1
      have hev' : (fun s => e (γ s)) =ᶠ[𝓝 t] fun s => (Φ (s, ζ)).1 := by
        filter_upwards [hev, isOpen_Ioo.mem_nhds ht.1] with s hs hs'
        rw [hs]
        exact (phaseCurve_mem hΦ hζW hs').2
      refine ⟨by rw [hev.self_of_nhds]; exact hm.1, Prod.ext hev'.self_of_nhds ?_⟩
      rw [hev'.deriv_eq]
      exact (hasDerivAt_prod_fst (hΦ.ode ζ hζW t ht.1)).deriv
    have hbox : IsOpen (Ioo (T - ε) (T + ε) ×ˢ W) := isOpen_Ioo.prod hΦ.isOpen
    have hΦc : ContinuousAt (fun t => Φ (t, ζ)) T :=
      (hΦ.c1.continuousOn.continuousAt (hbox.mem_nhds ⟨hTI, hζW⟩)).comp_of_eq
        (continuousAt_id.prodMk continuousAt_const) rfl
    have hW : ∀ᶠ t in 𝓝 T, Φ (t, ζ) ∈ W :=
      hΦc.preimage_mem_nhds (hΦ.isOpen.mem_nhds (by rw [hΦ.init ζ hζW]; exact hζW))
    have h1 : ∀ᶠ t in 𝓝 T, t ∈ Ioo (T - ε) (T + ε) ∩ I := hO.mem_nhds ⟨hTI, hT⟩
    obtain ⟨T', hT'A, hT'O, hT'W⟩ := (hfreq.and_eventually (h1.and hW)).exists
    have hL : S.LocRep e₀ t₀ T' z₀ := hT'A
    obtain ⟨hsrcγ, hphT'⟩ := hph T' hT'O
    have hevC : S.famC e₀ t₀ z₀ =ᶠ[𝓝 T'] γ :=
      Filter.mem_of_superset (hγ.1.mem_nhds hT'O.2) fun s hs => (hpart1.2 hs).symm
    have hsrc : S.famC e₀ t₀ z₀ T' ∈ e.source := by rw [hevC.self_of_nhds]; exact hsrcγ
    have hread : phaseRead e (S.famC e₀ t₀) z₀ T' = Φ (T', ζ) := by
      rw [← hphT']
      have h' : (fun τ => e (S.famC e₀ t₀ z₀ τ)) =ᶠ[𝓝 T'] fun τ => e (γ τ) :=
        hevC.mono fun τ hτ => congrArg e hτ

      simp only [phaseRead, hevC.self_of_nhds, h'.deriv_eq]
    have hTT' : T ∈ Ioo (T' - ε) (T' + ε) :=
      ⟨by linarith [hT'O.1.1, hT'O.1.2], by linarith [hT'O.1.1, hT'O.1.2]⟩
    exact hL.extend he hΦ hTT' hsrc (by rw [hread]; exact hT'W)
  exact subset_of_open_closed hγ.2.1 hopen hclosed ht₀ hbase

end LorentzSpacetimeC2

end SingularityLab.Geometry
