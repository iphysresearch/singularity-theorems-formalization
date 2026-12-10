import SingularityLab.Geometry.ChartChange
import SingularityLab.Geometry.Minkowski

/-!
# SG-02 A: smooth Lorentz space-times as charted spaces (gluing of the coordinate-local layer)

A `LorentzSpacetime E X` is a topological space `X` with a smooth atlas modelled on `E` without
boundary (`HasGroupoid X (contDiffGroupoid ⊤ 𝓘(ℝ, E))`, Mathlib), Hausdorff and second countable
(type-class parameters), with `finrank ℝ E = 4` (`Fact`), carrying

* in every chart `e` a coordinate-local `LorentzMetric` on `e.target`,
* compatible on overlaps: `g_e = (transition e e')^* g_{e'}`,
* an atlas-level continuous time-cone orientation: in every chart a continuous timelike field,
  compatible on overlaps (the transported fields lie in the same time cone).  The equivalence with a
  single global timelike vector field is not formalised (and not used).
* `LorentzMetric` itself is stated for any normed `E`; every theorem using `Γ` assumes
  `FiniteDimensional ℝ E`, and a space-time has `finrank ℝ E = 4`.

Proved (all from the coordinate-local layer and `ChartChange`):

* `transition_isInvertible`, `transitionChart`: smooth atlas transitions are `ChartMap`s;
* `Γ_eq_of_eqOn`, `riem_eq_of_eqOn`: geometric objects only depend on `g` near the point;
* `geodesic_transition`, `riem_transition`, `ricci_transition`: chart-change laws between any two
  charts of the space-time;
* `IsSpacetimeGeodesic` (a curve in `X` which is, near every parameter, a geodesic in some chart)
  and `IsSpacetimeGeodesic.chart`: it is then a geodesic in **every** chart on every subinterval
  mapped into that chart (chart transport / independence of the chart-wise notion).  Existence,
  uniqueness or maximal extension of space-time geodesics across charts, and the transport of Jacobi
  fields, frames or index forms between charts as global objects, are not built here;
* `minkowskiSpacetime`: Minkowski space is an instance.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

/-- Geometric objects depend only on the metric near the point: `Γ`. -/
theorem Γ_eq_of_eqOn {M₁ M₂ : LorentzMetric E} {W : Set E} (hW : IsOpen W)
    (h : EqOn M₁.g M₂.g W) {x : E} (hx : x ∈ W) : M₁.Γ x = M₂.Γ x := by
  have hd : fderiv ℝ M₁.g x = fderiv ℝ M₂.g x :=
    Filter.EventuallyEq.fderiv_eq (Filter.mem_of_superset (hW.mem_nhds hx) h)
  simp only [Γ, h hx, hd]

/-- Geometric objects depend only on the metric near the point: `R`. -/
theorem riem_eq_of_eqOn {M₁ M₂ : LorentzMetric E} {W : Set E} (hW : IsOpen W)
    (h : EqOn M₁.g M₂.g W) {x : E} (hx : x ∈ W) (u v w : E) :
    M₁.riem x u v w = M₂.riem x u v w := by
  have hΓ : EqOn M₁.Γ M₂.Γ W := fun y hy => Γ_eq_of_eqOn hW h hy
  have hd : fderiv ℝ M₁.Γ x = fderiv ℝ M₂.Γ x :=
    Filter.EventuallyEq.fderiv_eq (Filter.mem_of_superset (hW.mem_nhds hx) hΓ)
  simp only [riem, hd, hΓ hx]

/-- Geodesics only depend on the metric near the curve. -/
theorem IsGeodesic.of_eqOn {M₁ M₂ : LorentzMetric E} {W : Set E} (hW : IsOpen W)
    (h : EqOn M₁.g M₂.g W) {γ : ℝ → E} {I : Set ℝ} (hγ : M₁.IsGeodesic γ I)
    (hγW : ∀ t ∈ I, γ t ∈ W) (hWU : W ⊆ M₂.U) : M₂.IsGeodesic γ I :=
  ⟨hγ.isOpen, hγ.isPreconnected, hγ.nonempty, fun t ht => hWU (hγW t ht), hγ.hasDerivAt,
    fun t ht => by rw [← Γ_eq_of_eqOn hW h (hγW t ht)]; exact hγ.hasDerivAt_deriv t ht⟩

/-- Restriction of a geodesic to an open connected nonempty subinterval. -/
theorem IsGeodesic.mono {M : LorentzMetric E} {γ : ℝ → E} {I J : Set ℝ} (h : M.IsGeodesic γ I)
    (hJ : IsOpen J) (hJc : IsPreconnected J) (hJn : J.Nonempty) (hJI : J ⊆ I) :
    M.IsGeodesic γ J :=
  ⟨hJ, hJc, hJn, fun t ht => h.mem_U t (hJI ht), fun t ht => h.hasDerivAt t (hJI ht),
    fun t ht => h.hasDerivAt_deriv t (hJI ht)⟩

/-- Geodesics are a local notion: equality with a geodesic near each parameter suffices. -/
theorem IsGeodesic.of_local {M : LorentzMetric E} {γ : ℝ → E} {J : Set ℝ} (hJ : IsOpen J)
    (hJc : IsPreconnected J) (hJn : J.Nonempty)
    (hloc : ∀ t ∈ J, ∃ (c : ℝ → E) (K : Set ℝ), t ∈ K ∧ M.IsGeodesic c K ∧ EqOn γ c K) :
    M.IsGeodesic γ J := by
  refine ⟨hJ, hJc, hJn, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨c, K, htK, hc, heq⟩ := hloc t ht
    rw [heq htK]; exact hc.mem_U t htK
  · obtain ⟨c, K, htK, hc, heq⟩ := hloc t ht
    have hev : γ =ᶠ[𝓝 t] c := Filter.mem_of_superset (hc.isOpen.mem_nhds htK) heq
    rw [hev.deriv_eq]
    exact (hc.hasDerivAt t htK).congr_of_eventuallyEq hev
  · obtain ⟨c, K, htK, hc, heq⟩ := hloc t ht
    have hev : γ =ᶠ[𝓝 t] c := Filter.mem_of_superset (hc.isOpen.mem_nhds htK) heq
    have hdev : deriv γ =ᶠ[𝓝 t] deriv c :=
      Filter.mem_of_superset (hc.isOpen.mem_nhds htK) fun s hs => by
        have h' : γ =ᶠ[𝓝 s] c := Filter.mem_of_superset (hc.isOpen.mem_nhds hs) heq
        exact h'.deriv_eq
    rw [hdev.self_of_nhds, heq htK]
    exact (hc.hasDerivAt_deriv t htK).congr_of_eventuallyEq hdev

end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

/-- Transition map between two charts (from `e`-coordinates to `e'`-coordinates). -/
def transition (e e' : OpenPartialHomeomorph X E) : OpenPartialHomeomorph E E := e.symm ≫ₕ e'

variable [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

theorem transition_contDiffOn {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) :
    ContDiffOn ℝ (⊤ : ℕ∞) (transition e e') (transition e e').source ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (transition e e').symm (transition e e').target := by
  have h := (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E)).compatible he he'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  simpa [contDiffPregroupoid, transition] using h

theorem transition_contDiffAt {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) {y : E} (hy : y ∈ (transition e e').source) :
    ContDiffAt ℝ (⊤ : ℕ∞) (transition e e') y :=
  (transition_contDiffOn he he').1.contDiffAt ((transition e e').open_source.mem_nhds hy)

/-- The derivative of a smooth transition is invertible. -/
theorem transition_isInvertible {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) {y : E} (hy : y ∈ (transition e e').source) :
    (fderiv ℝ (transition e e') y).IsInvertible := by
  set τ := transition e e'
  have hτ : DifferentiableAt ℝ τ y := (transition_contDiffAt he he' hy).differentiableAt (by simp)
  have hτy : τ y ∈ τ.target := τ.map_source hy
  have hσ : DifferentiableAt ℝ τ.symm (τ y) :=
    ((transition_contDiffOn he he').2.contDiffAt (τ.open_target.mem_nhds hτy)).differentiableAt
      (by simp)
  -- `τ.symm ∘ τ = id` near `y` and `τ ∘ τ.symm = id` near `τ y`
  have h1 : (fun z => τ.symm (τ z)) =ᶠ[𝓝 y] id :=
    Filter.mem_of_superset (τ.open_source.mem_nhds hy) fun z hz => τ.left_inv hz
  have h2 : (fun z => τ (τ.symm z)) =ᶠ[𝓝 (τ y)] id :=
    Filter.mem_of_superset (τ.open_target.mem_nhds hτy) fun z hz => τ.right_inv hz
  have d1 : (fderiv ℝ τ.symm (τ y)).comp (fderiv ℝ τ y) = ContinuousLinearMap.id ℝ E := by
    have := (hσ.hasFDerivAt.comp y hτ.hasFDerivAt).fderiv
    rw [← fderiv_id (𝕜 := ℝ) (x := y), ← h1.fderiv_eq]
    exact this.symm
  have d2 : (fderiv ℝ τ y).comp (fderiv ℝ τ.symm (τ y)) = ContinuousLinearMap.id ℝ E := by
    have hτ' : DifferentiableAt ℝ τ (τ.symm (τ y)) := by rw [τ.left_inv hy]; exact hτ
    have := (hτ'.hasFDerivAt.comp (τ y) hσ.hasFDerivAt).fderiv
    rw [τ.left_inv hy] at this
    rw [← fderiv_id (𝕜 := ℝ) (x := τ y), ← h2.fderiv_eq]
    exact this.symm
  exact ContinuousLinearMap.IsInvertible.of_inverse d2 d1

/-- **Smooth Lorentz space-time** (smooth version; `C^∞` metric). -/
structure LorentzSpacetime (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Type*) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
    [Fact (Module.finrank ℝ E = 4)] where
  /-- the metric read in a chart -/
  metric : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → LorentzMetric E
  domain : ∀ e he, (metric e he).U = e.target
  /-- compatibility on overlaps -/
  compat : ∀ e he e' he', ∀ y ∈ (transition e e').source,
    (metric e he).g y =
      LorentzMetric.ChartMap.pullForm ((metric e' he').g (transition e e' y))
        (fderiv ℝ (transition e e') y)
  /-- time orientation read in a chart -/
  timeField : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E
  timeField_timelike : ∀ e he, ∀ y ∈ e.target, (metric e he).g y (timeField e he y) (timeField e he y) < 0
  timeField_cont : ∀ e he, ContinuousOn (timeField e he) e.target
  timeField_compat : ∀ e he e' he', ∀ y ∈ (transition e e').source,
    (metric e' he').g (transition e e' y) (timeField e' he' (transition e e' y))
      (fderiv ℝ (transition e e') y (timeField e he y)) < 0

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- A smooth transition as a `ChartMap` into the target chart's metric. -/
def transitionChart {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) : (S.metric e' he').ChartMap where
  V := (transition e e').source
  isOpen_V := (transition e e').open_source
  φ := transition e e'
  smooth := fun _ hy => transition_contDiffAt he he' hy
  maps := fun y hy => by rw [S.domain]; exact ((transition e e').map_source hy).1
  invertible := fun _ hy => transition_isInvertible he he' hy

theorem transitionChart_pullback_g {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) :
    EqOn (S.transitionChart he he').pullback.g (S.metric e he).g (transition e e').source :=
  fun y hy => (S.compat e he e' he' y hy).symm

theorem source_subset {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (_he' : e' ∈ atlas E X) : (transition e e').source ⊆ (S.metric e he).U := by
  rw [S.domain]; intro y hy; exact hy.1

/-- **Chart-change law for geodesics** between two charts of the space-time. -/
theorem geodesic_transition {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) {c : ℝ → E} {J : Set ℝ} (hc : (S.metric e he).IsGeodesic c J)
    (hcV : ∀ t ∈ J, c t ∈ (transition e e').source) :
    (S.metric e' he').IsGeodesic (fun t => transition e e' (c t)) J := by
  have h := LorentzMetric.IsGeodesic.of_eqOn (transition e e').open_source
    (fun y hy => (S.transitionChart_pullback_g he he' hy).symm) hc hcV (fun y hy => hy)
  exact LorentzMetric.ChartMap.isGeodesic_comp (C := S.transitionChart he he') h

/-- **Chart-change law for the curvature** between two charts of the space-time. -/
theorem riem_transition {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) {y : E} (hy : y ∈ (transition e e').source) (u v w : E) :
    fderiv ℝ (transition e e') y ((S.metric e he).riem y u v w) =
      (S.metric e' he').riem (transition e e' y) (fderiv ℝ (transition e e') y u)
        (fderiv ℝ (transition e e') y v) (fderiv ℝ (transition e e') y w) := by
  rw [← LorentzMetric.riem_eq_of_eqOn (transition e e').open_source
    (S.transitionChart_pullback_g he he') hy]
  exact LorentzMetric.ChartMap.riem_pullback (C := S.transitionChart he he') hy u v w

/-- **Chart-change law for the Ricci tensor** between two charts of the space-time. -/
theorem ricci_transition {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) {y : E} (hy : y ∈ (transition e e').source) (v w : E) :
    (S.metric e he).ricci y v w =
      (S.metric e' he').ricci (transition e e' y) (fderiv ℝ (transition e e') y v)
        (fderiv ℝ (transition e e') y w) := by
  have hop : (S.metric e he).riemOp y v w = (S.transitionChart he he').pullback.riemOp y v w := by
    ext u
    simp only [LorentzMetric.riemOp_apply]
    exact LorentzMetric.riem_eq_of_eqOn (transition e e').open_source
      (fun z hz => (S.transitionChart_pullback_g he he' hz).symm) hy u v w
  rw [LorentzMetric.ricci, hop, ← LorentzMetric.ricci]
  exact LorentzMetric.ChartMap.ricci_pullback (C := S.transitionChart he he') hy v w

/-- **Space-time geodesic**: near every parameter, a geodesic in some chart. -/
def IsSpacetimeGeodesic (γ : ℝ → X) (I : Set ℝ) : Prop :=
  IsOpen I ∧ IsPreconnected I ∧ I.Nonempty ∧
    ∀ t ∈ I, ∃ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (K : Set ℝ), t ∈ K ∧ K ⊆ I ∧
      (∀ s ∈ K, γ s ∈ e.source) ∧ (S.metric e he).IsGeodesic (fun s => e (γ s)) K

/-- **Gluing**: a space-time geodesic is a geodesic in every chart, on every open connected
subinterval mapped into that chart. -/
theorem IsSpacetimeGeodesic.chart {γ : ℝ → X} {I : Set ℝ} (h : S.IsSpacetimeGeodesic γ I)
    {e' : OpenPartialHomeomorph X E} (he' : e' ∈ atlas E X) {J : Set ℝ} (hJ : IsOpen J)
    (hJc : IsPreconnected J) (hJn : J.Nonempty) (hJI : J ⊆ I) (hJe : ∀ s ∈ J, γ s ∈ e'.source) :
    (S.metric e' he').IsGeodesic (fun s => e' (γ s)) J := by
  refine LorentzMetric.IsGeodesic.of_local hJ hJc hJn fun t ht => ?_
  obtain ⟨e, he, K, htK, -, hKe, hgeo⟩ := h.2.2.2 t (hJI ht)
  -- a small open interval around `t` inside `K ∩ J`
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hgeo.isOpen.inter hJ) t ⟨htK, ht⟩
  set L := Ioo (t - ε) (t + ε)
  have hLsub : L ⊆ K ∩ J := fun s hs => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have htL : t ∈ L := ⟨by linarith, by linarith⟩
  have hgL := hgeo.mono isOpen_Ioo isPreconnected_Ioo ⟨t, htL⟩ fun s hs => (hLsub hs).1
  have hcV : ∀ s ∈ L, e (γ s) ∈ (transition e e').source := fun s hs => by
    refine ⟨e.map_source (hKe s (hLsub hs).1), ?_⟩
    show e.symm (e (γ s)) ∈ e'.source
    rw [e.left_inv (hKe s (hLsub hs).1)]
    exact hJe s (hLsub hs).2
  refine ⟨fun s => transition e e' (e (γ s)), L, htL, S.geodesic_transition he he' hgL hcV,
    fun s hs => ?_⟩
  simp only [transition, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
  rw [e.left_inv (hKe s (hLsub hs).1)]

end LorentzSpacetime

/-! ### Minkowski space-time -/

instance : Fact (Module.finrank ℝ Minkowski.E4 = 4) := ⟨Minkowski.finrank_E4⟩

/-- **Minkowski space as a `LorentzSpacetime`** (single global chart). -/
noncomputable def minkowskiSpacetime : LorentzSpacetime Minkowski.E4 Minkowski.E4 where
  metric := fun _ _ => Minkowski.minkowski
  domain := fun e he => by
    rw [chartedSpaceSelf_atlas.1 he]; rfl
  compat := fun e he e' he' y hy => by
    rw [chartedSpaceSelf_atlas.1 he, chartedSpaceSelf_atlas.1 he']
    have : (transition (OpenPartialHomeomorph.refl Minkowski.E4)
        (OpenPartialHomeomorph.refl Minkowski.E4) : Minkowski.E4 → Minkowski.E4) = id := by
      ext z; simp [transition]
    rw [this, fderiv_id]
    ext u v
    simp [Minkowski.minkowski]
  timeField := fun _ _ _ => Minkowski.ev 0
  timeField_timelike := fun _ _ _ _ => by
    rw [Minkowski.minkowski_g, Minkowski.eta_ev]; simp [Minkowski.sgn]
  timeField_cont := fun _ _ => continuousOn_const
  timeField_compat := fun e he e' he' y hy => by
    rw [chartedSpaceSelf_atlas.1 he, chartedSpaceSelf_atlas.1 he']
    have : (transition (OpenPartialHomeomorph.refl Minkowski.E4)
        (OpenPartialHomeomorph.refl Minkowski.E4) : Minkowski.E4 → Minkowski.E4) = id := by
      ext z; simp [transition]
    rw [this, fderiv_id]
    simp [Minkowski.minkowski_g, Minkowski.eta_ev, Minkowski.sgn]

end SingularityLab.Geometry
