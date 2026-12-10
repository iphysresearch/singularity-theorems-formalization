import SingularityLab.Geometry.C2PhaseSpacetime

/-!
# SG-22 A: tools for the compact-segment family (general `LorentzSpacetimeC2`)

* `IsC1PhaseFlow.shift`: an autonomous local phase flow anchored at `t₀` gives, by time
  translation `Ψ(t,z) = Φ(t + (t₀ − t₁), z)`, a local phase flow anchored at any `t₁` with the same
  width and data set (variable anchor; no new existence theorem).
* `IsGeodesic.hasDerivAt_phase`: a chart geodesic's phase `(c, c′)` solves the actual spray.
* `vel_eq_trD_deriv`: the actual velocity from the derivative in any chart (`trD`).
* `IsSpacetimeGeodesic.piecewise_union`: two space-time geodesics agreeing on the overlap of
  their (overlapping) parameter sets glue to one on the union.
* `maxGeo`, `maxDom` (construction: `Classical.choose` of SG-19
  `exists_maximal_spacetimeGeodesic`), `maxGeo_spec`, and `maxGeo_ext`: any space-time geodesic
  with the same position/velocity at a parameter of the maximal domain lies inside the maximal
  domain and agrees with the maximal geodesic there (SG-19 uniqueness + maximality).
* `phaseRead_transition`: chart phase readings of a space-time geodesic in two charts are related
  by the actual transition and its derivative.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable {M : LorentzMetricC2 E}

/-- **Time translation of a local phase flow** (variable anchor). -/
theorem IsC1PhaseFlow.shift {t₀ ε : ℝ} {V : Set (E × E)} {Φ : ℝ × (E × E) → E × E}
    (hΦ : M.IsC1PhaseFlow t₀ ε V Φ) (t₁ : ℝ) :
    M.IsC1PhaseFlow t₁ ε V (fun p => Φ (p.1 + (t₀ - t₁), p.2)) := by
  have hmem : ∀ t ∈ Ioo (t₁ - ε) (t₁ + ε), t + (t₀ - t₁) ∈ Ioo (t₀ - ε) (t₀ + ε) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨hΦ.pos, hΦ.isOpen, hΦ.subset, fun z hz => ?_, fun z hz t ht => hΦ.mem z hz _ (hmem t ht),
    fun z hz t ht => ?_, ?_⟩
  · show Φ (t₁ + (t₀ - t₁), z) = z
    rw [show t₁ + (t₀ - t₁) = t₀ by ring]
    exact hΦ.init z hz
  · exact HasDerivAt.comp_add_const t (t₀ - t₁) (hΦ.ode z hz _ (hmem t ht))
  · have hA : ContDiff ℝ 1 (fun p : ℝ × (E × E) => (p.1 + (t₀ - t₁), p.2)) :=
      (contDiff_fst.add contDiff_const).prodMk contDiff_snd
    exact hΦ.c1.comp hA.contDiffOn fun p hp => ⟨hmem p.1 hp.1, hp.2⟩

/-- The phase `(c, c′)` of a chart geodesic solves the actual spray. -/
theorem IsGeodesic.hasDerivAt_phase {c : ℝ → E} {K : Set ℝ} (h : M.IsGeodesic c K) {t : ℝ}
    (ht : t ∈ K) : HasDerivAt (fun τ => (c τ, deriv c τ)) (M.geodesicField (c t, deriv c t)) t :=
  (h.hasDerivAt t ht).prodMk (h.hasDerivAt_deriv t ht)

end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- The actual velocity from the derivative of the reading in any atlas chart. -/
theorem vel_eq_trD_deriv {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {t : ℝ}
    (ht : t ∈ I) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (hte : γ t ∈ e.source) :
    vel (E := E) γ t = trD e (chartAt E (γ t)) (γ t) (deriv (fun s => e (γ s)) t) := by
  rw [(hγ.hasDerivAt_chart S ht he hte).deriv]
  exact (trD_inv (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) hte (vel γ t)).symm

/-- **Gluing** two space-time geodesics that agree on the overlap of their parameter sets. -/
theorem IsSpacetimeGeodesic.piecewise_union {γ₁ γ₂ : ℝ → X} {I₁ I₂ : Set ℝ}
    (h₁ : S.IsSpacetimeGeodesic γ₁ I₁) (h₂ : S.IsSpacetimeGeodesic γ₂ I₂) {t : ℝ} (ht₁ : t ∈ I₁)
    (ht₂ : t ∈ I₂) (heq : EqOn γ₁ γ₂ (I₁ ∩ I₂)) [∀ r, Decidable (r ∈ I₁)] :
    S.IsSpacetimeGeodesic (I₁.piecewise γ₁ γ₂) (I₁ ∪ I₂) := by
  refine ⟨h₁.1.union h₂.1, IsPreconnected.union t ht₁ ht₂ h₁.2.1 h₂.2.1, ⟨t, Or.inl ht₁⟩,
    fun s hs => ?_⟩
  rcases hs with hs | hs
  · obtain ⟨e, he, K, hsK, hKI, hKe, hg⟩ := h₁.2.2.2 s hs
    have hpw : EqOn γ₁ (I₁.piecewise γ₁ γ₂) K := fun r hr =>
      (Set.piecewise_eq_of_mem _ _ _ (hKI hr)).symm
    refine ⟨e, he, K, hsK, hKI.trans subset_union_left, fun r hr => hpw hr ▸ hKe r hr, ?_⟩
    exact hg.congr fun r hr => by simp only [hpw hr]
  · obtain ⟨e, he, K, hsK, hKI, hKe, hg⟩ := h₂.2.2.2 s hs
    have hpw : EqOn γ₂ (I₁.piecewise γ₁ γ₂) K := fun r hr => by
      by_cases hr₁ : r ∈ I₁
      · rw [Set.piecewise_eq_of_mem _ _ _ hr₁]; exact (heq ⟨hr₁, hKI hr⟩).symm
      · rw [Set.piecewise_eq_of_notMem _ _ _ hr₁]
    refine ⟨e, he, K, hsK, hKI.trans subset_union_right, fun r hr => hpw hr ▸ hKe r hr, ?_⟩
    exact hg.congr fun r hr => by simp only [hpw hr]

/-- (Construction) a maximal space-time geodesic with initial point `p`, preferred-chart
velocity `v` at `t₀` (choice from SG-19 `exists_maximal_spacetimeGeodesic`). -/
noncomputable def maxGeo (p : X) (v : E) (t₀ : ℝ) : ℝ → X :=
  Classical.choose (S.exists_maximal_spacetimeGeodesic p v t₀)

/-- (Construction) its maximal parameter domain. -/
noncomputable def maxDom (p : X) (v : E) (t₀ : ℝ) : Set ℝ :=
  Classical.choose (Classical.choose_spec (S.exists_maximal_spacetimeGeodesic p v t₀))

theorem maxGeo_spec (p : X) (v : E) (t₀ : ℝ) :
    t₀ ∈ S.maxDom p v t₀ ∧ S.maxGeo p v t₀ t₀ = p ∧ vel (E := E) (S.maxGeo p v t₀) t₀ = v ∧
    S.IsMaximalSpacetimeGeodesic (S.maxGeo p v t₀) (S.maxDom p v t₀) ∧
    ∀ (γ' : ℝ → X) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → t₀ ∈ J → γ' t₀ = p →
      vel (E := E) γ' t₀ = v → J ⊆ S.maxDom p v t₀ ∧ EqOn γ' (S.maxGeo p v t₀) J :=
  (Classical.choose_spec (Classical.choose_spec (S.exists_maximal_spacetimeGeodesic p v t₀))).2

/-- **Extension into the maximal geodesic** from data at any parameter of its domain. -/
theorem maxGeo_ext {p : X} {v : E} {t₀ : ℝ} {σ : ℝ → X} {K : Set ℝ}
    (hσ : S.IsSpacetimeGeodesic σ K) {T : ℝ} (hTK : T ∈ K) (hTD : T ∈ S.maxDom p v t₀)
    (hx : σ T = S.maxGeo p v t₀ T) (hv : vel (E := E) σ T = vel (S.maxGeo p v t₀) T) :
    K ⊆ S.maxDom p v t₀ ∧ EqOn σ (S.maxGeo p v t₀) K := by
  classical
  obtain ⟨-, -, -, hmax, -⟩ := S.maxGeo_spec p v t₀
  have heq := (hσ.eqOn S hmax.1 hTK hTD hx hv).1
  have hg := hmax.1.piecewise_union S hσ hTD hTK (fun r hr => (heq ⟨hr.2, hr.1⟩).symm)
  have hsub := hmax.2 _ _ hg subset_union_left
    (fun r hr => (Set.piecewise_eq_of_mem _ _ _ hr).symm)
  have hKD : K ⊆ S.maxDom p v t₀ := fun r hr => hsub (Or.inr hr)
  exact ⟨hKD, fun r hr => heq ⟨hr, hKD hr⟩⟩

/-- Readings of a space-time geodesic in two charts: the actual transition and its derivative. -/
theorem phaseRead_transition {P : Type*} {C : P → ℝ → X} {q : P} {t : ℝ} {I : Set ℝ}
    (hγ : S.IsSpacetimeGeodesic (C q) I) (ht : t ∈ I) {e e' : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (he' : e' ∈ atlas E X) (hte : C q t ∈ e.source)
    (hte' : C q t ∈ e'.source) :
    phaseRead e' C q t = (transition e e' (phaseRead e C q t).1,
      fderiv ℝ (transition e e') (phaseRead e C q t).1 (phaseRead e C q t).2) := by
  have hc := hγ.continuousAt S ht
  have hy : e (C q t) ∈ (transition e e').source := mem_transition_source hte hte'
  have hd : HasDerivAt (fun s => e (C q s)) (deriv (fun s => e (C q s)) t) t :=
    (hγ.hasDerivAt_chart S ht he hte).differentiableAt.hasDerivAt
  have hcomp := (hasFDerivAt_transition he he' hy).comp_hasDerivAt t hd
  have hev : (fun s => e' (C q s)) =ᶠ[𝓝 t] fun s => transition e e' (e (C q s)) := by
    filter_upwards [eventually_mem_source hc hte] with s hs
    rw [transition_apply_chart hs]
  simp only [phaseRead]
  refine Prod.ext ?_ ?_
  · exact (transition_apply_chart hte).symm
  · rw [hev.deriv_eq]
    exact hcomp.deriv

end LorentzSpacetimeC2

end SingularityLab.Geometry
