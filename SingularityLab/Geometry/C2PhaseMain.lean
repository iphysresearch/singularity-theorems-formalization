import SingularityLab.Geometry.C2JacobiRealize

/-!
# SG-21 I: the general SG-21 results (§3–§5), stated in full

Each theorem below is the complete general statement of one SG-21 target (§3–§4 spray derivative
and common local `C¹` phase flow, §5.2 chart variation, §5.1 `X`-valued phase families and output
chart readings, §5.2 actual variations are Jacobi fields, §5.3 local realization of any Jacobi
field), proved from `C2PhaseFlow`, `C2PhaseSpacetime`, `C2PhaseVariation`, `C2JacobiRealize`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- §4 the actual spray derivative. -/
theorem spray_derivative :
    ∀ (M : LorentzMetricC2 E) (x : E), x ∈ M.U → ∀ v : E,
      HasFDerivAt M.geodesicField (fderiv ℝ M.geodesicField (x, v)) (x, v) ∧
      ∀ j w : E, fderiv ℝ M.geodesicField (x, v) (j, w) =
        (w, -(fderiv ℝ M.Γ x j v v) - M.Γ x w v - M.Γ x v w) :=
  fun M _ hx v => M.sprayDeriv hx v

/-- §3–§4 common local `C¹` phase flow. -/
theorem local_phase_flow :
    ∀ (M : LorentzMetricC2 E) (t₀ : ℝ) (z₀ : E × E), z₀ ∈ M.phaseDom →
      ∃ (ε : ℝ) (V : Set (E × E)) (Φ : ℝ × (E × E) → E × E),
        M.IsC1PhaseFlow t₀ ε V Φ ∧ z₀ ∈ V ∧
        (∀ z ∈ V, ∀ (σ : ℝ → E × E) (J : Set ℝ), IsOpen J → IsPreconnected J → t₀ ∈ J →
          σ t₀ = z → (∀ t ∈ J, HasDerivAt σ (M.geodesicField (σ t)) t) →
          EqOn σ (fun t => Φ (t, z)) (J ∩ Ioo (t₀ - ε) (t₀ + ε))) ∧
        (∀ z ∈ V, M.IsGeodesic (fun t => (Φ (t, z)).1) (Ioo (t₀ - ε) (t₀ + ε)) ∧
          ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), deriv (fun τ => (Φ (τ, z)).1) t = (Φ (t, z)).2) ∧
        (∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
          HasFDerivAt (fun q => Φ (t, q)) (initDeriv Φ t z) z) ∧
        ContinuousOn (fun p : ℝ × (E × E) => initDeriv Φ p.1 p.2)
          (Ioo (t₀ - ε) (t₀ + ε) ×ˢ V) ∧
        (∀ z ∈ V, initDeriv Φ t₀ z = ContinuousLinearMap.id ℝ (E × E)) ∧
        (∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), ∀ h : E × E,
          HasDerivAt (fun τ => initDeriv Φ τ z h)
            (fderiv ℝ M.geodesicField (Φ (t, z)) (initDeriv Φ t z h)) t) ∧
        (∀ p ∈ Ioo (t₀ - ε) (t₀ + ε) ×ˢ V, HasFDerivAt Φ (fderiv ℝ Φ p) p ∧
          ∀ (δ : ℝ) (h : E × E),
            fderiv ℝ Φ p (δ, h) = δ • M.geodesicField (Φ p) + initDeriv Φ p.1 p.2 h) :=
  fun M t₀ _ hz₀ => M.exists_localPhaseFlow t₀ hz₀

/-- §5.2 (chart level) first variation along any `C¹` curve of data. -/
theorem chart_variation :
    ∀ (M : LorentzMetricC2 E) (t₀ : ℝ) (z₀ : E × E), z₀ ∈ M.phaseDom →
      ∃ (ε : ℝ) (V : Set (E × E)) (Φ : ℝ × (E × E) → E × E),
        M.IsC1PhaseFlow t₀ ε V Φ ∧ z₀ ∈ V ∧
        ∀ (zc : ℝ → E × E) (δ : ℝ), 0 < δ → (∀ s ∈ Ioo (-δ) δ, zc s ∈ V) →
          ContDiffOn ℝ 1 zc (Ioo (-δ) δ) →
          (∀ s ∈ Ioo (-δ) δ, M.IsGeodesic (fun t => (Φ (t, zc s)).1) (Ioo (t₀ - ε) (t₀ + ε))) ∧
          ContDiffOn ℝ 1 (fun q : ℝ × ℝ => Φ (q.2, zc q.1))
            (Ioo (-δ) δ ×ˢ Ioo (t₀ - ε) (t₀ + ε)) ∧
          (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
            (varPos Φ zc t, varVel Φ zc t) = initDeriv Φ t (zc 0) (deriv zc 0) ∧
            HasDerivAt (varPos Φ zc) (varVel Φ zc t) t ∧
            HasDerivAt (varVel Φ zc)
              (-(fderiv ℝ M.Γ (Φ (t, zc 0)).1 (varPos Φ zc t) (Φ (t, zc 0)).2 (Φ (t, zc 0)).2) -
                M.Γ (Φ (t, zc 0)).1 (varVel Φ zc t) (Φ (t, zc 0)).2 -
                M.Γ (Φ (t, zc 0)).1 (Φ (t, zc 0)).2 (varVel Φ zc t)) t ∧
            M.covD (fun τ => (Φ (τ, zc 0)).1) (varPos Φ zc) t =
              varVel Φ zc t + M.Γ (Φ (t, zc 0)).1 (Φ (t, zc 0)).2 (varPos Φ zc t)) ∧
          M.IsJacobiField (fun τ => (Φ (τ, zc 0)).1) (varPos Φ zc) (Ioo (t₀ - ε) (t₀ + ε)) ∧
          varPos Φ zc t₀ = (deriv zc 0).1 ∧
          M.covD (fun τ => (Φ (τ, zc 0)).1) (varPos Φ zc) t₀ =
            (deriv zc 0).2 + M.Γ (zc 0).1 (zc 0).2 (deriv zc 0).1 := by
  intro M t₀ z₀ hz₀
  obtain ⟨ε, V, Φ, hΦ, hz₀V, -, -, hY, -, hY0, hYd, -⟩ := M.exists_localPhaseFlow t₀ hz₀
  exact ⟨ε, V, Φ, hΦ, hz₀V, fun zc δ hδ hzV hzc =>
    LorentzMetricC2.variation_of_flow hΦ hY hY0 hYd hδ hzV hzc⟩

end General

section Spacetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- §5.1 actual `X`-valued phase families and output-chart phase readings. -/
theorem phase_chart (S : LorentzSpacetimeC2 E X) :
    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (t₀ : ℝ) (z₀ : E × E),
      z₀.1 ∈ e.target →
      ∃ (ε : ℝ) (V : Set (E × E)) (Φ : ℝ × (E × E) → E × E),
        (S.metric e he).IsC1PhaseFlow t₀ ε V Φ ∧ z₀ ∈ V ∧
        (∀ z ∈ V, S.IsSpacetimeGeodesic (phaseCurve e Φ z) (Ioo (t₀ - ε) (t₀ + ε)) ∧
          (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
            phaseCurve e Φ z t ∈ e.source ∧ e (phaseCurve e Φ z t) = (Φ (t, z)).1) ∧
          phaseCurve e Φ z t₀ = e.symm z.1 ∧
          vel (E := E) (phaseCurve e Φ z) t₀ =
            trD e (chartAt E (e.symm z.1)) (e.symm z.1) z.2) ∧
        ∀ (e' : OpenPartialHomeomorph X E), e' ∈ atlas E X →
          ∀ p ∈ Ioo (t₀ - ε) (t₀ + ε) ×ˢ V, phaseCurve e Φ p.2 p.1 ∈ e'.source →
            ContDiffAt ℝ 1 (fun q : ℝ × (E × E) => phaseRead e' (phaseCurve e Φ) q.2 q.1) p ∧
            phaseRead e' (phaseCurve e Φ) p.2 p.1 =
              (transition e e' (Φ p).1, fderiv ℝ (transition e e') (Φ p).1 (Φ p).2) := by
  intro e he t₀ z₀ hz₀
  have hz : z₀ ∈ (S.metric e he).phaseDom := ⟨by rw [S.domain]; exact hz₀, mem_univ _⟩
  obtain ⟨ε, V, Φ, hΦ, hz₀V, -⟩ := (S.metric e he).exists_localPhaseFlow t₀ hz
  refine ⟨ε, V, Φ, hΦ, hz₀V, fun z hz => ⟨LorentzSpacetimeC2.isSpacetimeGeodesic_phaseCurve hΦ hz,
    fun t ht => LorentzSpacetimeC2.phaseCurve_mem hΦ hz ht, ?_,
    LorentzSpacetimeC2.vel_phaseCurve_init hΦ hz⟩,
    fun e' he' p hp hpe => LorentzSpacetimeC2.phaseRead_contDiffAt hΦ he' hp hpe⟩
  simp only [phaseCurve, hΦ.init z hz]

/-- §5.2 actual variations in `X` are SG-20 Jacobi fields. -/
theorem variation_jacobi (S : LorentzSpacetimeC2 E X) :
    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (t₀ : ℝ) (z₀ : E × E),
      z₀.1 ∈ e.target →
      ∃ (ε : ℝ) (V : Set (E × E)) (Φ : ℝ × (E × E) → E × E),
        (S.metric e he).IsC1PhaseFlow t₀ ε V Φ ∧ z₀ ∈ V ∧
        ∀ (zc : ℝ → E × E) (δ : ℝ), 0 < δ → (∀ s ∈ Ioo (-δ) δ, zc s ∈ V) →
          ContDiffOn ℝ 1 zc (Ioo (-δ) δ) →
          (∀ s ∈ Ioo (-δ) δ,
            S.IsSpacetimeGeodesic (phaseCurve e Φ (zc s)) (Ioo (t₀ - ε) (t₀ + ε))) ∧
          S.IsJacobiAlong (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s))
            (Ioo (t₀ - ε) (t₀ + ε)) ∧
          (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
            rep e (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s)) t =
              varPos Φ zc t ∧
            rep e (phaseCurve e Φ (zc 0))
                (S.covDA (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s))) t =
              varVel Φ zc t + (S.metric e he).Γ (Φ (t, zc 0)).1 (Φ (t, zc 0)).2 (varPos Φ zc t)) ∧
          rep e (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s)) t₀ =
            (deriv zc 0).1 ∧
          rep e (phaseCurve e Φ (zc 0))
              (S.covDA (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s))) t₀ =
            (deriv zc 0).2 + (S.metric e he).Γ (zc 0).1 (zc 0).2 (deriv zc 0).1 ∧
          ∀ (e' : OpenPartialHomeomorph X E), e' ∈ atlas E X →
            phaseCurve e Φ (zc 0) t₀ ∈ e'.source →
            rep e' (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s)) t₀ =
              trD e e' (phaseCurve e Φ (zc 0) t₀) (deriv zc 0).1 ∧
            rep e' (phaseCurve e Φ (zc 0))
                (S.covDA (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s))) t₀ =
              trD e e' (phaseCurve e Φ (zc 0) t₀)
                ((deriv zc 0).2 + (S.metric e he).Γ (zc 0).1 (zc 0).2 (deriv zc 0).1) := by
  intro e he t₀ z₀ hz₀
  have hz : z₀ ∈ (S.metric e he).phaseDom := ⟨by rw [S.domain]; exact hz₀, mem_univ _⟩
  obtain ⟨ε, V, Φ, hΦ, hz₀V, -, -, hY, -, hY0, hYd, -⟩ :=
    (S.metric e he).exists_localPhaseFlow t₀ hz
  exact ⟨ε, V, Φ, hΦ, hz₀V, fun zc δ hδ hzV hzc =>
    LorentzSpacetimeC2.variationJacobi_of_flow hΦ hY hY0 hYd hδ hzV hzc⟩

/-- §5.3 local realization of any given Jacobi field. -/
theorem jacobi_realization (S : LorentzSpacetimeC2 E X) :
    ∀ (γ : ℝ → X) (I : Set ℝ) (t₀ : ℝ) (J : ℝ → E), S.IsSpacetimeGeodesic γ I → t₀ ∈ I →
      S.IsJacobiAlong γ J I →
      ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), Ioo (t₀ - ε) (t₀ + ε) ⊆ I ∧ ∃ F : ℝ → ℝ → X,
        (∀ s ∈ Ioo (-δ) δ, S.IsSpacetimeGeodesic (F s) (Ioo (t₀ - ε) (t₀ + ε))) ∧
        (∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), F s t ∈ (chartAt E (γ t₀)).source) ∧
        (∀ s ∈ Ioo (-δ) δ,
          chartAt E (γ t₀) (F s t₀) = chartAt E (γ t₀) (γ t₀) + s • J t₀ ∧
          deriv (fun t => chartAt E (γ t₀) (F s t)) t₀ =
            deriv (fun t => chartAt E (γ t₀) (γ t)) t₀ +
              s • (S.covDA γ J t₀ - (S.met (γ t₀)).Γ (chartAt E (γ t₀) (γ t₀))
                (deriv (fun t => chartAt E (γ t₀) (γ t)) t₀) (J t₀))) ∧
        ContDiffOn ℝ 1 (fun q : ℝ × ℝ => phaseRead (chartAt E (γ t₀)) F q.1 q.2)
          (Ioo (-δ) δ ×ˢ Ioo (t₀ - ε) (t₀ + ε)) ∧
        (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), F 0 t = γ t) ∧
        S.IsJacobiAlong γ (varField F) (Ioo (t₀ - ε) (t₀ + ε)) ∧
        (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), varField F t = J t) ∧
        (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), S.covDA γ (varField F) t = S.covDA γ J t) :=
  fun _ _ _ _ hγ ht₀ hJ => S.jacobiRealization hγ ht₀ hJ

end Spacetime

end SingularityLab.Geometry
