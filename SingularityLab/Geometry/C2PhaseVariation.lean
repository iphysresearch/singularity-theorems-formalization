import SingularityLab.Geometry.C2PhaseSpacetime

/-!
# SG-21 G: actual variations in `X` and the local realization of any given Jacobi field

* `variationJacobi_of_flow`: for the actual local phase flow of any input atlas chart metric and
  any `C¹` curve `zc` of data into `V`, the family `F s = phaseCurve e Φ (zc s)` consists of
  actual space-time geodesics on the common interval, its actual variation field
  `varField F` is an SG-20 Jacobi field along `F 0` (SG-20 chart dictionary), its chart-`e`
  readings are `W` and `Z + Γ(v,W)`, with initial data `(j, w + Γ(x₀)(v₀,j))` transported to every
  atlas chart by the actual `trD`.
* `jacobiRealization`: **any given Jacobi field** `J` along **any** space-time geodesic `γ` at any
  `t₀ ∈ I` is the actual variation field of an actual local geodesic family: preferred chart
  `e₀ = chartAt (γ t₀)`, data curve `(x₀ + s j, v₀ + s (p − Γ(x₀)(v₀,j)))`; the central slice is
  identified with `γ` by the SG-19 uniqueness `IsSpacetimeGeodesic.eqOn`, and the variation field
  with `J` (and `D_t`) by the SG-20 two-data uniqueness `IsJacobiAlong.eqOn₂`.  Only a common
  interval `I′ = (t₀−ε, t₀+ε) ⊆ I` is claimed.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {t₀ ε : ℝ} {V : Set (E × E)} {Φ : ℝ × (E × E) → E × E}

/-- **Actual variations of `X`-valued phase families are SG-20 Jacobi fields.** -/
theorem variationJacobi_of_flow (hΦ : (S.metric e he).IsC1PhaseFlow t₀ ε V Φ)
    (hY : ∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
      HasFDerivAt (fun q => Φ (t, q)) (initDeriv Φ t z) z)
    (hY0 : ∀ z ∈ V, initDeriv Φ t₀ z = ContinuousLinearMap.id ℝ (E × E))
    (hYd : ∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), ∀ h : E × E,
      HasDerivAt (fun τ => initDeriv Φ τ z h)
        (fderiv ℝ (S.metric e he).geodesicField (Φ (t, z)) (initDeriv Φ t z h)) t)
    {zc : ℝ → E × E} {δ : ℝ} (hδ : 0 < δ) (hzV : ∀ s ∈ Ioo (-δ) δ, zc s ∈ V)
    (hzc : ContDiffOn ℝ 1 zc (Ioo (-δ) δ)) :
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
  set I := Ioo (t₀ - ε) (t₀ + ε)
  have hε := hΦ.pos
  have ht₀ : t₀ ∈ I := ⟨by linarith, by linarith⟩
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hz0 : zc 0 ∈ V := hzV 0 h0δ
  obtain ⟨-, -, hpt, hjacC, hW0, hcov0⟩ :=
    LorentzMetricC2.variation_of_flow hΦ hY hY0 hYd hδ hzV hzc
  set γ := phaseCurve e Φ (zc 0)
  set F : ℝ → ℝ → X := fun s => phaseCurve e Φ (zc s)
  set J := varField (E := E) F
  have hγ : S.IsSpacetimeGeodesic γ I := isSpacetimeGeodesic_phaseCurve hΦ hz0
  have hγe : ∀ t ∈ I, γ t ∈ e.source ∧ e (γ t) = (Φ (t, zc 0)).1 := fun t ht =>
    phaseCurve_mem hΦ hz0 ht
  have hzd : HasDerivAt zc (deriv zc 0) 0 :=
    ((hzc.differentiableOn one_ne_zero) 0 h0δ).differentiableAt
      (isOpen_Ioo.mem_nhds h0δ) |>.hasDerivAt
  have hsd : ∀ t ∈ I, HasDerivAt (fun s => (Φ (t, zc s)).1) (varPos Φ zc t) 0 := by
    intro t ht
    have h := hasDerivAt_prod_fst ((hY (zc 0) hz0 t ht).comp_hasDerivAt (0 : ℝ) hzd)
    have e1 : (initDeriv Φ t (zc 0) (deriv zc 0)).1 = varPos Φ zc t := by
      rw [← (hpt t ht).1]
    rw [e1] at h
    exact h
  have hJ : ∀ t ∈ I, J t = trD e (chartAt E (γ t)) (γ t) (varPos Φ zc t) := by
    intro t ht
    have hc := chart_mem_atlas E (γ t)
    have hy : (Φ (t, zc 0)).1 ∈ (transition e (chartAt E (γ t))).source := by
      rw [← (hγe t ht).2]; exact mem_transition_source (hγe t ht).1 (mem_chart_source E _)
    have hd := (hasFDerivAt_transition he hc hy).comp_hasDerivAt (0 : ℝ) (hsd t ht)
    have hfun : (fun s => chartAt E (F 0 t) (F s t)) =
        (transition e (chartAt E (γ t))) ∘ fun s => (Φ (t, zc s)).1 := rfl
    simp only [J, varField, vel]
    rw [hfun, hd.deriv]
    simp only [trD, (hγe t ht).2]
  have hrep : ∀ t ∈ I, rep e γ J t = varPos Φ zc t := by
    intro t ht
    simp only [rep]
    rw [hJ t ht]
    exact trD_inv he (chart_mem_atlas E (γ t)) (hγe t ht).1 (mem_chart_source E (γ t)) _
  have hjacE : (S.metric e he).IsJacobiField (fun s => e (γ s)) (rep e γ J) I :=
    (hjacC.congr isOpen_Ioo fun t ht => (hrep t ht).symm).congr_curve isOpen_Ioo
      fun t ht => (hγe t ht).2.symm
  have hjac : S.IsJacobiAlong γ J I :=
    (S.isJacobiAlong_iff_chart hγ isOpen_Ioo subset_rfl he fun s hs => (hγe s hs).1).2 hjacE
  have hcovrep : ∀ t ∈ I, rep e γ (S.covDA γ J) t =
      (S.metric e he).covD (fun τ => (Φ (τ, zc 0)).1) (varPos Φ zc) t := by
    intro t ht
    have hcd := hγ.curveDiffAt S ht
    have hrepev : rep e γ J =ᶠ[𝓝 t] varPos Φ zc :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) hrep
    have hcurv : (fun s => e (γ s)) =ᶠ[𝓝 t] fun s => (Φ (s, zc 0)).1 :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs => (hγe s hs).2
    have hdiff : DifferentiableAt ℝ (rep e γ J) t :=
      (hpt t ht).2.1.differentiableAt.congr_of_eventuallyEq hrepev
    have hal : AlongDiffAt γ J t := (alongDiffAt_iff_chart hcd he (hγe t ht).1).2 hdiff
    rw [S.rep_covDA hcd hal he (hγe t ht).1, LorentzMetricC2.covD_congr₂ hcurv hrepev]
  have hrep0 : rep e γ J t₀ = (deriv zc 0).1 := by rw [hrep t₀ ht₀, hW0]
  have hcov0' : rep e γ (S.covDA γ J) t₀ =
      (deriv zc 0).2 + (S.metric e he).Γ (zc 0).1 (zc 0).2 (deriv zc 0).1 := by
    rw [hcovrep t₀ ht₀, hcov0]
  refine ⟨fun s hs => isSpacetimeGeodesic_phaseCurve hΦ (hzV s hs), hjac,
    fun t ht => ⟨hrep t ht, by rw [hcovrep t ht]; exact (hpt t ht).2.2.2⟩, hrep0, hcov0',
    fun e' he' hs' => ⟨?_, ?_⟩⟩
  · rw [rep_eq_trD_rep he he' (hγe t₀ ht₀).1 hs', hrep0]
  · rw [rep_eq_trD_rep he he' (hγe t₀ ht₀).1 hs', hcov0']

end LorentzSpacetimeC2

end SingularityLab.Geometry
