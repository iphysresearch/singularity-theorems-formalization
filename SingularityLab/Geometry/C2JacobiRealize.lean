import SingularityLab.Geometry.C2PhaseVariation

/-!
# SG-21 H: local realization of any given Jacobi field by an actual geodesic variation

`jacobiRealization`: for any `S`, any space-time geodesic `γ` on `I`, any `t₀ ∈ I` and any SG-20
Jacobi field `J` along `γ` on `I`, in the preferred chart `e₀ = chartAt (γ t₀)` with
`x₀ = e₀(γ t₀)`, `v₀ = (e₀∘γ)′(t₀)`, `j = J t₀`, `p = D_tJ(t₀)`, the actual phase flow of the
chart metric applied to the data curve `(x₀ + s j, v₀ + s (p − Γ(x₀)(v₀,j)))` gives an actual
family `F` of space-time geodesics on a common `I′ = (t₀−ε, t₀+ε) ⊆ I` (all `|s| < δ`), with
`F 0 = γ` on `I′` (SG-19 `IsSpacetimeGeodesic.eqOn`), actual variation field `= J` and equal actual
covariant derivative on `I′` (SG-20 `IsJacobiAlong.eqOn₂`), and jointly `C¹` phase reading in `e₀`.
The correction `w = p − Γ(x₀)(v₀,j)` is what makes `D_t(∂_sF)(t₀) = p`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- **Local realization of any given Jacobi field by an actual geodesic variation.** -/
theorem jacobiRealization {γ : ℝ → X} {I : Set ℝ} {t₀ : ℝ} {J : ℝ → E}
    (hγ : S.IsSpacetimeGeodesic γ I) (ht₀ : t₀ ∈ I) (hJ : S.IsJacobiAlong γ J I) :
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
      (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), S.covDA γ (varField F) t = S.covDA γ J t) := by
  set e₀ := chartAt E (γ t₀) with he₀def
  have he₀ : e₀ ∈ atlas E X := chart_mem_atlas E (γ t₀)
  set M₀ := S.metric e₀ he₀
  set x₀ := e₀ (γ t₀)
  set v₀ := deriv (fun t => e₀ (γ t)) t₀
  set j := J t₀
  set p := S.covDA γ J t₀
  set w := p - M₀.Γ x₀ v₀ j
  have hγt₀ : γ t₀ ∈ e₀.source := mem_chart_source E (γ t₀)
  have hx₀ : x₀ ∈ e₀.target := e₀.map_source hγt₀
  have hz₀ : (x₀, v₀) ∈ M₀.phaseDom := ⟨by rw [S.domain]; exact hx₀, mem_univ _⟩
  obtain ⟨ε₁, V, Φ, hΦ, hz₀V, -, -, hY, -, hY0, hYd, -⟩ := M₀.exists_localPhaseFlow t₀ hz₀
  have hε₁ := hΦ.pos
  set zc : ℝ → E × E := fun s => (x₀ + s • j, v₀ + s • w)
  have hzcd : ∀ s, HasDerivAt zc (j, w) s := fun s =>
    (((hasDerivAt_id s).smul_const j).const_add x₀).prodMk
      (((hasDerivAt_id s).smul_const w).const_add v₀) |>.congr_deriv (by simp)
  have hzcc : Continuous zc := continuous_iff_continuousAt.2 fun s => (hzcd s).continuousAt
  have hzc0 : zc 0 = (x₀, v₀) := by simp [zc]
  obtain ⟨δ, hδ, hδV⟩ : ∃ δ > (0 : ℝ), ∀ s ∈ Ioo (-δ) δ, zc s ∈ V := by
    have hN : zc ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
      hzcc.continuousAt.preimage_mem_nhds (hΦ.isOpen.mem_nhds (by rw [hzc0]; exact hz₀V))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨δ, hδ, fun s hs => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hs
  have hzcC : ContDiffOn ℝ 1 zc (Ioo (-δ) δ) := by
    have : ContDiff ℝ 1 zc :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk
        (contDiff_const.add (contDiff_id.smul contDiff_const))
    exact this.contDiffOn
  have hzd0 : deriv zc 0 = (j, w) := (hzcd 0).deriv
  obtain ⟨-, hc1, -, -, -, -⟩ :=
    LorentzMetricC2.variation_of_flow hΦ hY hY0 hYd hδ hδV hzcC
  obtain ⟨hslices, hjacF, -, hrep0, hcov0, -⟩ :=
    variationJacobi_of_flow hΦ hY hY0 hYd hδ hδV hzcC
  -- the common interval inside `I`
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.isOpen_iff.1 hγ.1 t₀ ht₀
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hI'1 : Ioo (t₀ - ε) (t₀ + ε) ⊆ Ioo (t₀ - ε₁) (t₀ + ε₁) :=
    Ioo_subset_Ioo (by linarith [min_le_left ε₁ ε₂]) (by linarith [min_le_left ε₁ ε₂])
  have hI'I : Ioo (t₀ - ε) (t₀ + ε) ⊆ I := fun t ht => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_right ε₁ ε₂])
  have ht₀' : t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  have ht₀1 : t₀ ∈ Ioo (t₀ - ε₁) (t₀ + ε₁) := ⟨by linarith, by linarith⟩
  set F : ℝ → ℝ → X := fun s => phaseCurve e₀ Φ (zc s)
  have hF0 : F 0 t₀ = γ t₀ := by
    show e₀.symm (Φ (t₀, zc 0)).1 = γ t₀
    rw [hΦ.init _ (hδV 0 ⟨by linarith, hδ⟩), hzc0]
    exact e₀.left_inv hγt₀
  -- chart reading of each slice
  have hread : ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Ioo (t₀ - ε₁) (t₀ + ε₁),
      HasDerivAt (fun τ => e₀ (F s τ)) (Φ (t, zc s)).2 t := by
    intro s hs t ht
    have hev : (fun τ => e₀ (F s τ)) =ᶠ[𝓝 t] fun τ => (Φ (τ, zc s)).1 :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun τ hτ =>
        (phaseCurve_mem hΦ (hδV s hs) hτ).2
    exact (hasDerivAt_prod_fst (hΦ.ode _ (hδV s hs) t ht)).congr_of_eventuallyEq hev
  -- central slice is `γ`
  have hvel : vel (E := E) (F 0) t₀ = vel γ t₀ := by
    have h1 := vel_phaseCurve_init hΦ (hδV 0 ⟨by linarith, hδ⟩)
    rw [hzc0] at h1
    have hx : e₀.symm x₀ = γ t₀ := e₀.left_inv hγt₀
    simp only [hx] at h1
    rw [show F 0 = phaseCurve e₀ Φ (zc 0) from rfl, hzc0, h1, ← he₀def, trD_self hγt₀]
    rfl
  have hγF : EqOn (F 0) γ (Ioo (t₀ - ε) (t₀ + ε)) := fun t ht =>
    ((hslices 0 ⟨by linarith, hδ⟩).eqOn S hγ ht₀1 ht₀ hF0 hvel).1 ⟨hI'1 ht, hI'I ht⟩
  -- the variation field
  set J' := varField (E := E) F
  have hjac' : S.IsJacobiAlong γ J' (Ioo (t₀ - ε) (t₀ + ε)) :=
    isJacobiAlong_congr_curve isOpen_Ioo hγF fun t ht => hjacF t (hI'1 ht)
  have hrepself : ∀ V' : ℝ → E, rep e₀ (F 0) V' t₀ = V' t₀ := fun V' => by
    simp only [rep, hF0, ← he₀def, trD_self hγt₀]; rfl
  have hJ0 : J' t₀ = J t₀ := by
    have := hrep0
    rw [show phaseCurve e₀ Φ (zc 0) = F 0 from rfl, hrepself, hzd0] at this
    exact this
  have hγFev : F 0 =ᶠ[𝓝 t₀] γ := Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht₀') hγF
  have hP0 : S.covDA γ J' t₀ = S.covDA γ J t₀ := by
    have := hcov0
    rw [show phaseCurve e₀ Φ (zc 0) = F 0 from rfl, hrepself, hzd0, hzc0] at this
    rw [← covDA_congr_curve hγFev, this]
    simp only [w]; abel
  have hJI' : S.IsJacobiAlong γ J (Ioo (t₀ - ε) (t₀ + ε)) := fun t ht => hJ t (hI'I ht)
  have heq := IsJacobiAlong.eqOn₂ S hγ isOpen_Ioo isPreconnected_Ioo hI'I hjac' hJI' ht₀' hJ0 hP0
  refine ⟨δ, hδ, ε, hε, hI'I, F, fun s hs => ?_, fun s hs t ht => ?_, fun s hs => ⟨?_, ?_⟩, ?_,
    hγF, hjac', fun t ht => (heq ht).1, fun t ht => (heq ht).2⟩
  · exact (hslices s hs).congr_mono S isOpen_Ioo isPreconnected_Ioo ⟨t₀, ht₀'⟩ hI'1
      fun _ _ => rfl
  · exact (phaseCurve_mem hΦ (hδV s hs) (hI'1 ht)).1
  · rw [(phaseCurve_mem hΦ (hδV s hs) ht₀1).2, hΦ.init _ (hδV s hs)]
  · rw [(hread s hs t₀ ht₀1).deriv, hΦ.init _ (hδV s hs)]
    rfl
  · have hval : ∀ q ∈ Ioo (-δ) δ ×ˢ Ioo (t₀ - ε) (t₀ + ε),
        phaseRead e₀ F q.1 q.2 = Φ (q.2, zc q.1) := by
      intro q hq
      simp only [phaseRead]
      rw [(phaseCurve_mem hΦ (hδV q.1 hq.1) (hI'1 hq.2)).2,
        (hread q.1 hq.1 q.2 (hI'1 hq.2)).deriv]
    exact (hc1.mono (prod_mono subset_rfl hI'1)).congr hval

end LorentzSpacetimeC2

end SingularityLab.Geometry
