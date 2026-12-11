import SingularityLab.Geometry.SG35Chart
import SingularityLab.Geometry.SG32Bridge

/-!
# SG-35 (V): G12 `HeadSecondVariation` — the head piece in the actual space-time

The chart-polynomial head piece `headVar` (chart `c = chartAt E (σ u₀)`) of `SG35Spec` is read
through the pure chart computation `SG35Chart.head_chart` with

* `G = c ∘ γ` (`γ = normalGeo`, an actual chart geodesic), `V_c = rep c γ V` (`C¹` by the frozen
  `contDiffAt_radialZeta`),
* `K₀ = startCorr` (`C²` because `c ∘ σ` is `C²` near `u₀`), `K₀″(0) = D²(c∘σ)(u₀)(w,w)`,
* `K₁ = joinCorr` (the chart reading of the frozen radial `s`-geodesic at `τ`, a chart geodesic in
  `s`), `K₁″(0) = −Γ(V_c(τ), V_c(τ))`, so the boundary term at `τ` vanishes,

and the boundary term at `0` is `−g(D²(c∘σ)(w,w) + Γ(∂_wσ, ∂_wσ), ℓ) = −II_ℓ(w,w)`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG35Spec

open ContinuousLinearMap Filter Topology Set SG31Spec SG32Spec SG33Spec SG34Spec LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- An open set of parameters containing `[0, τ]` contains `[−η, τ + η]`. -/
theorem exists_Icc_sub {A : Set ℝ} (hA : IsOpen A) {τ : ℝ} (hτ : 0 ≤ τ) (hsub : Icc 0 τ ⊆ A) :
    ∃ η > 0, Icc (-η) (τ + η) ⊆ A := by
  obtain ⟨η, hη, hbox⟩ := SG35Chart.exists_box (O := (univ : Set ℝ) ×ˢ A)
    (isOpen_univ.prod hA) hτ fun t ht => ⟨mem_univ _, hsub ht⟩
  exact ⟨η, hη, fun t ht => (hbox 0 ⟨by linarith, hη.le⟩ t ht).2⟩

variable {d : ℕ} {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E} {u₀ : Fin d → ℝ}

/-- The start correction is `C²` near `0`, with `K₀(0) = K₀′(0) = 0`, `K₀″(0) = D²(c∘σ)(w,w)`. -/
theorem startCorr_props (S : LorentzSpacetimeC2 E X) (hσ : IsNullNormalSurfaceAt S σ ℓ u₀)
    (w : Fin d → ℝ) :
    ∃ ρ₀ > 0, (∀ s ∈ Ioo (-ρ₀) ρ₀, σ (u₀ + s • w) ∈ (chartAt E (σ u₀)).source ∧
        HasDerivAt (startCorr (E := E) σ u₀ w)
          (fderiv ℝ (surfRead (E := E) σ u₀) (u₀ + s • w) w - surfTan σ u₀ w) s ∧
        HasDerivAt (fun r => fderiv ℝ (surfRead (E := E) σ u₀) (u₀ + r • w) w - surfTan σ u₀ w)
          (fderiv ℝ (fderiv ℝ (surfRead (E := E) σ u₀)) (u₀ + s • w) w w) s) ∧
      ContinuousOn (fun s => fderiv ℝ (fderiv ℝ (surfRead (E := E) σ u₀)) (u₀ + s • w) w w)
        (Ioo (-ρ₀) ρ₀) ∧
      startCorr (E := E) σ u₀ w 0 = 0 ∧
      fderiv ℝ (surfRead (E := E) σ u₀) (u₀ + (0 : ℝ) • w) w - surfTan σ u₀ w = 0 := by
  set f := surfRead (E := E) σ u₀ with hf
  have hline : Continuous fun s : ℝ => u₀ + s • w := by fun_prop
  have h2 : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ 2 f u := hσ.2.1.eventually (by simp)
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), σ (u₀ + s • w) ∈ (chartAt E (σ u₀)).source ∧
      ContDiffAt ℝ 2 f (u₀ + s • w) := by
    have hc : Tendsto (fun s : ℝ => u₀ + s • w) (𝓝 0) (𝓝 u₀) := by
      have := hline.tendsto 0; simpa using this
    exact (hc.eventually hσ.1).and (hc.eventually h2)
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hmem : ∀ s ∈ Ioo (-ρ₀) ρ₀, σ (u₀ + s • w) ∈ (chartAt E (σ u₀)).source ∧
      ContDiffAt ℝ 2 f (u₀ + s • w) := fun s hs => hball (by
    rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨hs.1, hs.2⟩)
  have hlin : ∀ s : ℝ, HasDerivAt (fun r : ℝ => u₀ + r • w) w s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const w).const_add u₀
  refine ⟨ρ₀, hρ₀, fun s hs => ⟨(hmem s hs).1, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have hd : DifferentiableAt ℝ f (u₀ + s • w) := (hmem s hs).2.differentiableAt (by norm_num)
    have h1 := hd.hasFDerivAt.comp_hasDerivAt s (hlin s)
    have h3 := (h1.sub_const (f u₀)).sub ((hasDerivAt_id s).smul_const (surfTan σ u₀ w))
    refine h3.congr_deriv ?_
    simp
  · have hd : DifferentiableAt ℝ (fderiv ℝ f) (u₀ + s • w) :=
      ((hmem s hs).2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hcomp : HasDerivAt (fun r : ℝ => fderiv ℝ f (u₀ + r • w))
        (fderiv ℝ (fderiv ℝ f) (u₀ + s • w) w) s := hd.hasFDerivAt.comp_hasDerivAt s (hlin s)
    have h1 : HasDerivAt (fun r : ℝ => fderiv ℝ f (u₀ + r • w) w)
        (fderiv ℝ (fderiv ℝ f) (u₀ + s • w) w w) s := by
      have := hcomp.clm_apply (hasDerivAt_const s w)
      simpa using this
    exact h1.sub_const (surfTan σ u₀ w)
  · intro s hs
    have hc : ContinuousAt (fun u => fderiv ℝ (fderiv ℝ f) u) (u₀ + s • w) :=
      (((hmem s hs).2.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
        (by norm_num)).continuousAt
    have hc' : ContinuousAt (fun r : ℝ => fderiv ℝ (fderiv ℝ f) (u₀ + r • w)) s :=
      ContinuousAt.comp (g := fun u => fderiv ℝ (fderiv ℝ f) u) (f := fun r : ℝ => u₀ + r • w) hc
        hline.continuousAt
    have h2 : ContinuousAt (fun r : ℝ => fderiv ℝ (fderiv ℝ f) (u₀ + r • w) w w) s :=
      (hc'.clm_apply continuousAt_const).clm_apply continuousAt_const
    exact h2.continuousWithinAt
  · simp [startCorr]
  · simp only [zero_smul, add_zero, hf, surfTan, sub_self]

/-- The radial `s`-geodesic at `τ`, read in a chart `e ∋ γ τ`: an actual chart geodesic near
`s = 0` with initial velocity `rep e γ V τ`. -/
theorem joinCorr_props (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {τ : ℝ}
    {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (hte : γ τ ∈ e.source) (V : ℝ → E) :
    ∃ ε₁ > 0, (∀ s ∈ Ioo (-ε₁) ε₁, S.radialVar γ V s τ ∈ e.source ∧
        e (S.radialVar γ V s τ) ∈ (S.metric e he).U ∧
        HasDerivAt (fun r => e (S.radialVar γ V r τ))
          (deriv (fun r => e (S.radialVar γ V r τ)) s) s ∧
        HasDerivAt (deriv (fun r => e (S.radialVar γ V r τ)))
          (-(S.metric e he).Γ (e (S.radialVar γ V s τ))
            (deriv (fun r => e (S.radialVar γ V r τ)) s)
            (deriv (fun r => e (S.radialVar γ V r τ)) s)) s) ∧
      deriv (fun r => e (S.radialVar γ V r τ)) 0 = rep e γ V τ ∧ S.radialVar γ V 0 τ = γ τ := by
  obtain ⟨h0, hq0, hv0, hmax, -⟩ := S.maxGeo_spec (γ τ) (V τ) 0
  have hq := hmax.1
  have hte' : S.maxGeo (γ τ) (V τ) 0 0 ∈ e.source := by rw [hq0]; exact hte
  obtain ⟨ε₁, hε₁, hsub, hsrc⟩ := exists_Ioo_chart hq.1 h0 (hq.continuousAt S h0) hte'
  have hgeo := hq.chart_Ioo S he hε₁ hsub hsrc
  have hI : ∀ s ∈ Ioo (-ε₁) ε₁, s ∈ Ioo (0 - ε₁) (0 + ε₁) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨ε₁, hε₁, fun s hs => ⟨hsrc s (hI s hs), hgeo.mem_U s (hI s hs),
    hgeo.hasDerivAt s (hI s hs), hgeo.hasDerivAt_deriv s (hI s hs)⟩, ?_, hq0⟩
  have hd := deriv_chart (hq.curveDiffAt S h0) he hte'
  refine hd.trans ?_
  simp only [rep, hq0, hv0]

theorem rep_zero_normal (S : LorentzSpacetimeC2 E X) (V : ℝ → E) :
    rep (chartAt E (σ u₀)) (normalGeo S σ ℓ u₀) V 0 = V 0 := by
  simp only [rep, (normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)).2.1]
  rw [trD_self (mem_chart_source E (σ u₀))]
  rfl

/-- The head reading is the chart family of `SG35Chart`. -/
theorem headRead_eq (S : LorentzSpacetimeC2 E X) (w : Fin d → ℝ) (V : ℝ → E) (τ : ℝ) :
    headRead S σ ℓ u₀ w V τ = SG35Chart.phi (fun t => chartAt E (σ u₀) (normalGeo S σ ℓ u₀ t))
      (rep (chartAt E (σ u₀)) (normalGeo S σ ℓ u₀) V) (startCorr (E := E) σ u₀ w)
      (joinCorr S σ ℓ u₀ V τ) τ := rfl

/-- The body of `HeadSecondVariation` for one `δ` (helper). -/
def HeadConcl (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ w : Fin d → ℝ) (V : ℝ → E) (τ δ : ℝ) : Prop :=
  (∀ s ∈ Ioo (-δ) δ,
    headVar S σ ℓ u₀ w V τ s 0 = σ (u₀ + s • w) ∧
    headVar S σ ℓ u₀ w V τ s τ = S.radialVar (normalGeo S σ ℓ u₀) V s τ ∧
    ∀ t ∈ Icc 0 τ, C1CurveAt (E := E) (headVar S σ ℓ u₀ w V τ s) t) ∧
  (∀ t ∈ Icc 0 τ, headVar S σ ℓ u₀ w V τ 0 t = normalGeo S σ ℓ u₀ t ∧
    varField (E := E) (headVar S σ ℓ u₀ w V τ) t = V t) ∧
  ∃ E₁ : ℝ → ℝ,
    (∀ s ∈ Ioo (-δ) δ,
      HasDerivAt (fun r => S.curveEnergyC2 (headVar S σ ℓ u₀ w V τ r) 0 τ) (E₁ s) s) ∧
    E₁ 0 = S.gA (normalGeo S σ ℓ u₀) V (vel (normalGeo S σ ℓ u₀)) τ -
      S.gA (normalGeo S σ ℓ u₀) V (vel (normalGeo S σ ℓ u₀)) 0 ∧
    HasDerivAt E₁ (S.indexForm (normalGeo S σ ℓ u₀) V 0 τ - nullSecondFF S σ ℓ u₀ w w) 0

set_option maxHeartbeats 1000000 in
/-- **G12 with integrability of the head energy density** (helper for G13). -/
theorem head_aux (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (hσ : IsNullNormalSurfaceAt S σ ℓ u₀)
    (V : ℝ → E) (τ : ℝ) (hV : C1Along (normalGeo S σ ℓ u₀) V (normalDom S σ ℓ u₀))
    (hV0 : V 0 = surfTan σ u₀ w) (hτ : 0 < τ) (hτD : τ ∈ normalDom S σ ℓ u₀)
    (hsrc : ∀ t ∈ Icc 0 τ, normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source) :
    ∃ δ : ℝ, 0 < δ ∧ HeadConcl S σ ℓ u₀ w V τ δ ∧
      ∀ s ∈ Ioo (-δ) δ, IntervalIntegrable (fun t => S.gA (headVar S σ ℓ u₀ w V τ s)
        (vel (headVar S σ ℓ u₀ w V τ s)) (vel (headVar S σ ℓ u₀ w V τ s)) t)
        MeasureTheory.volume 0 τ := by
  set γ := normalGeo S σ ℓ u₀ with hγdef
  set D := normalDom S σ ℓ u₀ with hDdef
  set c := chartAt E (σ u₀) with hcdef
  have hc : c ∈ atlas E X := chart_mem_atlas E (σ u₀)
  set M := S.metric c hc with hMdef
  obtain ⟨h0D, hγ0, hv0, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ : S.IsSpacetimeGeodesic γ D := hmax.1
  have hIccD : Icc 0 τ ⊆ D := hγ.2.1.Icc_subset h0D hτD
  have hγc : ContinuousOn γ D := fun t ht => (hγ.continuousAt S ht).continuousWithinAt
  obtain ⟨η, hη, hηA⟩ := exists_Icc_sub (hγc.isOpen_inter_preimage hγ.1 c.open_source) hτ.le
    (fun t ht => ⟨hIccD ht, hsrc t ht⟩)
  set I := Ioo (-η) (τ + η) with hIdef
  have hIA : ∀ t ∈ I, t ∈ D ∧ γ t ∈ c.source := fun t ht => hηA (Ioo_subset_Icc_self ht)
  have hGgeo : M.IsGeodesic (fun t => c (γ t)) I :=
    hγ.chart S hc isOpen_Ioo isPreconnected_Ioo ⟨0, by constructor <;> linarith⟩
      (fun t ht => (hIA t ht).1) (fun t ht => (hIA t ht).2)
  have hVc : ∀ t ∈ I, ContDiffAt ℝ 1 (rep c γ V) t := fun t ht =>
    (S.contDiffAt_radialZeta hγ hV hc (hIA t ht).1 (hIA t ht).2).snd
  have hVcOn : ContDiffOn ℝ 1 (rep c γ V) I := fun t ht => (hVc t ht).contDiffWithinAt
  have hV'c : ContinuousOn (deriv (rep c γ V)) I :=
    hVcOn.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  obtain ⟨ρ₀, hρ₀, hK0, hK0c, hK00, hK01⟩ := startCorr_props S hσ w
  obtain ⟨ε₁, hε₁, hK1, hK1d0, hq0⟩ := joinCorr_props S (γ := γ) (τ := τ) hc
    (hsrc τ ⟨hτ.le, le_rfl⟩) V
  set qc : ℝ → E := fun r => c (S.radialVar γ V r τ) with hqcdef
  set ρ := min ρ₀ ε₁ with hρdef
  have hρ : 0 < ρ := lt_min hρ₀ hε₁
  have hρ₀' : ∀ s ∈ Ioo (-ρ) ρ, s ∈ Ioo (-ρ₀) ρ₀ := fun s hs =>
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
  have hε₁' : ∀ s ∈ Ioo (-ρ) ρ, s ∈ Ioo (-ε₁) ε₁ := fun s hs =>
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
  have hK1' : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt (joinCorr S σ ℓ u₀ V τ)
      (deriv qc s - rep c γ V τ) s := fun s hs => by
    have h := ((hK1 s (hε₁' s hs)).2.2.1.sub_const (c (γ τ))).sub
      ((hasDerivAt_id s).smul_const (rep c γ V τ))
    exact h.congr_deriv (by simp)
  have hK1'' : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt (fun r => deriv qc r - rep c γ V τ)
      (-M.Γ (qc s) (deriv qc s) (deriv qc s)) s := fun s hs =>
    (hK1 s (hε₁' s hs)).2.2.2.sub_const _
  have hK1c : ContinuousOn (fun s => -M.Γ (qc s) (deriv qc s) (deriv qc s)) (Ioo (-ρ) ρ) := by
    have cq : ContinuousOn qc (Ioo (-ρ) ρ) := fun s hs =>
      (hK1 s (hε₁' s hs)).2.2.1.continuousAt.continuousWithinAt
    have cq' : ContinuousOn (deriv qc) (Ioo (-ρ) ρ) := fun s hs =>
      (hK1 s (hε₁' s hs)).2.2.2.continuousAt.continuousWithinAt
    have cΓ := M.contDiffOn_Γ.continuousOn.comp cq fun s hs => (hK1 s (hε₁' s hs)).2.1
    exact ((cΓ.clm_apply cq').clm_apply cq').neg
  have hK0' : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt (startCorr (E := E) σ u₀ w)
      (fderiv ℝ (surfRead (E := E) σ u₀) (u₀ + s • w) w - surfTan σ u₀ w) s := fun s hs =>
    (hK0 s (hρ₀' s hs)).2.1
  have hK0'' : ∀ s ∈ Ioo (-ρ) ρ,
      HasDerivAt (fun r => fderiv ℝ (surfRead (E := E) σ u₀) (u₀ + r • w) w - surfTan σ u₀ w)
        (fderiv ℝ (fderiv ℝ (surfRead (E := E) σ u₀)) (u₀ + s • w) w w) s := fun s hs =>
    (hK0 s (hρ₀' s hs)).2.2
  have hK1z : joinCorr S σ ℓ u₀ V τ 0 = 0 := by
    simp only [joinCorr, zero_smul, sub_zero]
    rw [hq0, sub_self]
  obtain ⟨δ, hδ, hδρ, hbox, ⟨E₁, hE₁, hE₁0, hE₁'⟩, hcont⟩ := SG35Chart.head_chart M
    (G := fun t => c (γ t)) (T := deriv (fun t => c (γ t))) (V := rep c γ V)
    (V' := deriv (rep c γ V)) (K₀ := startCorr (E := E) σ u₀ w) (K₁ := joinCorr S σ ℓ u₀ V τ)
    hτ (by linarith : -η < 0) (by linarith : τ < τ + η) hρ
    (fun t ht => hGgeo.mem_U t ht) (fun t ht => hGgeo.hasDerivAt t ht)
    (fun t ht => hGgeo.hasDerivAt_deriv t ht)
    (fun t ht => ((hVc t ht).differentiableAt one_ne_zero).hasDerivAt) hV'c
    hK0' hK0'' (hK0c.mono fun s hs => hρ₀' s hs) hK1' hK1'' hK1c hK00 hK01 hK1z
    (by rw [hK1d0, sub_self])
  set Φ := SG35Chart.phi (fun t => c (γ t)) (rep c γ V) (startCorr (E := E) σ u₀ w)
    (joinCorr S σ ℓ u₀ V τ) τ with hΦdef
  set Uv := SG35Chart.uvel (deriv (fun t => c (γ t))) (deriv (rep c γ V))
    (startCorr (E := E) σ u₀ w) (joinCorr S σ ℓ u₀ V τ) τ with hUvdef
  have hdom : M.U = c.target := S.domain c hc
  have hHV : ∀ s t, headVar S σ ℓ u₀ w V τ s t = c.symm (Φ s t) := fun s t => rfl
  have hbox' : ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc (-δ) (τ + δ), t ∈ I ∧ Φ s t ∈ c.target :=
    fun s hs t ht => ⟨(hbox s hs t ht).1, hdom ▸ (hbox s hs t ht).2⟩
  have hdΦ : ∀ s : ℝ, ∀ t ∈ I, HasDerivAt (Φ s) (Uv s t) t := fun s t ht =>
    SG35Chart.hasDerivAt_phi_t (hGgeo.hasDerivAt t ht)
      ((hVc t ht).differentiableAt one_ne_zero).hasDerivAt
  have hTc : ∀ t ∈ I, deriv (fun r => c (γ r)) t = rep c γ (vel γ) t := fun t ht =>
    deriv_chart (hγ.curveDiffAt S (hIA t ht).1) hc (hIA t ht).2
  -- the head slices on `[0, τ]`
  have hnb : ∀ t ∈ Icc 0 τ, Ioo (-δ) (τ + δ) ∈ 𝓝 t := fun t ht =>
    Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  have slice : ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc 0 τ,
      headVar S σ ℓ u₀ w V τ s t ∈ c.source ∧ c (headVar S σ ℓ u₀ w V τ s t) = Φ s t ∧
      (fun r => c (headVar S σ ℓ u₀ w V τ s r)) =ᶠ[𝓝 t] Φ s ∧
      C1CurveAt (E := E) (headVar S σ ℓ u₀ w V τ s) t := fun s hs t ht => by
    have htI : t ∈ Icc (-δ) (τ + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨htI', htT⟩ := hbox' s hs t htI
    have hsrc' : headVar S σ ℓ u₀ w V τ s t ∈ c.source := by rw [hHV]; exact c.map_target htT
    have hceq : c (headVar S σ ℓ u₀ w V τ s t) = Φ s t := by rw [hHV]; exact c.right_inv htT
    have hev : (fun r => c (headVar S σ ℓ u₀ w V τ s r)) =ᶠ[𝓝 t] Φ s := by
      filter_upwards [hnb t ht] with r hr
      rw [hHV]
      exact c.right_inv (hbox' s hs r (Ioo_subset_Icc_self hr)).2
    have hΦc : ContinuousAt (Φ s) t := (hdΦ s t htI').continuousAt
    refine ⟨hsrc', hceq, hev, ?_, ?_⟩
    · have hsymm : ContinuousAt c.symm (Φ s t) := c.continuousAt_symm htT
      exact hsymm.comp hΦc
    · set p := chartAt E (headVar S σ ℓ u₀ w V τ s t)
      have hy : Φ s t ∈ (transition c p).source := by
        rw [← hceq]; exact mem_transition_source hsrc' (mem_chart_source E _)
      have hT : ContDiffAt ℝ 1 (transition c p) (Φ s t) :=
        (transition_contDiffAt hc (chart_mem_atlas E _) hy).of_le (by norm_cast)
      have hG1 : ContDiffAt ℝ 1 (fun r => c (γ r)) t :=
        hGgeo.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds htI')
      have hΦ1 : ContDiffAt ℝ 1 (Φ s) t := by
        have hfun : Φ s = fun r => c (γ r) + s • rep c γ V r +
            (1 - r / τ) • startCorr (E := E) σ u₀ w s + (r / τ) • joinCorr S σ ℓ u₀ V τ s := rfl
        rw [hfun]
        exact ((hG1.add ((hVc t htI').const_smul s)).add
          ((contDiffAt_const.sub (contDiffAt_id.div_const τ)).smul contDiffAt_const)).add
          ((contDiffAt_id.div_const τ).smul contDiffAt_const)
      exact hT.comp t hΦ1
  have hΦ0 : ∀ t, Φ 0 t = c (γ t) := fun t => by
    simp only [hΦdef, SG35Chart.phi, hK00, hK1z, zero_smul, smul_zero, add_zero]
  have hEqOn : ∀ r ∈ Icc (-δ) δ, EqOn (fun t => S.gA (headVar S σ ℓ u₀ w V τ r)
      (vel (headVar S σ ℓ u₀ w V τ r)) (vel (headVar S σ ℓ u₀ w V τ r)) t)
      (fun t => M.g (Φ r t) (Uv r t) (Uv r t)) (Icc 0 τ) := fun r hr t ht => by
    obtain ⟨hsr, hce, hev, hC1⟩ := slice r hr t ht
    have hcd : CurveDiffAt (E := E) (headVar S σ ℓ u₀ w V τ r) t :=
      ⟨hC1.1, hC1.2.differentiableAt one_ne_zero⟩
    have hrep : rep c (headVar S σ ℓ u₀ w V τ r) (vel (headVar S σ ℓ u₀ w V τ r)) t =
        Uv r t := by
      rw [← deriv_chart hcd hc hsr, hev.deriv_eq]
      have htI : t ∈ I := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (hdΦ r t htI).deriv
    show S.gA _ _ _ t = _
    rw [S.gA_chart hc hsr, hce, hrep]
  refine ⟨δ, hδ, ⟨fun s hs => ⟨?_, ?_, fun t ht => (slice s (Ioo_subset_Icc_self hs) t ht).2.2.2⟩,
    fun t ht => ⟨?_, ?_⟩, E₁, fun s hs => ?_, ?_, ?_⟩, fun s hs => ?_⟩
  · -- start on the surface
    have hs₀ : s ∈ Ioo (-ρ₀) ρ₀ := hρ₀' s ⟨by linarith [hs.1, hδρ], by linarith [hs.2, hδρ]⟩
    have h : Φ s 0 = c (σ (u₀ + s • w)) := by
      simp only [hΦdef, SG35Chart.phi, startCorr, zero_div, sub_zero, one_smul, zero_smul,
        add_zero]
      have hγ0' : γ 0 = σ u₀ := hγ0
      rw [rep_zero_normal, hV0, hγ0']
      simp only [surfRead]
      abel
    rw [hHV, h]
    exact c.left_inv (hK0 s hs₀).1
  · -- junction with the radial piece
    have hs₁ : s ∈ Ioo (-ε₁) ε₁ := hε₁' s ⟨by linarith [hs.1, hδρ], by linarith [hs.2, hδρ]⟩
    have h : Φ s τ = c (S.radialVar γ V s τ) := by
      simp only [hΦdef, SG35Chart.phi, joinCorr, div_self hτ.ne', sub_self, zero_smul, one_smul]
      abel
    rw [hHV, h]
    exact c.left_inv (hK1 s hs₁).1
  · -- central slice
    rw [hHV, hΦ0]; exact c.left_inv (hsrc t ht)
  · -- variation field
    have hc0 : headVar S σ ℓ u₀ w V τ 0 t = γ t := by rw [hHV, hΦ0]; exact c.left_inv (hsrc t ht)
    have hds : HasDerivAt (fun r => Φ r t) (rep c γ V t) 0 := by
      have h0ρ : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith, hρ⟩
      have h := (((hasDerivAt_id (0 : ℝ)).smul_const (rep c γ V t)).const_add (c (γ t))).add
        ((hK0' 0 h0ρ).const_smul (1 - t / τ)) |>.add ((hK1' 0 h0ρ).const_smul (t / τ))
      refine h.congr_deriv ?_
      rw [hK01, hK1d0, sub_self]
      simp
    have hy : Φ 0 t ∈ (transition c (chartAt E (γ t))).source := by
      rw [hΦ0]; exact mem_transition_source (hsrc t ht) (mem_chart_source E _)
    have htr := ((transition_contDiffAt hc (chart_mem_atlas E (γ t)) hy).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hds
    show deriv (fun r => chartAt E (headVar S σ ℓ u₀ w V τ 0 t)
      (headVar S σ ℓ u₀ w V τ r t)) 0 = V t
    rw [hc0]
    have : (fun r => chartAt E (γ t) (headVar S σ ℓ u₀ w V τ r t)) =
        fun r => transition c (chartAt E (γ t)) (Φ r t) := rfl
    have htr' : HasDerivAt (fun r => transition c (chartAt E (γ t)) (Φ r t))
        (fderiv ℝ (transition c (chartAt E (γ t))) (Φ 0 t) (rep c γ V t)) 0 := htr
    rw [this, htr'.deriv, hΦ0]
    exact pref_rep hc (hsrc t ht)
  · -- energy derivative
    have hEq : ∀ r ∈ Ioo (-δ) δ, S.curveEnergyC2 (headVar S σ ℓ u₀ w V τ r) 0 τ =
        (1 / 2) * ∫ t in (0 : ℝ)..τ, M.g (Φ r t) (Uv r t) (Uv r t) := fun r hr => by
      simp only [LorentzSpacetimeC2.curveEnergyC2]
      congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hτ.le] at ht
      exact hEqOn r (Ioo_subset_Icc_self hr) ht
    have hev : (fun r => S.curveEnergyC2 (headVar S σ ℓ u₀ w V τ r) 0 τ) =ᶠ[𝓝 s]
        fun r => (1 / 2) * ∫ t in (0 : ℝ)..τ, M.g (Φ r t) (Uv r t) (Uv r t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      exact hEq r hr
    exact (hE₁ s hs).congr_of_eventuallyEq hev
  · -- first variation value
    rw [hE₁0, S.gA_chart hc (hsrc τ ⟨hτ.le, le_rfl⟩), S.gA_chart hc (hsrc 0 ⟨le_rfl, hτ.le⟩),
      hTc τ ⟨by linarith, by linarith⟩, hTc 0 ⟨by linarith, by linarith⟩]
  · -- second variation value
    have hγ0' : γ 0 = σ u₀ := hγ0
    have h0I : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
    have hqc0 : qc 0 = c (γ τ) := by simp only [hqcdef]; rw [hq0]
    have hBτ : M.g (c (γ τ)) (-M.Γ (qc 0) (deriv qc 0) (deriv qc 0) +
        M.Γ (c (γ τ)) (rep c γ V τ) (rep c γ V τ)) (deriv (fun t => c (γ t)) τ) = 0 := by
      rw [hqc0, hK1d0, neg_add_cancel, map_zero, zero_apply]
    have hT0 : deriv (fun t => c (γ t)) 0 = ℓ u₀ := by
      rw [hTc 0 h0I, rep_zero_normal, hv0]
    have hB0 : M.g (c (γ 0)) (fderiv ℝ (fderiv ℝ (surfRead (E := E) σ u₀)) (u₀ + (0 : ℝ) • w) w w +
        M.Γ (c (γ 0)) (rep c γ V 0) (rep c γ V 0)) (deriv (fun t => c (γ t)) 0) =
        nullSecondFF S σ ℓ u₀ w w := by
      rw [hT0, rep_zero_normal, hV0, hγ0', zero_smul, add_zero]
      unfold nullSecondFF gBase
      exact M.symm (S.met_mem_U (σ u₀)) _ _
    have hint : (∫ t in (0 : ℝ)..τ,
        (M.g (c (γ t)) (deriv (rep c γ V) t + M.Γ (c (γ t)) (deriv (fun t => c (γ t)) t)
          (rep c γ V t)) (deriv (rep c γ V) t + M.Γ (c (γ t)) (deriv (fun t => c (γ t)) t)
          (rep c γ V t)) - M.g (c (γ t)) (M.riem (c (γ t)) (rep c γ V t)
            (deriv (fun t => c (γ t)) t) (deriv (fun t => c (γ t)) t)) (rep c γ V t))) =
        S.indexForm γ V 0 τ := by
      unfold LorentzSpacetimeC2.indexForm
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hτ.le] at ht
      have htI : t ∈ I := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp only [LorentzSpacetimeC2.indexDensity]
      rw [S.gA_chart hc (hsrc t ht), S.gA_chart hc (hsrc t ht),
        S.rep_covDA (hγ.curveDiffAt S (hIA t htI).1) (hV.alongDiffAt (hIA t htI).1) hc (hsrc t ht),
        S.riemA_chart hc (hsrc t ht), ← hTc t htI]
      rfl
    refine hE₁'.congr_deriv ?_
    rw [hint, hBτ, hB0]
    ring
  · -- integrability of the head energy density
    have hr := Ioo_subset_Icc_self hs
    exact ((hcont s hr).congr (hEqOn s hr)).intervalIntegrable_of_Icc hτ.le

/-- **G12.** -/
theorem headSecondVariation (S : LorentzSpacetimeC2 E X) : HeadSecondVariation S := by
  intro d σ ℓ u₀ w hσ V τ hV hV0 hτ hτD hsrc
  obtain ⟨δ, hδ, h, -⟩ := head_aux S σ ℓ u₀ w hσ V τ hV hV0 hτ hτD hsrc
  exact ⟨δ, hδ, h⟩

end SG35Spec

end SingularityLab.Geometry
