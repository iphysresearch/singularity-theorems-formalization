import SingularityLab.Geometry.C2IntrinsicPostFocal

/-! Actual post-focal timelike connectors and horismos exit on the original maximal domain, without an NCC-specific numerical focal-time bound. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
noncomputable section
namespace SingularityLab.Geometry
open Set Filter Topology MeasureTheory
open SG32Spec SG34Spec SG35Spec SG38Spec SG39Spec SG40Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}
variable {d : ℕ} [NeZero d] {σ : (Fin d → ℝ) → X} {ell : (Fin d → ℝ) → E}
  {u₀ : Fin d → ℝ} {u : Fin d → Fin d → ℝ} {J : Fin d → ℝ → E}

/-- Raw actual finite surface-index consumer. No numerical focal-time bound is used.
These actual field data are obtained from SG34 below; they are NOT inputs to N. -/
theorem c2_chron_of_negative_surfaceIndex
    {n : ℝ → E} {e : Fin d → ℝ → E}
    (hF : S.IsNullFrameAlong (normalGeo S σ ell u₀) n e (normalDom S σ ell u₀))
    {c : Fin d → ℝ} {t₁ b : ℝ} (ht₁pos : 0 < t₁)
    (hnegative : ∃ V₁ V₂ : ℝ → E,
      C1Along (normalGeo S σ ell u₀) V₁ (normalDom S σ ell u₀) ∧
      C1Along (normalGeo S σ ell u₀) V₂ (normalDom S σ ell u₀) ∧
      (∀ t ∈ normalDom S σ ell u₀,
        S.gA (normalGeo S σ ell u₀) V₁ (vel (normalGeo S σ ell u₀)) t = 0 ∧
        S.gA (normalGeo S σ ell u₀) V₂ (vel (normalGeo S σ ell u₀)) t = 0) ∧
      V₁ 0 = surfTan σ u₀ (∑ a, c a • u a) ∧
      V₁ t₁ = V₂ t₁ ∧ V₂ b = 0 ∧
      surfaceIndex S σ ell u₀ (∑ a, c a • u a) V₁ V₂ t₁ b < 0)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    (hfut : S.IsFutureVecC2 (σ u₀) (ell u₀))
    (hbD : b ∈ normalDom S σ ell u₀) (htb : t₁ < b) :
    ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      S.C2Chron (σ (u₀ + s • ∑ a, c a • u a)) (normalGeo S σ ell u₀ b) := by
  let w : Fin d → ℝ := ∑ a, c a • u a
  let γ := normalGeo S σ ell u₀
  let I := normalDom S σ ell u₀
  obtain ⟨V₁, V₂, hV₁, hV₂, hscreen, hV0, hV12, hV2b, hSI⟩ := hnegative
  obtain ⟨-, τ, hτ, hτt, hτD, hsrc₀⟩ := c2_normal_future_small_head S hσ hfut ht₁pos
  obtain ⟨h0D, -, -, -⟩ := normalGeo_spec S (σ := σ) (ℓ := ell) (u₀ := u₀)
  have hfull : Icc 0 b ⊆ I := hF.geod.2.1.Icc_subset h0D hbD
  have hcont₁ : ContinuousOn γ (Icc τ t₁) := by
    intro t ht
    exact (hF.geod.continuousAt S
      (hfull ⟨hτ.le.trans ht.1, ht.2.trans htb.le⟩)).continuousWithinAt
  have hcont₂ : ContinuousOn γ (Icc t₁ b) := by
    intro t ht
    exact (hF.geod.continuousAt S
      (hfull ⟨ht₁pos.le.trans ht.1, ht.2⟩)).continuousWithinAt
  obtain ⟨N₁, p, e₁, hN₁, hp0, hp1, hpmono, hsrc₁⟩ :=
    c2_exists_strict_atlas_subdivision (E := E) (γ := γ) hτt hcont₁
  obtain ⟨N₂, q, e₂, hN₂, hq0, hq1, hqmono, hsrc₂⟩ :=
    c2_exists_strict_atlas_subdivision (E := E) (γ := γ) htb hcont₂
  let N := N₁ + 1 + N₂
  have hN : 0 < N := by dsimp only [N]; omega
  let T := c2ThreeBlockTime p q
  let e := c2ThreeBlockChart hN₁ hN₂ (chartAt E (σ u₀)) e₁ e₂
  let R := c2ThreeBlockRaw (fun s t => headVar S σ ell u₀ w V₁ τ s t)
    (radialFam S γ V₁) (radialFam S γ V₂) N₁
  let Q := famSecond S (surfFam S σ ell u₀ w V₁ V₂ τ t₁)
  let avg := 2 * surfaceIndex S σ ell u₀ w V₁ V₂ t₁ b / b
  let ν : ℝ → ℝ := fun t => 1 / 4 * ∫ x in (0 : ℝ)..t, (Q x - avg)
  have hFamilies := c2_finite_canonical_families S hN₁ hN₂ σ ell u₀ w hσ hF
    V₁ V₂ τ t₁ b hV₁ hV₂ (fun t ht => (hscreen t ht).1) (fun t ht => (hscreen t ht).2)
    hτ hτt htb hbD hV0 hV12 hV2b hsrc₀ hSI p q hpmono hqmono hp0 hp1 hq0 hq1
    e₁ e₂ hsrc₁ hsrc₂
  obtain ⟨havg, hν0, hνb, -, Le, νe, ρ, hProps⟩ := hFamilies
  let C : ℕ → ℝ → ℝ → X := fun i => chartCorr (e i) (R i) (νe i) (Le i)
  let velC : ℕ → ℝ → ℝ → E := fun i s t => c2ChartCorrVelocity (e i) (R i) (νe i) (Le i) (s, t)
  let κ : ℝ := -avg / 4
  have hκ : 0 < κ := by dsimp only [κ]; linarith
  have hj : p (Fin.last N₁) = q 0 := hp1.trans hq0.symm
  have hend := c2ThreeBlockTime_endpoints p q hp0 hp1 hq0 hq1
  have hT0 : T 0 = 0 := hend.1
  have hTτ : T 1 = τ := hend.2.1
  have hTt : T (N₁ + 1) = t₁ := hend.2.2.1
  have hTN : T N = b := hend.2.2.2
  have hstep : ∀ i < N, T i < T (i + 1) :=
    c2ThreeBlockTime_strict_cells p q hpmono hqmono hj (by rw [hp0]; exact hτ)
  have hcell := c2ThreeBlockChart_actual_sources (γ := γ) hN₁ hN₂ p q hj
    (chartAt E (σ u₀)) e₁ e₂ (chart_mem_atlas E (σ u₀))
    (by simpa only [hp0] using hsrc₀) hsrc₁ hsrc₂
  have he : ∀ i < N, e i ∈ atlas E X := fun i hi => (hcell i hi).1
  have hsrc : ∀ i < N, ∀ t ∈ Icc (T i) (T (i + 1)), γ t ∈ (e i).source :=
    fun i hi => (hcell i hi).2
  have hI : ∀ i < N, Icc (T i) (T (i + 1)) ⊆ I := by
    intro i hi t ht
    have hlo : 0 ≤ T i := by
      have h := (c2_nat_strict_grid_bounds (N := N) hstep i hi.le).1
      rw [hT0] at h
      exact h
    have hhi : T (i + 1) ≤ b := by
      have h := (c2_nat_strict_grid_bounds (N := N) hstep (i + 1) (by omega)).2
      rw [hTN] at h
      exact h
    exact hfull ⟨hlo.trans ht.1, ht.2.trans hhi⟩
  have hLeq : ∀ i < N, EqOn (Le i) (rep (e i) γ n) (Icc (T i) (T (i + 1))) :=
    fun i hi => (hProps i hi).2.1
  have hνeq : ∀ i < N, EqOn (νe i) ν (Icc (T i) (T (i + 1))) :=
    fun i hi => (hProps i hi).2.2.2.1
  have hρpos : ∀ i < N, 0 < ρ i := fun i hi => (hProps i hi).2.2.2.2.1
  have hData (i : ℕ) (hi : i < N) := (hProps i hi).2.2.2.2.2
  have hbase : ∀ i < N, ∀ t ∈ Icc (T i) (T (i + 1)), (R i) 0 =ᶠ[𝓝 t] γ :=
    fun i hi t ht => ((hData i hi).2.2.2.1 t ht).1
  have hcenter : ∀ i < N, ∀ t ∈ Icc (T i) (T (i + 1)), C i 0 t = γ t :=
    fun i hi t ht => ((hData i hi).2.2.2.1 t ht).2.1
  have hrawcont : ∀ i < N, ∀ t ∈ Icc (T i) (T (i + 1)),
      ContinuousAt (fun z : ℝ × ℝ => R i z.1 z.2) (0, t) :=
    c2_actual_three_block_raw_continuous_base S (N₁ := N₁) (N₂ := N₂)
      σ ell u₀ w hσ V₁ V₂ τ hV₁ hV₂ hτ hτD hsrc₀ T hT0 hTτ hI
  obtain ⟨hHJ, hRJ, hRend, -, -, -⟩ := c2_actual_head_radial_junction_data
    S σ ell u₀ w hσ V₁ V₂ τ t₁ b hV₁ hV0 hτ hτD hsrc₀ hV12 hV2b
  have hrawjoin : ∀ i : ℕ, 0 < i → i < N → ∀ᶠ s in 𝓝 (0 : ℝ),
      R (i - 1) s (T i) = R i s (T i) :=
    c2ThreeBlockRaw_junctions (N₁ := N₁) (N₂ := N₂)
      (fun s t => headVar S σ ell u₀ w V₁ τ s t)
      (radialFam S γ V₁) (radialFam S γ V₂) hN₁ T hTτ hTt
      (hHJ.mono (fun _ hs => hs.2)) hRJ
  have hΔ := c2_finite_corrected_mismatch_isLittleO (N := N) (γ := γ) (n := n)
    (ν := ν) (Le := Le) (νe := νe) (T := T) (e := e) (R := R)
    hstep he hsrc hLeq hνeq hbase hrawcont hrawjoin
  have hfuture := c2_finite_canonical_centers_future S hσ hfut
    (N := N) (T := T) (e := e) (R := R) (Le := Le) (νe := νe)
    hstep he hI hsrc (fun i hi => hbase i hi (T i) ⟨le_rfl, (hstep i hi).le⟩)
  obtain ⟨δG, hδG, hchron⟩ := c2Chron_of_finite_canonical_repairs S hN
    (C := C) (e := e) (T := T) (v := velC) (ρ := ρ) (γ := γ) (κ := κ)
    hκ hstep he hρpos
    (fun i hi => (hData i hi).1)
    (fun i hi => (hData i hi).2.1)
    (fun i hi => (hData i hi).2.2.1)
    (fun i hi t ht => ((hData i hi).2.2.2.1 t ht).2.2.2.1)
    (fun i hi t ht => ((hData i hi).2.2.2.1 t ht).2.2.2.2)
    hcenter
    (fun i hi s hs t ht => ((hData i hi).2.2.2.2.1 s hs t ht).1)
    (fun i hi s hs t ht => ((hData i hi).2.2.2.2.1 s hs t ht).2.1)
    (fun i hi s hs t ht => ((hData i hi).2.2.2.2.1 s hs t ht).2.2.1)
    (fun i hi s hs t ht => ((hData i hi).2.2.2.2.1 s hs t ht).2.2.2)
    hfuture hΔ
  have hNpred : N - 1 = N₁ + N₂ := by dsimp only [N]; omega
  have hlastRaw : ∀ s : ℝ, R (N - 1) s b = γ b := by
    intro s
    rw [hNpred]
    have hsel := (c2ThreeBlockRaw_first_last (N₁ := N₁) (N₂ := N₂)
      (fun s t => headVar S σ ell u₀ w V₁ τ s t)
      (radialFam S γ V₁) (radialFam S γ V₂) hN₂).2
    change c2ThreeBlockRaw (fun s t => headVar S σ ell u₀ w V₁ τ s t)
      (radialFam S γ V₁) (radialFam S γ V₂) N₁ (N₁ + N₂) s b = γ b
    rw [hsel]
    exact hRend s
  have hlast : ∀ s : ℝ, c2CanonicalCellNode C T s N = γ b :=
    c2_final_canonical_node_eq (γ := γ) (ν := ν) (Le := Le) (νe := νe)
      (R := R) (T := T) (e := e) hN hstep hTN hνb hsrc hνeq hlastRaw
  have h0N : (0 : ℕ) < N := hN
  have hstart : ∀ s : ℝ, |s| < ρ 0 → C 0 s 0 = σ (u₀ + s • w) :=
    (hData 0 h0N).2.2.2.2.2 rfl
  refine ⟨min δG (ρ 0), lt_min hδG (hρpos 0 h0N), fun s hs0 hs => ?_⟩
  have hc := hchron s hs0 (hs.trans_le (min_le_left _ _))
  have hfirst : c2CanonicalCellNode C T s 0 = σ (u₀ + s • w) := by
    change C 0 s (T 0) = σ (u₀ + s • w)
    rw [hT0]
    exact hstart s (hs.trans_le (min_le_right _ _))
  rw [hfirst, hlast s] at hc
  exact hc


/-- SG34's actual negative broken-field construction, separated from NCC focusing.
The actual χ=−II boundary term is retained; no new curvature premise. -/
theorem c2_negative_surfaceIndex_of_focalComb
    (hdim : Module.finrank ℝ E = d+1+1)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    (hu : IsOrthonormalTangent S σ u₀ u) (hJ : IsSurfaceJacobi S σ ell u₀ u J)
    {c : Fin d → ℝ} {t₁ β b : ℝ} (hc : c ≠ 0)
    (ht₁D : t₁ ∈ normalDom S σ ell u₀) (ht₁pos : 0 < t₁)
    (hfoc : focalComb J c t₁ = β • vel (normalGeo S σ ell u₀) t₁)
    (hb : b ∈ normalDom S σ ell u₀) (h1b : t₁ < b) :
    ∃ V₁ V₂ : ℝ → E,
      C1Along (normalGeo S σ ell u₀) V₁ (normalDom S σ ell u₀) ∧
      C1Along (normalGeo S σ ell u₀) V₂ (normalDom S σ ell u₀) ∧
      (∀ t ∈ normalDom S σ ell u₀,
        S.gA (normalGeo S σ ell u₀) V₁ (vel (normalGeo S σ ell u₀)) t = 0 ∧
        S.gA (normalGeo S σ ell u₀) V₂ (vel (normalGeo S σ ell u₀)) t = 0) ∧
      V₁ 0 = surfTan σ u₀ (∑ a, c a • u a) ∧
      V₁ t₁ = V₂ t₁ ∧ V₂ b = 0 ∧
      surfaceIndex S σ ell u₀ (∑ a, c a • u a) V₁ V₂ t₁ b < 0 := by
  obtain ⟨P, -, -, hYsC, hWC, horthW, -, hWb, -, -, hall⟩ :=
    surfaceFocalIndex S d hdim σ ell u₀ u hσ hu J hJ c t₁ β b hc ht₁D ht₁pos hfoc hb h1b
  obtain ⟨-, -, -, hperp, -⟩ :=
    surfaceFocalScreen S d hdim σ ell u₀ u hσ hu J hJ c t₁ β hc ht₁D ht₁pos hfoc
  set ε₀ := conjEps
    (S.gA (normalGeo S σ ell u₀)
      (S.covDA (normalGeo S σ ell u₀) (screenFocal S σ ell u₀ J c β t₁))
      (S.covDA (normalGeo S σ ell u₀) (screenFocal S σ ell u₀ J c β t₁)) t₁)
    (S.indexForm (normalGeo S σ ell u₀) (conjCorrector P 0 t₁ b) 0 t₁ +
      S.indexForm (normalGeo S σ ell u₀) (conjCorrector P 0 t₁ b) t₁ b) with hε₀
  obtain ⟨hV0, hV1, -, hneg, -⟩ := hall ε₀
  refine ⟨fun t => screenFocal S σ ell u₀ J c β t₁ t + ε₀ • conjCorrector P 0 t₁ b t,
    fun t => ε₀ • conjCorrector P 0 t₁ b t, c1Along_add_smul hYsC hWC ε₀, c1Along_smul hWC ε₀,
    fun t ht => ⟨?_, ?_⟩, hV0, hV1, by simp only [hWb, smul_zero], hneg rfl⟩
  · have h1 := (hperp t ht).1
    have h2 := horthW t ht
    simp only [LorentzSpacetimeC2.gA] at h1 h2 ⊢
    rw [map_add, map_smul, _root_.add_apply, _root_.smul_apply, h1, h2, smul_zero, add_zero]
  · have h2 := horthW t ht
    simp only [LorentzSpacetimeC2.gA] at h2 ⊢
    rw [map_smul, _root_.smul_apply, h2, smul_zero]

/-- Same actual surface Jacobi focal combination gives an ACTUAL future timelike connection
at every specified later point of its ACTUAL maximal domain. No t₁_bound premise. -/
theorem c2_surfaceFocal_chron_after_b
    (hdim : Module.finrank ℝ E = d+1+1)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    (hu : IsOrthonormalTangent S σ u₀ u) (hJ : IsSurfaceJacobi S σ ell u₀ u J)
    (hfut : S.IsFutureVecC2 (σ u₀) (ell u₀))
    {c : Fin d → ℝ} {t₁ β b : ℝ} (hc : c ≠ 0)
    (ht₁D : t₁ ∈ normalDom S σ ell u₀) (ht₁pos : 0 < t₁)
    (hfoc : focalComb J c t₁ = β • vel (normalGeo S σ ell u₀) t₁)
    (hbD : b ∈ normalDom S σ ell u₀) (htb : t₁ < b) :
    ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      S.C2Chron (σ (u₀ + s • ∑ a, c a • u a)) (normalGeo S σ ell u₀ b) := by
  obtain ⟨n, e, hF, -, -⟩ := exists_adaptedFrame S hdim hσ hu
  exact c2_chron_of_negative_surfaceIndex hF ht₁pos
    (c2_negative_surfaceIndex_of_focalComb hdim hσ hu hJ hc ht₁D ht₁pos hfoc hbD htb)
    hσ hfut hbD htb

/-- Actual moved start belongs to the SAME actual embedded carrier. -/
theorem c2_surfaceFocal_mem_ifut_after_b
    (hdim : Module.finrank ℝ E = d+1+1)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    (hu : IsOrthonormalTangent S σ u₀ u) (hJ : IsSurfaceJacobi S σ ell u₀ u J)
    (hfut : S.IsFutureVecC2 (σ u₀) (ell u₀))
    {c : Fin d → ℝ} {t₁ β b : ℝ} (hc : c ≠ 0)
    (ht₁D : t₁ ∈ normalDom S σ ell u₀) (ht₁pos : 0 < t₁)
    (hfoc : focalComb J c t₁ = β • vel (normalGeo S σ ell u₀) t₁)
    (hbD : b ∈ normalDom S σ ell u₀) (htb : t₁ < b)
    {Z : Set X} (CZ : C2EmbeddedCarrierChart Z σ u₀) :
    normalGeo S σ ell u₀ b ∈ S.C2IFut Z := by
  obtain ⟨δ, hδ, hchron⟩ := c2_surfaceFocal_chron_after_b
    hdim hσ hu hJ hfut hc ht₁D ht₁pos hfoc hbD htb
  apply c2_ifut_of_embedded_varying_chron S (w := ∑ a, c a • u a) CZ
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
  intro hs0
  exact hchron s hs0 (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hs)

/-- Actual future horismos exclusion, with no NCC numerical bound. -/
theorem c2_surfaceFocal_not_mem_efut_after_b
    (hdim : Module.finrank ℝ E = d+1+1)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    (hu : IsOrthonormalTangent S σ u₀ u) (hJ : IsSurfaceJacobi S σ ell u₀ u J)
    (hfut : S.IsFutureVecC2 (σ u₀) (ell u₀))
    {c : Fin d → ℝ} {t₁ β b : ℝ} (hc : c ≠ 0)
    (ht₁D : t₁ ∈ normalDom S σ ell u₀) (ht₁pos : 0 < t₁)
    (hfoc : focalComb J c t₁ = β • vel (normalGeo S σ ell u₀) t₁)
    (hbD : b ∈ normalDom S σ ell u₀) (htb : t₁ < b)
    {Z : Set X} (CZ : C2EmbeddedCarrierChart Z σ u₀) :
    normalGeo S σ ell u₀ b ∉ S.C2EFut Z := by
  intro hE
  exact hE.2 (c2_surfaceFocal_mem_ifut_after_b
    hdim hσ hu hJ hfut hc ht₁D ht₁pos hfoc hbD htb CZ)

/-- Actual topological causal-future frontier exclusion follows from true IFut openness. -/
theorem c2_surfaceFocal_not_mem_frontier_jfut_after_b
    (hdim : Module.finrank ℝ E = d+1+1)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    (hu : IsOrthonormalTangent S σ u₀ u) (hJ : IsSurfaceJacobi S σ ell u₀ u J)
    (hfut : S.IsFutureVecC2 (σ u₀) (ell u₀))
    {c : Fin d → ℝ} {t₁ β b : ℝ} (hc : c ≠ 0)
    (ht₁D : t₁ ∈ normalDom S σ ell u₀) (ht₁pos : 0 < t₁)
    (hfoc : focalComb J c t₁ = β • vel (normalGeo S σ ell u₀) t₁)
    (hbD : b ∈ normalDom S σ ell u₀) (htb : t₁ < b)
    {Z : Set X} (CZ : C2EmbeddedCarrierChart Z σ u₀) :
    normalGeo S σ ell u₀ b ∉ frontier (S.C2JFut Z) := by
  have hI := c2_surfaceFocal_mem_ifut_after_b
    hdim hσ hu hJ hfut hc ht₁D ht₁pos hfoc hbD htb CZ
  have hJ := S.c2IFut_subset_c2JFut Z hI
  apply (mem_interior_iff_notMem_frontier hJ).mp
  apply interior_mono (S.c2IFut_subset_c2JFut Z)
  rwa [(S.isOpen_c2IFut Z).interior_eq]

/-- Compatibility ONLY: every old NCC-specific certificate supplies the new local input.
The old certificate and its numerical bound are preserved verbatim. -/
theorem C2FocalTimeCertificate.chron_after_b_via_boundFree_consumer
    (F : C2FocalTimeCertificate (S := S) d σ ell u₀ u J)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    (hfut : S.IsFutureVecC2 (σ u₀) (ell u₀)) {b : ℝ}
    (hbD : b ∈ normalDom S σ ell u₀) (htb : F.t₁ < b) :
    ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      S.C2Chron (σ (u₀ + s • ∑ a, F.c a • u a)) (normalGeo S σ ell u₀ b) :=
  c2_chron_of_negative_surfaceIndex F.nullFrame F.t₁_pos
    (F.negative_index b hbD htb) hσ hfut hbD htb

end LorentzSpacetimeC2
end SingularityLab.Geometry
