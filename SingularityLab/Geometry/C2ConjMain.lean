import SingularityLab.Geometry.C2ConjFree

/-!
# SG-24 §5 main root: interior conjugate point ⇒ actually longer piecewise `C¹` future-timelike
comparison

For any actual `C²` space-time `S`, any actual geodesic `γ`, a unit future-timelike closed segment
`[a,b] ⊆ I` and an actual conjugate pair `a ≤ t₀ < t₁ < b`:

* the conjugate witness `J`, the actual parallel field `P` with `P(t₁) = −D_tJ(t₁)` (SG-20
  `exists_parallelAlong`) and the explicit corrector `W = φ P` give, by `brokenJacobiIndex`,
  `V₀ = 0` on `[a,t₀]`, `V₁ = J + εW` on `[t₀,t₁]`, `V₂ = εW` on `[t₁,b]` with total index
  `−2εα + ε²β < 0`;
* the first piece is the geodesic itself (`radialSlice γ 0 s = γ` by zero-velocity uniqueness), of
  constant proper time `t₀ − a` — this covers the degenerate case `a = t₀` (`[a,a]`, length `0`);
* the last two pieces go through the new splice root `timelikeSplice` (no single-piece zero
  endpoint, one common `δ`, junction equal for every finite `s`);
* the strict second-derivative test gives `b − a < Σ properTimeC2` for all small `s ≠ 0`.

The output is piecewise `C¹` only; no junction velocity matching, no global `C¹` curve.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

theorem rep_zero_field (e : OpenPartialHomeomorph X E) (γ : ℝ → X) :
    rep e γ (fun _ => (0 : E)) = fun _ => 0 :=
  funext fun s => by simp only [rep, map_zero]

theorem c1Along_zero_field {γ : ℝ → X} {I : Set ℝ} : C1Along γ (fun _ => (0 : E)) I :=
  fun t _ => by rw [rep_zero_field]; exact contDiffAt_const

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ}

theorem covDA_zero_field {t : ℝ} : S.covDA γ (fun _ => (0 : E)) t = 0 := by
  simp only [covDA, LorentzMetricC2.covD, rep_zero_field, deriv_const, map_zero, add_zero]

theorem indexDensity_zero_field {t : ℝ} : S.indexDensity γ (fun _ => (0 : E)) t = 0 := by
  have hR : S.riemA γ (fun _ => (0 : E)) (vel γ) (vel γ) t = 0 := by
    show (S.met (γ t)).riemOp _ _ _ 0 = 0
    exact map_zero _
  simp only [indexDensity, gA, S.covDA_zero_field, hR, map_zero, sub_zero]

theorem indexForm_zero_field (a b : ℝ) : S.indexForm γ (fun _ => (0 : E)) a b = 0 := by
  show (∫ t in a..b, S.indexDensity γ (fun _ => (0 : E)) t) = 0
  simp only [S.indexDensity_zero_field, intervalIntegral.integral_zero]

theorem radialSlice_zero_field (s : ℝ) : S.radialSlice γ (fun _ => (0 : E)) s = γ :=
  funext fun _ => (S.radialVar_of_zero (γ := γ) (V := fun _ => (0 : E)) rfl s).1

/-- The unit future-timelike geodesic itself is an actual `C¹` future-timelike curve on any
closed subsegment (degenerate segments included). -/
theorem futureTimelike_geodesic (hγ : S.IsSpacetimeGeodesic γ I) {a b : ℝ} (habI : Icc a b ⊆ I)
    (hunit : ∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = -1)
    (hfut : ∀ t ∈ Icc a b, S.IsFutureVecC2 (γ t) (vel γ t)) : S.IsFutureTimelikeC1On γ a b := by
  intro t ht
  have htI := habI ht
  obtain ⟨ρ, hρ, hKI, hKc⟩ := S.exists_chart_interval hγ htI
  have htK : t ∈ Ioo (t - ρ) (t + ρ) := ⟨by linarith, by linarith⟩
  have hgeo := LorentzSpacetimeC2.IsSpacetimeGeodesic.chart S hγ (chart_mem_atlas E (γ t))
    isOpen_Ioo isPreconnected_Ioo ⟨t, htK⟩ hKI hKc
  refine ⟨hγ.continuousAt S htI, hgeo.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds htK), ?_,
    hfut t ht⟩
  rw [hunit t ht]
  norm_num

theorem properTimeC2_geodesic {a b : ℝ} (hab : a ≤ b)
    (hunit : ∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = -1) : S.properTimeC2 γ a b = b - a := by
  show (∫ t in a..b, Real.sqrt (-(S.gA γ (vel γ) (vel γ) t))) = b - a
  rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => by
    simp only
    rw [hunit t (by rwa [uIcc_of_le hab] at ht), neg_neg, Real.sqrt_one]]
  simp

end LorentzSpacetimeC2

open LorentzSpacetimeC2 in
/-- **SG-24 main root** (`ConjugateLonger`). -/
theorem conjugateLonger : SG24Spec.ConjugateLonger (E := E) (X := X) := by
  intro S γ I a b t₀ t₁ hγ habI hat₀ ht₁b hconj hunit hfut
  obtain ⟨-, ht₀I, ht₁I, h01, J, hJ, hJ0, hP0, hJ1⟩ := hconj
  have hab : a ≤ b := by linarith
  have hbI : b ∈ I := habI ⟨hab, le_rfl⟩
  have ht₁ab : t₁ ∈ Icc a b := ⟨by linarith, ht₁b.le⟩
  obtain ⟨P, hP, hPt⟩ := S.exists_parallelAlong hγ ht₁I (-S.covDA γ J t₁)
  have hT : S.gA γ (vel γ) (vel γ) t₁ < 0 := by rw [hunit t₁ ht₁ab]; norm_num
  obtain ⟨hα, hεpos, hJC, hPC, hWC, horthJW, hW0, hWb, hW1, hIJ, hB, hquad⟩ :=
    brokenJacobiIndex S γ I t₀ t₁ b J P hγ ht₀I hbI h01 ht₁b hJ hJ0 hP0 hJ1 hT hP hPt
  set W := conjCorrector P t₀ t₁ b with hW_def
  set α := S.gA γ (S.covDA γ J) (S.covDA γ J) t₁ with hα_def
  set β := S.indexForm γ W t₀ t₁ + S.indexForm γ W t₁ b with hβ_def
  set ε := conjEps α β with hε_def
  obtain ⟨hsum, hnegf⟩ := hquad ε
  have hneg := hnegf rfl
  set V₁ : ℝ → E := fun t => J t + ε • W t with hV₁_def
  set V₂ : ℝ → E := fun t => ε • W t with hV₂_def
  have hV₁C : C1Along γ V₁ I := c1Along_add_smul hJC hWC ε
  have hV₂C : C1Along γ V₂ I := c1Along_smul hWC ε
  have hsubt : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left hat₀
  have hsub0 : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right (by linarith)
  have horth₁ : ∀ t ∈ Icc t₀ t₁, S.gA γ V₁ (vel γ) t = 0 := fun t ht => by
    have htI : t ∈ I := habI (hsubt ⟨ht.1, ht.2.trans ht₁b.le⟩)
    show (S.met (γ t)).g _ (J t + ε • W t) (vel γ t) = 0
    rw [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    have h1 := (horthJW t htI).1
    have h2 := (horthJW t htI).2
    simp only [gA] at h1 h2
    rw [h1, h2]; ring
  have horth₂ : ∀ t ∈ Icc t₁ b, S.gA γ V₂ (vel γ) t = 0 := fun t ht => by
    have htI : t ∈ I := habI (hsubt ⟨h01.le.trans ht.1, ht.2⟩)
    show (S.met (γ t)).g _ (ε • W t) (vel γ t) = 0
    rw [map_smul, _root_.smul_apply, smul_eq_mul]
    have h2 := (horthJW t htI).2
    simp only [gA] at h2
    rw [h2]; ring
  have horth₀ : ∀ t ∈ Icc a t₀, S.gA γ (fun _ => (0 : E)) (vel γ) t = 0 := fun t _ => by
    show (S.met (γ t)).g _ 0 (vel γ t) = 0
    rw [map_zero, _root_.zero_apply]
  have hV₁t₀ : V₁ t₀ = 0 := by simp [hV₁_def, hJ0, hW0]
  have hV₁₂ : V₁ t₁ = V₂ t₁ := by simp [hV₁_def, hV₂_def, hJ1]
  have hV₂b : V₂ b = 0 := by simp [hV₂_def, hWb]
  obtain ⟨hpts, δ, ⟨hδ, hT12, hval12, Λ₁, hΛd, hΛ0, hΛdd⟩, hlong⟩ :=
    timelikeSplice S γ I V₁ V₂ t₀ t₁ b hγ h01 ht₁b (hsubt.trans habI) hV₁C hV₂C
      (fun t ht => hunit t (hsubt ht)) (fun t ht => hfut t (hsubt ht)) horth₁ horth₂ hV₁t₀ hV₁₂
      hV₂b
  have hI12 : S.indexForm γ V₁ t₀ t₁ + S.indexForm γ V₂ t₁ b = -2 * ε * α + ε ^ 2 * β := hsum
  have hI0 := S.indexForm_zero_field (γ := γ) a t₀
  have hL0 : ∀ σ : ℝ, S.properTimeC2 (S.radialSlice γ (fun _ => (0 : E)) σ) a t₀ = t₀ - a :=
    fun σ => by
      rw [S.radialSlice_zero_field σ]
      exact S.properTimeC2_geodesic hat₀ fun t ht => hunit t (hsub0 ht)
  have hT0 : ∀ σ : ℝ, S.IsFutureTimelikeC1On (S.radialSlice γ (fun _ => (0 : E)) σ) a t₀ :=
    fun σ => by
      rw [S.radialSlice_zero_field σ]
      exact S.futureTimelike_geodesic hγ (hsub0.trans habI) (fun t ht => hunit t (hsub0 ht))
        (fun t ht => hfut t (hsub0 ht))
  have hsumneg : S.indexForm γ V₁ t₀ t₁ + S.indexForm γ V₂ t₁ b < 0 := by rw [hI12]; exact hneg
  obtain ⟨ε', hε', hlt⟩ := hlong hsumneg
  refine ⟨fun _ => 0, V₁, V₂, c1Along_zero_field, hV₁C, hV₂C, horth₀, horth₁, horth₂, rfl,
    hV₁t₀.symm, hV₁₂, hV₂b, by rw [hI0, zero_add]; exact hsumneg, fun s => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hpts s
    exact ⟨(S.radialVar_of_zero (γ := γ) (V := fun _ => (0 : E)) rfl s).1,
      by rw [(S.radialVar_of_zero (γ := γ) (V := fun _ => (0 : E)) rfl s).1, h1], h2, h3⟩
  · refine ⟨δ, hδ, Λ₁, fun s hs => ?_, ?_, hΛ0, ?_⟩
    · have h := (hasDerivAt_const s (t₀ - a)).fun_add (hΛd s hs)
      simp only [zero_add] at h
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun σ => ?_)
      simp only [hL0, add_assoc]
    · rw [hL0, add_assoc, hval12]; ring
    · rw [hI0, zero_add]; exact hΛdd
  · refine ⟨ε', hε', fun s hs0 hsε => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hlt s hs0 hsε
    refine ⟨hT0 s, h1, h2, ?_⟩
    rw [hL0, add_assoc]
    linarith

end SingularityLab.Geometry
