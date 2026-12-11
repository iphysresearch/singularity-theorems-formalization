import SingularityLab.Geometry.C2ThreeBlockGrid
import SingularityLab.Geometry.SG40Q2

/-!
Actual raw families on the flattened head and two radial grids.
One transparent raw branch list; all moving junctions follow from the ACTUAL head join and
the ACTUAL matching initial vectors at t₁. No timelike/Chron conclusion is supplied as input.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology SG32Spec SG35Spec SG39Spec SG40Spec

variable {Y : Type*}

def c2ThreeBlockRaw (H R₁ R₂ : ℝ → ℝ → Y) (N₁ : ℕ) (i : ℕ) : ℝ → ℝ → Y :=
  if i = 0 then H else if i ≤ N₁ then R₁ else R₂

/-- Every moving junction of the ONE flattened list. Interior same-family junctions are
identical; the head junction is eventual and the physical V₁/V₂ junction is pointwise. -/
theorem c2ThreeBlockRaw_junctions (H R₁ R₂ : ℝ → ℝ → Y)
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (T : ℕ → ℝ) {τ t₁ : ℝ}
    (hTτ : T 1 = τ) (hTt : T (N₁ + 1) = t₁)
    (hH : ∀ᶠ s in 𝓝 (0 : ℝ), H s τ = R₁ s τ)
    (hR : ∀ s : ℝ, R₁ s t₁ = R₂ s t₁) :
    ∀ i : ℕ, 0 < i → i < N₁ + 1 + N₂ → ∀ᶠ s in 𝓝 (0 : ℝ),
      c2ThreeBlockRaw H R₁ R₂ N₁ (i - 1) s (T i) =
        c2ThreeBlockRaw H R₁ R₂ N₁ i s (T i) := by
  intro i hi _
  have hi0 : i ≠ 0 := by omega
  by_cases hi1 : i = 1
  · subst i
    have h1le : 1 ≤ N₁ := hN₁
    simpa [c2ThreeBlockRaw, h1le, hTτ] using hH
  · have hp0 : i - 1 ≠ 0 := by omega
    by_cases hi₁ : i ≤ N₁
    · have hp₁ : i - 1 ≤ N₁ := by omega
      exact Eventually.of_forall fun s => by
        simp only [c2ThreeBlockRaw, if_neg hp0, if_pos hp₁, if_neg hi0, if_pos hi₁]
    · by_cases hij : i = N₁ + 1
      · subst i
        have hp : N₁ + 1 - 1 = N₁ := by omega
        have hN0 : N₁ ≠ 0 := by omega
        have hNle : N₁ ≤ N₁ := le_rfl
        exact Eventually.of_forall fun s => by
          simpa only [hp, c2ThreeBlockRaw, if_neg hN0, if_pos hNle, if_neg hi0,
            if_neg hi₁, hTt] using hR s
      · have hp₁ : ¬ i - 1 ≤ N₁ := by omega
        exact Eventually.of_forall fun s => by
          simp only [c2ThreeBlockRaw, if_neg hp0, if_neg hp₁, if_neg hi0, if_neg hi₁]

/-- Actual central curve on every closed cell, with no common C¹ raw extension through
the branch interfaces. -/
theorem c2ThreeBlockRaw_central_cells (H R₁ R₂ : ℝ → ℝ → Y) (γ : ℝ → Y)
    {N₁ N₂ : ℕ} (T : ℕ → ℝ) {τ : ℝ} (hT0 : T 0 = 0) (hTτ : T 1 = τ)
    (hH : ∀ t ∈ Icc 0 τ, H 0 t = γ t)
    (hR₁ : ∀ t : ℝ, R₁ 0 t = γ t) (hR₂ : ∀ t : ℝ, R₂ 0 t = γ t) :
    ∀ i < N₁ + 1 + N₂, ∀ t ∈ Icc (T i) (T (i + 1)),
      c2ThreeBlockRaw H R₁ R₂ N₁ i 0 t = γ t := by
  intro i _ t ht
  by_cases hi0 : i = 0
  · subst i
    simpa [c2ThreeBlockRaw] using hH t (by simpa only [hT0, hTτ] using ht)
  · by_cases hi₁ : i ≤ N₁
    · simpa only [c2ThreeBlockRaw, if_neg hi0, if_pos hi₁] using hR₁ t
    · simpa only [c2ThreeBlockRaw, if_neg hi0, if_neg hi₁] using hR₂ t

/-- The active final raw cell really is R₂; the head really is H. -/
theorem c2ThreeBlockRaw_first_last (H R₁ R₂ : ℝ → ℝ → Y)
    {N₁ N₂ : ℕ} (hN₂ : 0 < N₂) :
    c2ThreeBlockRaw H R₁ R₂ N₁ 0 = H ∧
      c2ThreeBlockRaw H R₁ R₂ N₁ (N₁ + N₂) = R₂ := by
  have hne : N₁ + N₂ ≠ 0 := by omega
  have hgt : ¬ N₁ + N₂ ≤ N₁ := by omega
  constructor
  · simp [c2ThreeBlockRaw]
  · rw [c2ThreeBlockRaw, if_neg hne, if_neg hgt]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- All geometric raw-list input facts are theorems of the ACTUAL SG35 head and actual
maximal radial geodesics. The end is the SPECIFIED normalGeo(b), for every parameter s. -/
theorem c2_actual_head_radial_junction_data (S : LorentzSpacetimeC2 E X)
    {d : ℕ} (σ : (Fin d → ℝ) → X) (ell : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    (V₁ V₂ : ℝ → E) (τ t₁ b : ℝ)
    (hV₁ : C1Along (normalGeo S σ ell u₀) V₁ (normalDom S σ ell u₀))
    (hV0 : V₁ 0 = surfTan σ u₀ w) (hτ : 0 < τ) (hτD : τ ∈ normalDom S σ ell u₀)
    (hsrc : ∀ t ∈ Icc 0 τ, normalGeo S σ ell u₀ t ∈ (chartAt E (σ u₀)).source)
    (hV12 : V₁ t₁ = V₂ t₁) (hV2b : V₂ b = 0) :
    (∀ᶠ s in 𝓝 (0 : ℝ),
      headVar S σ ell u₀ w V₁ τ s 0 = σ (u₀ + s • w) ∧
      headVar S σ ell u₀ w V₁ τ s τ = radialFam S (normalGeo S σ ell u₀) V₁ s τ) ∧
    (∀ s : ℝ, radialFam S (normalGeo S σ ell u₀) V₁ s t₁ =
      radialFam S (normalGeo S σ ell u₀) V₂ s t₁) ∧
    (∀ s : ℝ, radialFam S (normalGeo S σ ell u₀) V₂ s b = normalGeo S σ ell u₀ b) ∧
    (∀ t ∈ Icc 0 τ, headVar S σ ell u₀ w V₁ τ 0 t = normalGeo S σ ell u₀ t) ∧
    (∀ t : ℝ, radialFam S (normalGeo S σ ell u₀) V₁ 0 t = normalGeo S σ ell u₀ t) ∧
    (∀ t : ℝ, radialFam S (normalGeo S σ ell u₀) V₂ 0 t = normalGeo S σ ell u₀ t) := by
  obtain ⟨δ, hδ, hhead, -⟩ := head_aux S σ ell u₀ w hσ V₁ τ hV₁ hV0 hτ hτD hsrc
  have hstartjoin : ∀ᶠ s in 𝓝 (0 : ℝ),
      headVar S σ ell u₀ w V₁ τ s 0 = σ (u₀ + s • w) ∧
      headVar S σ ell u₀ w V₁ τ s τ = radialFam S (normalGeo S σ ell u₀) V₁ s τ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    have hs' : s ∈ Ioo (-δ) δ := abs_lt.mp (by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hs)
    exact ⟨(hhead.1 s hs').1, (hhead.1 s hs').2.1⟩
  refine ⟨hstartjoin, ?_, ?_, fun t ht => (hhead.2.1 t ht).1, ?_, ?_⟩
  · intro s
    change S.maxGeo (normalGeo S σ ell u₀ t₁) (V₁ t₁) 0 s =
      S.maxGeo (normalGeo S σ ell u₀ t₁) (V₂ t₁) 0 s
    rw [hV12]
  · intro s
    exact (S.radialVar_of_zero (γ := normalGeo S σ ell u₀) hV2b s).1
  · intro t
    exact (S.maxGeo_spec (normalGeo S σ ell u₀ t) (V₁ t) 0).2.1
  · intro t
    exact (S.maxGeo_spec (normalGeo S σ ell u₀ t) (V₂ t) 0).2.1

end SingularityLab.Geometry
