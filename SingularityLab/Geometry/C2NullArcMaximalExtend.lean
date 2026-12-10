import SingularityLab.Geometry.C2NullArcOverlap
import SingularityLab.Geometry.C2CompactBase

/-!
# Actual boundary arcs extend into one fixed C² maximal geodesic

A positive affine realization of the first arc in a fixed maxGeo extends
to the second overlapping actual arc. Full original-overlap parameter
compatibility determines the new scale and offset. Local equality gives
actual velocity equality; actual maximal extension then covers the entire
new affine arc domain. No new maxGeo is chosen at an extension step.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- Initialize the affine realization of an actual geodesic in its actual
maximal extension, translating the chosen original affine parameter to zero. -/
theorem c2_geodesic_into_maxGeo {γ : ℝ → X} {I : Set ℝ}
    (hγ : S.IsSpacetimeGeodesic γ I) {r : ℝ} (hr : r ∈ I) :
    ∀ s ∈ I, s - r ∈ S.maxDom (γ r) (vel (E := E) γ r) 0 ∧
      γ s = S.maxGeo (γ r) (vel (E := E) γ r) 0 (s - r) := by
  have hδ := hγ.comp_affine' one_ne_zero r
  have h0 : (0 : ℝ) ∈ (fun q => 1 * q + r) ⁻¹' I := by simpa using hr
  obtain ⟨hD0, hp, hv, hmax, hext⟩ := S.maxGeo_spec (γ r) (vel (E := E) γ r) 0
  obtain ⟨hsub, heq⟩ := hext (fun q => γ (1 * q + r)) _ hδ h0 (by simp)
    (by simp only [vel_comp_affine_local, mul_zero, zero_add, one_smul])
  intro s hs
  have hmem : s - r ∈ (fun q => 1 * q + r) ⁻¹' I := by simpa using hs
  exact ⟨hsub hmem, by simpa using heq hmem⟩

/-- Extend an overlapping actual boundary arc into the same already fixed
maxGeo. Its new positive affine parameter agrees with the first original
trace parameter on the entire closed overlap. -/
theorem c2_boundary_null_arc_extend_maxGeo
    {A : Set X} {c γ₁ γ₂ : ℝ → X} {θ₁ θ₂ : ℝ → ℝ}
    {a b κ₁ κ₂ A₁ B₁ : ℝ} {p₀ : X} {v₀ : E}
    (hab : a < b) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hgeo₁ : S.IsSpacetimeGeodesic γ₁ (Ioo (-κ₁) (1 + κ₁)))
    (hgeo₂ : S.IsSpacetimeGeodesic γ₂ (Ioo (-κ₂) (1 + κ₂)))
    (hcc₁ : S.CCPiece γ₁ 0 1) (hcc₂ : S.CCPiece γ₂ 0 1)
    (hcont₁ : ContinuousOn θ₁ (Icc a b)) (hmono₁ : StrictMonoOn θ₁ (Icc a b))
    (hcont₂ : ContinuousOn θ₂ (Icc a b)) (hmono₂ : StrictMonoOn θ₂ (Icc a b))
    (hgraph₁ : ∀ s ∈ Icc a b, θ₁ s ∈ Icc (0 : ℝ) 1 ∧ c s = γ₁ (θ₁ s))
    (hfront : ∀ s ∈ Icc a b, c s ∈ frontier (S.C2IFut A))
    (hA₁ : 0 < A₁)
    (hinto₁ : ∀ r ∈ Ioo (-κ₁) (1 + κ₁),
      A₁ * r + B₁ ∈ S.maxDom p₀ v₀ 0 ∧ γ₁ r = S.maxGeo p₀ v₀ 0 (A₁ * r + B₁))
    (hgraph₂ : ∀ s ∈ Icc a b, θ₂ s ∈ Icc (0 : ℝ) 1 ∧ c s = γ₂ (θ₂ s)) :
    ∃ A₂ B₂ : ℝ, 0 < A₂ ∧
      (∀ r ∈ Ioo (-κ₂) (1 + κ₂), A₂ * r + B₂ ∈ S.maxDom p₀ v₀ 0 ∧
        γ₂ r = S.maxGeo p₀ v₀ 0 (A₂ * r + B₂)) ∧
      EqOn (fun s => A₁ * θ₁ s + B₁) (fun s => A₂ * θ₂ s + B₂) (Icc a b) := by
  obtain ⟨l, m, hl, hparam, heqγ⟩ := c2_boundary_common_trace_affine_overlap hab hκ₁ hκ₂
    hgeo₁ hgeo₂ hcc₁ hcc₂ hcont₁ hmono₁ hcont₂ hmono₂ hgraph₁ hgraph₂ hfront
  let A₂ : ℝ := A₁ / l
  let B₂ : ℝ := B₁ - A₂ * m
  let L : ℝ := l / A₁
  let M : ℝ := m - L * B₁
  let F : ℝ → ℝ := fun q => L * q + M
  have hA₂ : 0 < A₂ := div_pos hA₁ hl
  have hL : L ≠ 0 := (div_pos hl hA₁).ne'
  have hFψ : ∀ r : ℝ, F (A₂ * r + B₂) = r := by
    intro r
    dsimp only [F, L, M, A₂, B₂]
    field_simp [hA₁.ne', hl.ne']
    <;> ring
  have hFτ : ∀ q : ℝ, F q = l * ((q - B₁) / A₁) + m := by
    intro q
    dsimp only [F, L, M]
    field_simp [hA₁.ne']
    <;> ring
  have hτψ : ∀ r : ℝ, (A₁ * r + B₁ - B₁) / A₁ = r := by
    intro r
    field_simp [hA₁.ne']
    <;> ring
  have hψτ : ∀ q : ℝ, A₁ * ((q - B₁) / A₁) + B₁ = q := by
    intro q
    field_simp [hA₁.ne']
    <;> ring
  let t : ℝ := (a + b) / 2
  have ht : t ∈ Icc a b := by dsimp only [t]; constructor <;> linarith
  have hr₁ : θ₁ t ∈ Ioo (-κ₁) (1 + κ₁) := by
    have hr := (hgraph₁ t ht).1
    constructor <;> linarith [hr.1, hr.2]
  have hr₂ : θ₂ t ∈ Ioo (-κ₂) (1 + κ₂) := by
    have hr := (hgraph₂ t ht).1
    constructor <;> linarith [hr.1, hr.2]
  let T : ℝ := A₁ * θ₁ t + B₁
  have hTD : T ∈ S.maxDom p₀ v₀ 0 := (hinto₁ (θ₁ t) hr₁).1
  have hFT : F T = θ₂ t := by
    rw [hFτ]
    change l * ((A₁ * θ₁ t + B₁ - B₁) / A₁) + m = θ₂ t
    rw [hτψ]
    exact (hparam ht).symm
  have hδ := hgeo₂.comp_affine' hL M
  have hTK : T ∈ F ⁻¹' Ioo (-κ₂) (1 + κ₂) := by
    change F T ∈ Ioo (-κ₂) (1 + κ₂)
    rwa [hFT]
  have hτcont : ContinuousAt (fun q : ℝ => (q - B₁) / A₁) T := by fun_prop
  have hτT : (T - B₁) / A₁ = θ₁ t := hτψ _
  have hnear₁ : ∀ᶠ q in 𝓝 T, (q - B₁) / A₁ ∈ Ioo (-κ₁) (1 + κ₁) := by
    apply hτcont.tendsto
    rw [hτT]
    exact isOpen_Ioo.mem_nhds hr₁
  have hnear₂ : ∀ᶠ q in 𝓝 T, F q ∈ Ioo (-κ₂) (1 + κ₂) := hδ.1.mem_nhds hTK
  have hev : (fun q => γ₂ (F q)) =ᶠ[𝓝 T] S.maxGeo p₀ v₀ 0 := by
    filter_upwards [hnear₁, hnear₂] with q hq₁ hq₂
    have hdom : (q - B₁) / A₁ ∈ Ioo (-κ₁) (1 + κ₁) ∩
        (fun r => l * r + m) ⁻¹' Ioo (-κ₂) (1 + κ₂) := by
      refine ⟨hq₁, ?_⟩
      change l * ((q - B₁) / A₁) + m ∈ Ioo (-κ₂) (1 + κ₂)
      rwa [← hFτ]
    calc γ₂ (F q) = γ₁ ((q - B₁) / A₁) := by
          rw [hFτ]; exact (heqγ hdom).symm
      _ = S.maxGeo p₀ v₀ 0 (A₁ * ((q - B₁) / A₁) + B₁) := (hinto₁ _ hq₁).2
      _ = S.maxGeo p₀ v₀ 0 q := by rw [hψτ]
  obtain ⟨hKsub, hKeq⟩ := S.maxGeo_ext hδ hTK hTD hev.self_of_nhds (vel_congr hev)
  refine ⟨A₂, B₂, hA₂, ?_, ?_⟩
  · intro r hr
    have hq : A₂ * r + B₂ ∈ F ⁻¹' Ioo (-κ₂) (1 + κ₂) := by
      change F (A₂ * r + B₂) ∈ Ioo (-κ₂) (1 + κ₂)
      rwa [hFψ]
    refine ⟨hKsub hq, ?_⟩
    have heq := hKeq hq
    change γ₂ (F (A₂ * r + B₂)) = S.maxGeo p₀ v₀ 0 (A₂ * r + B₂) at heq
    rwa [hFψ] at heq
  · intro s hs
    change A₁ * θ₁ s + B₁ = A₂ * θ₂ s + B₂
    rw [hparam hs]
    dsimp only [A₂, B₂]
    field_simp [hl.ne']
    <;> ring

end LorentzSpacetimeC2
end SingularityLab.Geometry
