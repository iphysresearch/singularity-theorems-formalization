import SingularityLab.Geometry.SG29Reparam

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.LorentzSpacetimeC2
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

/-- Pull every actual new extension back by the inverse affine map before using maximality. -/
theorem IsMaximalSpacetimeGeodesic.comp_affine'
    {G : ℝ → X} {D : Set ℝ} (hG : S.IsMaximalSpacetimeGeodesic G D)
    {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    S.IsMaximalSpacetimeGeodesic (fun s => G (α*s+β)) ((fun s => α*s+β) ⁻¹' D) := by
  refine ⟨hG.1.comp_affine' hα β, ?_⟩
  intro H J hH hsub heq
  let ψ : ℝ → ℝ := fun t => α⁻¹*t + -(α⁻¹*β)
  have hφψ (t : ℝ) : α*ψ t+β = t := by
    dsimp [ψ]
    field_simp [hα] <;> ring
  have hψφ (s : ℝ) : ψ (α*s+β) = s := by
    dsimp [ψ]
    field_simp [hα] <;> ring
  have hHback : S.IsSpacetimeGeodesic (fun t => H (ψ t)) (ψ ⁻¹' J) := by
    simpa only [ψ] using
      hH.comp_affine' (l := α⁻¹) (inv_ne_zero hα) (-(α⁻¹*β))
  have hDback : D ⊆ ψ ⁻¹' J := by
    intro t ht
    apply hsub
    change α*ψ t+β ∈ D
    rw [hφψ]
    exact ht
  have hEqback : EqOn G (fun t => H (ψ t)) D := by
    intro t ht
    have hψD : ψ t ∈ (fun s => α*s+β) ⁻¹' D := by
      change α*ψ t+β ∈ D
      rw [hφψ]
      exact ht
    have h := heq hψD
    change G (α*ψ t+β) = H (ψ t) at h
    simpa only [hφψ] using h
  have hJback := hG.2 (fun t => H (ψ t)) (ψ ⁻¹' J) hHback hDback hEqback
  intro s hs
  change α*s+β ∈ D
  apply hJback
  change ψ (α*s+β) ∈ J
  rw [hψφ]
  exact hs

end SingularityLab.Geometry.LorentzSpacetimeC2
