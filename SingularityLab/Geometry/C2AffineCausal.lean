import SingularityLab.Geometry.C2AffineCovariant
import SingularityLab.Geometry.C2TimeReverse

/-! Actual time orientation of affine causal geodesics, with the original
maximal domain carried by its literal preimage. Negative scales use revC2. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.LorentzSpacetimeC2
open Set SG40Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X} {G : ℝ → X} {D : Set ℝ}

theorem cone_comp_affine_pos (hC : ∀ t ∈ D, S.C2ConeAt (G t) (vel G t))
    {α β s : ℝ} (hα : 0 < α) (hs : s ∈ (fun t => α*t+β) ⁻¹' D) :
    S.C2ConeAt (G (α*s+β)) (vel (fun t => G (α*t+β)) s) := by
  rw [vel_comp_affine_local]
  exact (hC (α*s+β) hs).smul hα

theorem cone_comp_affine_neg_revC2 (hC : ∀ t ∈ D, S.C2ConeAt (G t) (vel G t))
    {α β s : ℝ} (hα : α < 0) (hs : s ∈ (fun t => α*t+β) ⁻¹' D) :
    (revC2 S).C2ConeAt (G (α*s+β)) (vel (fun t => G (α*t+β)) s) := by
  rw [vel_comp_affine_local]
  have h := revC2_cone_neg ((hC (α*s+β) hs).smul (neg_pos.mpr hα))
  simpa only [neg_smul, neg_neg] using h

theorem maximalFuture_comp_affine_pos (hG : S.IsMaximalSpacetimeGeodesic G D)
    (hC : ∀ t ∈ D, S.C2ConeAt (G t) (vel G t)) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    S.IsMaximalSpacetimeGeodesic (fun s => G (α*s+β)) ((fun s => α*s+β) ⁻¹' D) ∧
    ∀ s ∈ (fun s => α*s+β) ⁻¹' D,
      S.C2ConeAt (G (α*s+β)) (vel (fun t => G (α*t+β)) s) :=
  ⟨hG.comp_affine' hα.ne' β, fun _ hs => cone_comp_affine_pos hC hα hs⟩

theorem maximalFuture_comp_affine_neg_revC2 (hG : S.IsMaximalSpacetimeGeodesic G D)
    (hC : ∀ t ∈ D, S.C2ConeAt (G t) (vel G t)) {α : ℝ} (hα : α < 0) (β : ℝ) :
    (revC2 S).IsMaximalSpacetimeGeodesic (fun s => G (α*s+β)) ((fun s => α*s+β) ⁻¹' D) ∧
    ∀ s ∈ (fun s => α*s+β) ⁻¹' D,
      (revC2 S).C2ConeAt (G (α*s+β)) (vel (fun t => G (α*t+β)) s) := by
  refine ⟨?_, fun _ hs => cone_comp_affine_neg_revC2 hC hα hs⟩
  change S.IsMaximalSpacetimeGeodesic (fun s => G (α*s+β)) ((fun s => α*s+β) ⁻¹' D)
  exact hG.comp_affine' hα.ne β
end SingularityLab.Geometry.LorentzSpacetimeC2
