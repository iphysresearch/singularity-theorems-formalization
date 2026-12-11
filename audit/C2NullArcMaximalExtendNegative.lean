import SingularityLab.Geometry.C2NullArcMaximalExtend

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

-- Deliberately omit the second original graph; actual geodesic inputs remain.
example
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
      A₁ * r + B₁ ∈ S.maxDom p₀ v₀ 0 ∧ γ₁ r = S.maxGeo p₀ v₀ 0 (A₁ * r + B₁)) :
    ∃ A₂ B₂ : ℝ, 0 < A₂ ∧
      (∀ r ∈ Ioo (-κ₂) (1 + κ₂), A₂ * r + B₂ ∈ S.maxDom p₀ v₀ 0 ∧
        γ₂ r = S.maxGeo p₀ v₀ 0 (A₂ * r + B₂)) ∧
      EqOn (fun s => A₁ * θ₁ s + B₁) (fun s => A₂ * θ₂ s + B₂) (Icc a b) :=
  c2_boundary_null_arc_extend_maxGeo hab hκ₁ hκ₂ hgeo₁ hgeo₂ hcc₁ hcc₂
    hcont₁ hmono₁ hcont₂ hmono₂ hgraph₁ hfront hA₁ hinto₁

end LorentzSpacetimeC2
end SingularityLab.Geometry
