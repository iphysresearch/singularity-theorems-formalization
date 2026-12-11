import SingularityLab.Geometry.C2NullArcAlignment

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set SG27Spec LorentzSpacetimeC2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- Consume two actual boundary-arc witnesses on a common original subinterval.
-- Tangency is an output; frontier membership supplies endpoint nonchronology.
example {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {p : X}
    {ρ κ ro ri : ℝ} {Φ : E → E → E}
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {A : Set X} {c : ℝ → X} {a b t u₁ v₁ u₂ v₂ : ℝ}
    (harc₁ : S.C2BoundaryNullArc A c u₁ v₁) (harc₂ : S.C2BoundaryNullArc A c u₂ v₂)
    (hsub₁ : Icc a b ⊆ Icc u₁ v₁) (hsub₂ : Icc a b ⊆ Icc u₂ v₂)
    (hcR : ∀ s ∈ Icc a b, c s ∈ chartBallSet e (e p) ro)
    (haU : c a ∈ chartBallSet e (e p) ri) (hbU : c b ∈ chartBallSet e (e p) ri)
    (ht : t ∈ Ioo a b) :
    ∃ (κ₁ κ₂ : ℝ) (γ₁ γ₂ : ℝ → X) (s₁ s₂ l m : ℝ),
      0 < κ₁ ∧ 0 < κ₂ ∧ 0 < l ∧ γ₁ s₁ = c t ∧ γ₂ s₂ = c t ∧ s₂ = l * s₁ + m ∧
      S.IsSpacetimeGeodesic γ₁ (Ioo (-κ₁) (1 + κ₁)) ∧
      S.IsSpacetimeGeodesic γ₂ (Ioo (-κ₂) (1 + κ₂)) ∧
      vel (E := E) γ₁ s₁ = l • vel (E := E) γ₂ s₂ ∧
      EqOn γ₁ (fun r => γ₂ (l * r + m))
        (Ioo (-κ₁) (1 + κ₁) ∩ (fun r => l * r + m) ⁻¹' Ioo (-κ₂) (1 + κ₂)) := by
  obtain ⟨κ₁, γ₁, θ₁, hκ₁, huv₁, hcont₁, hmono₁, h0₁, h1₁, hgraph₁,
    himage₁, hgeo₁, hcc₁, hnull₁, hfront₁⟩ := harc₁
  obtain ⟨κ₂, γ₂, θ₂, hκ₂, huv₂, hcont₂, hmono₂, h0₂, h1₂, hgraph₂,
    himage₂, hgeo₂, hcc₂, hnull₂, hfront₂⟩ := harc₂
  have hfront : ∀ s ∈ Icc a b, c s ∈ frontier (S.C2IFut A) := by
    intro s hs
    rw [(hgraph₁ s (hsub₁ hs)).2]
    exact hfront₁ ⟨θ₁ s, (hgraph₁ s (hsub₁ hs)).1, rfl⟩
  have hab := ht.1.trans ht.2
  have hnot := not_c2Chron_of_mem_frontier (hfront a ⟨le_rfl, hab.le⟩)
    (hfront b ⟨hab.le, le_rfl⟩)
  obtain ⟨l, m, hl, hparam, hvel, heq⟩ := c2_common_trace_affine_alignment hcmp hκ₁ hκ₂
    hgeo₁ hgeo₂ hcc₁ hcc₂ (hcont₁.mono hsub₁) (hmono₁.mono hsub₁)
    (hcont₂.mono hsub₂) (hmono₂.mono hsub₂)
    (fun s hs => hgraph₁ s (hsub₁ hs)) hcR haU hbU hnot ht
    (fun s hs => hgraph₂ s (hsub₂ hs))
  exact ⟨κ₁, κ₂, γ₁, γ₂, θ₁ t, θ₂ t, l, m, hκ₁, hκ₂, hl,
    (hgraph₁ t (hsub₁ (Ioo_subset_Icc_self ht))).2.symm,
    (hgraph₂ t (hsub₂ (Ioo_subset_Icc_self ht))).2.symm,
    hparam, hgeo₁, hgeo₂, hvel, heq⟩

#print axioms LorentzSpacetimeC2.c2_common_trace_affine_alignment
end SingularityLab.Geometry
