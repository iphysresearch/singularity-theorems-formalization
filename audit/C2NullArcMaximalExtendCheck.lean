import SingularityLab.Geometry.C2NullArcMaximalExtend

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set LorentzSpacetimeC2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- Initialize from one actual boundary arc, then extend the second into that
-- same maximal geodesic without supplying tangent compatibility or a bridge.
example {A : Set X} {c : ℝ → X} {a b t u₁ v₁ u₂ v₂ : ℝ}
    (harc₁ : S.C2BoundaryNullArc A c u₁ v₁) (harc₂ : S.C2BoundaryNullArc A c u₂ v₂)
    (hsub₁ : Icc a b ⊆ Icc u₁ v₁) (hsub₂ : Icc a b ⊆ Icc u₂ v₂)
    (ht : t ∈ Ioo a b) :
    ∃ (p₀ : X) (v₀ : E) (γ₂ : ℝ → X) (κ₂ : ℝ) (θ₁ θ₂ : ℝ → ℝ) (A₂ B₂ : ℝ),
      p₀ = c t ∧ 0 < κ₂ ∧ 0 < A₂ ∧
      S.IsSpacetimeGeodesic γ₂ (Ioo (-κ₂) (1 + κ₂)) ∧
      (∀ r ∈ Ioo (-κ₂) (1 + κ₂), A₂ * r + B₂ ∈ S.maxDom p₀ v₀ 0 ∧
        γ₂ r = S.maxGeo p₀ v₀ 0 (A₂ * r + B₂)) ∧
      EqOn (fun s => θ₁ s - θ₁ t) (fun s => A₂ * θ₂ s + B₂) (Icc a b) ∧
      ∀ s ∈ Icc a b, c s = S.maxGeo p₀ v₀ 0 (A₂ * θ₂ s + B₂) := by
  obtain ⟨κ₁, γ₁, θ₁, hκ₁, huv₁, hcont₁, hmono₁, h0₁, h1₁, hgraph₁,
    himage₁, hgeo₁, hcc₁, hnull₁, hfront₁⟩ := harc₁
  obtain ⟨κ₂, γ₂, θ₂, hκ₂, huv₂, hcont₂, hmono₂, h0₂, h1₂, hgraph₂,
    himage₂, hgeo₂, hcc₂, hnull₂, hfront₂⟩ := harc₂
  have hr₁ : θ₁ t ∈ Ioo (-κ₁) (1 + κ₁) := by
    have hr := (hgraph₁ t (hsub₁ (Ioo_subset_Icc_self ht))).1
    constructor <;> linarith [hr.1, hr.2]
  have hinit := c2_geodesic_into_maxGeo hgeo₁ hr₁
  have hinto₁ : ∀ r ∈ Ioo (-κ₁) (1 + κ₁),
      1 * r + -θ₁ t ∈ S.maxDom (γ₁ (θ₁ t)) (vel (E := E) γ₁ (θ₁ t)) 0 ∧
        γ₁ r = S.maxGeo (γ₁ (θ₁ t)) (vel (E := E) γ₁ (θ₁ t)) 0 (1 * r + -θ₁ t) := by
    simpa only [one_mul, sub_eq_add_neg] using hinit
  have hfront : ∀ s ∈ Icc a b, c s ∈ frontier (S.C2IFut A) := by
    intro s hs
    rw [(hgraph₁ s (hsub₁ hs)).2]
    exact hfront₁ ⟨θ₁ s, (hgraph₁ s (hsub₁ hs)).1, rfl⟩
  obtain ⟨A₂, B₂, hA₂, hinto₂, hparams⟩ := c2_boundary_null_arc_extend_maxGeo
    (ht.1.trans ht.2) hκ₁ hκ₂ hgeo₁ hgeo₂ hcc₁ hcc₂ (hcont₁.mono hsub₁)
    (hmono₁.mono hsub₁) (hcont₂.mono hsub₂) (hmono₂.mono hsub₂)
    (fun s hs => hgraph₁ s (hsub₁ hs)) hfront zero_lt_one hinto₁
    (fun s hs => hgraph₂ s (hsub₂ hs))
  refine ⟨γ₁ (θ₁ t), vel (E := E) γ₁ (θ₁ t), γ₂, κ₂, θ₁, θ₂, A₂, B₂,
    (hgraph₁ t (hsub₁ (Ioo_subset_Icc_self ht))).2.symm, hκ₂, hA₂, hgeo₂, hinto₂, ?_, ?_⟩
  · simpa only [one_mul, sub_eq_add_neg] using hparams
  · intro s hs
    have hr := (hgraph₂ s (hsub₂ hs)).1
    have hrI : θ₂ s ∈ Ioo (-κ₂) (1 + κ₂) := by constructor <;> linarith [hr.1, hr.2]
    exact (hgraph₂ s (hsub₂ hs)).2.trans (hinto₂ _ hrI).2

#print axioms LorentzSpacetimeC2.c2_geodesic_into_maxGeo
#print axioms LorentzSpacetimeC2.c2_boundary_null_arc_extend_maxGeo
end SingularityLab.Geometry
