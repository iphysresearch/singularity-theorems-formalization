import SingularityLab.Geometry.C2BoundaryLocalNull

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

-- Construct the original ray and its local comparison intervals internally,
-- then consume its final actual null-geodesic arc in the actual frontier.
example {A : Set X} (hA : IsClosed A) {z : X}
    (hz : z ∈ closure (S.C2JFut A)) (hzJ : z ∉ S.C2JFut A) :
    ∃ (κ : ℝ) (γ : ℝ → X), 0 < κ ∧ γ 1 = z ∧
      S.IsSpacetimeGeodesic γ (Ioo (-κ) (1 + κ)) ∧ S.CCPiece γ 0 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, S.gA γ (vel γ) (vel γ) s = 0) ∧
      γ '' Icc (0 : ℝ) 1 ⊆ frontier (S.C2IFut A) := by
  obtain ⟨c, hc0, hray, hno, hfront, hlocal⟩ :=
    LorentzSpacetimeC2.exists_c2PastBoundaryNullArcs hA hz hzJ
  obtain ⟨u, v, hu0, h0v, hv0, hstrict, harc⟩ := hlocal 0 le_rfl
  obtain ⟨κ, γ, θ, hκ, huv, hcont, hmono, hθu, hθv, hgraph, himage, hgeo, hcc,
    hnull, hinside⟩ := harc
  have hv : v = 0 := le_antisymm hv0 h0v
  have hγ1 : γ 1 = z := by
    have h := (hgraph v ⟨huv.le, le_rfl⟩).2
    rw [hθv, hv, hc0] at h
    exact h.symm
  exact ⟨κ, γ, hκ, hγ1, hgeo, hcc, hnull, hinside⟩

#print axioms LorentzSpacetimeC2.C2BoundaryNullArc
#print axioms LorentzSpacetimeC2.c2_boundary_local_null_arc
#print axioms LorentzSpacetimeC2.c2_past_boundary_local_null_arcs
#print axioms LorentzSpacetimeC2.exists_c2PastBoundaryNullArcs
end SingularityLab.Geometry
