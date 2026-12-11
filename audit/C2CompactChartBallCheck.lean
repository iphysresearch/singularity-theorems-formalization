import SingularityLab.Geometry.C2CompactChartBall

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG27Spec C2ChartBall
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E}
  {he : e ∈ atlas E X} {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}

-- A genuine compact neighbourhood in any prescribed neighbourhood, with a closed actual relation.
example (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {U : Set X} (hU : U ∈ 𝓝 p) :
    ∃ r > 0, r < ri ∧ IsCompact (CB e p r) ∧ CB e p r ⊆ U ∧
      OB e p r ∈ 𝓝 p ∧ IsClosed {q : X × X |
        q.1 ∈ CB e p r ∧ q.2 ∈ CB e p r ∧
        S.CausIn (chartBallSet e (e p) ro) q.1 q.2} := by
  obtain ⟨r, hr, hri, hsub⟩ := exists_CB_subset_nhds hcmp hU
  exact ⟨r, hr, hri, isCompact_CB hcmp hri, hsub, OB_mem_nhds hcmp hr,
    isClosed_causIn_CB hcmp hri⟩

-- The exit consumer yields an actual nontrivial curve; an equality witness cannot suffice.
example (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) {ι : Type*} (𝒰 : Ultrafilter ι)
    {c : ι → ℝ → X} {a b t : ι → ℝ} {y : X}
    (hc : ∀ᶠ i in 𝒰, S.IsPWFutureCausalC2 (c i) (a i) (b i) ∧
      a i ≤ t i ∧ t i ≤ b i)
    (hy : Tendsto (fun i => c i (t i)) 𝒰 (𝓝 y)) (hyO : y ∈ OB e p r)
    (hex : ∀ᶠ i in 𝒰, ∃ s ∈ Icc (t i) (b i), c i s ∉ OB e p r) :
    ∃ z ∈ SB e p r, y ≠ z ∧ ∃ (q : ℝ → X) (u v : ℝ),
      S.IsPWFutureCausalC2 q u v ∧ q u = y ∧ q v = z ∧
      ∀ s ∈ Icc u v, q s ∈ chartBallSet e (e p) ro := by
  obtain ⟨t', z, hz, _, _, hrel, hne⟩ := exists_exit_limit hcmp hr 𝒰 hc hy hyO hex
  rcases hrel with heq | hconn
  · exact (hne heq).elim
  · exact ⟨z, hz, hne, hconn⟩

#print axioms C2ChartBall.isCompact_CB
#print axioms C2ChartBall.isCompact_SB
#print axioms C2ChartBall.exists_CB_subset_nhds
#print axioms C2ChartBall.first_exit
#print axioms C2ChartBall.last_entry
#print axioms C2ChartBall.isClosed_causIn_CB
#print axioms C2ChartBall.causIn_of_segment_tendsto
#print axioms C2ChartBall.exists_exit_limit
end SingularityLab.Geometry
