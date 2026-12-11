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

-- Argument-interface control only: eventual exit cannot be replaced by True.
example (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) {ι : Type*} (𝒰 : Ultrafilter ι)
    {c : ι → ℝ → X} {a b t : ι → ℝ} {y : X}
    (hc : ∀ᶠ i in 𝒰, S.IsPWFutureCausalC2 (c i) (a i) (b i) ∧
      a i ≤ t i ∧ t i ≤ b i)
    (hy : Tendsto (fun i => c i (t i)) 𝒰 (𝓝 y)) (hyO : y ∈ OB e p r)
    (hex : True) :
    ∃ (t' : ι → ℝ) (z : X), z ∈ SB e p r ∧
      Tendsto (fun i => c i (t' i)) 𝒰 (𝓝 z) ∧
      (∀ᶠ i in 𝒰, t i < t' i ∧ t' i ≤ b i ∧
        ∀ u ∈ Icc (t i) (t' i), c i u ∈ CB e p r) ∧
      S.CausIn (chartBallSet e (e p) ro) y z ∧ y ≠ z := by
  exact exists_exit_limit hcmp hr 𝒰 hc hy hyO hex
end SingularityLab.Geometry
