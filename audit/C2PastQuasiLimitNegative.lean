import SingularityLab.Geometry.C2PastQuasiLimit

set_option autoImplicit false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

example {ι : Type*} (𝒰 : Ultrafilter ι) (c : ι → ℝ → X) (a b : ι → ℝ)
    (hc : ∀ᶠ i in 𝒰, S.IsPWFutureCausalC2 (c i) (a i) (b i)) {z : X}
    (hz : Tendsto (fun i => c i (b i)) 𝒰 (𝓝 z)) :
    ∃ x, Tendsto (fun i => c i (a i)) 𝒰 (𝓝 x) ∧ S.C2Caus x z := by
  exact LorentzSpacetimeC2.pastQuasiLimit 𝒰 c a b hc hz
end SingularityLab.Geometry
