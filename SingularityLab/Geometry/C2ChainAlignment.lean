import SingularityLab.Geometry.C2ChainNoLonger
import SingularityLab.Geometry.C2CornerTimelike

/-!
Positive affine alignment is derived from genuine
actual corner improvement and actual all-vertex no-longer comparisons, including
the common past/future anchor. No alignment, global line or maximality provider.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}
variable {C : ℕ → Set X}
  (hC : ∀ Q, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ C n)
  {p q : ℕ → X} {c : ℕ → ℝ → X} {a b : ℕ → ℝ}
  (hc : ∀ n, S.IsPWFutureCausalC2 (c n) (a n) (b n))
  (hca : ∀ n, c n (a n) = p n) (hcb : ∀ n, c n (b n) = q n)
  (hcC : ∀ n, ∀ t ∈ Icc (a n) (b n), c n t ∈ C n)
  (hmax : ∀ n ℓ, S.C2CLIn (C n) (p n) (q n) ℓ →
    ℓ < S.properTimeC2 (c n) (a n) (b n) + 1 / ((n : ℝ) + 1))
  {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
  {m : ℕ → ℝ} (hm : ∀ n, m n ∈ Icc (a n) (b n)) {x : X}

include hC hc hca hcb hcC hmax h𝒰 hm

/-- Every adjacent pair of actual future geodesic segments has positively
proportional velocities at its physical common junction. -/
theorem C2FutureChain.positive_alignment (ch : C2FutureChain S 𝒰 c m b x) (j : ℕ) :
    ∃ k : ℝ, 0 < k ∧ vel (E := E) (ch.seg (j + 1)).γ 0 =
      k • vel (ch.seg j).γ 1 := by
  by_contra hno
  push Not at hno
  have hcorner := c2_corner_TL (ch.seg j) (ch.seg (j + 1)) (fun k hk => hno k hk)
  apply C2FutureChain.not_TL_vertices hC hc hca hcb hcC hmax h𝒰 hm ch j (j + 2) (by omega)
  rw [show j + 2 = j + 1 + 1 by ring,
    Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top le_rfl,
    Finset.Ico_self, Finset.sum_empty, zero_add]
  exact hcorner

/-- Past segments are kept in their ORIGINAL future orientation. The later
segment starts at the physical endpoint of the preceding earlier segment. -/
theorem C2PastChain.positive_alignment (ch : C2PastChain S 𝒰 c a m x) (j : ℕ) :
    ∃ k : ℝ, 0 < k ∧ vel (E := E) (ch.seg j).γ 0 =
      k • vel (ch.seg (j + 1)).γ 1 := by
  by_contra hno
  push Not at hno
  have hcorner := c2_corner_TL (ch.seg (j + 1)) (ch.seg j) (fun k hk => hno k hk)
  apply C2PastChain.not_TL_vertices hC hc hca hcb hcC hmax h𝒰 hm ch j (j + 2) (by omega)
  rw [show j + 2 = j + 1 + 1 by ring,
    Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top le_rfl,
    Finset.Ico_self, Finset.sum_empty, zero_add]
  simpa only [add_comm] using hcorner

/-- The actual incoming and outgoing first segments have a positive affine
alignment at the SAME physical compact-hit limit point. -/
theorem c2_anchor_positive_alignment
    (chP : C2PastChain S 𝒰 c a m x) (chF : C2FutureChain S 𝒰 c m b x) :
    ∃ k : ℝ, 0 < k ∧ vel (E := E) (chF.seg 0).γ 0 =
      k • vel (chP.seg 0).γ 1 := by
  by_contra hno
  push Not at hno
  have hcorner := c2_corner_TL' (chP.seg 0) (chF.seg 0)
    (chP.y0.trans chF.y0.symm) (fun k hk => hno k hk)
  apply c2_no_longer_mixed_vertices hC hc hca hcb hcC hmax h𝒰 hm chP chF 1 1
  simpa using hcorner

end LorentzSpacetimeC2
end SingularityLab.Geometry
