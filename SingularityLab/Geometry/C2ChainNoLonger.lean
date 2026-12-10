import SingularityLab.Geometry.C2FutureGeodesicChain
import SingularityLab.Geometry.C2NearMaxFamily

/-!
Derived no-longer-timelike-competitor assertions for
ALL same-side and mixed vertices of two actual chains of the SAME original
near-maximal family, ultrafilter and hit parameters. All accumulated length
bounds are proved by the previous actual finite-chain induction.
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

/-- Arbitrary future vertex pairs, with the true accumulated actual segment lengths. -/
theorem C2FutureChain.not_TL_vertices (ch : C2FutureChain S 𝒰 c m b x)
    (k j : ℕ) (hkj : k ≤ j) :
    ¬ S.C2TL (ch.y k) (ch.y j) (∑ l ∈ Finset.Ico k j, ch.ℓ l) := by
  obtain ⟨hT, hlen⟩ := ch.bound (Filter.Eventually.of_forall hc)
    (fun n => (hm n).1) k j hkj
  exact c2_not_TL_of_nearMax hC hc hca hcb hcC hmax 𝒰 h𝒰
    (hT.mono (fun n hn => ⟨(hm n).1.trans hn.1, hn.2.1, hn.2.2⟩))
    (ch.lim k) (ch.lim j) hlen

/-- Arbitrary past vertex pairs, with their original future order retained. -/
theorem C2PastChain.not_TL_vertices (ch : C2PastChain S 𝒰 c a m x)
    (k j : ℕ) (hkj : k ≤ j) :
    ¬ S.C2TL (ch.y j) (ch.y k) (∑ l ∈ Finset.Ico k j, ch.ℓ l) := by
  obtain ⟨hT, hlen⟩ := ch.bound (Filter.Eventually.of_forall hc)
    (fun n => (hm n).2) k j hkj
  exact c2_not_TL_of_nearMax hC hc hca hcb hcC hmax 𝒰 h𝒰
    (hT.mono (fun n hn => ⟨hn.1, hn.2.1, hn.2.2.trans (hm n).2⟩))
    (ch.lim j) (ch.lim k) hlen

/-- Every mixed past/future vertex pair admits no timelike connector longer
than the sum of the ACTUAL past and future accumulated chain lengths. -/
theorem c2_no_longer_mixed_vertices
    (chP : C2PastChain S 𝒰 c a m x) (chF : C2FutureChain S 𝒰 c m b x)
    (i j : ℕ) :
    ¬ S.C2TL (chP.y i) (chF.y j)
      ((∑ l ∈ Finset.range i, chP.ℓ l) + ∑ l ∈ Finset.range j, chF.ℓ l) := by
  obtain ⟨hTP, hlenP⟩ := chP.bound (Filter.Eventually.of_forall hc)
    (fun n => (hm n).2) 0 i (Nat.zero_le i)
  obtain ⟨hTF, hlenF⟩ := chF.bound (Filter.Eventually.of_forall hc)
    (fun n => (hm n).1) 0 j (Nat.zero_le j)
  have htP0 : ∀ n, chP.t 0 n = m n := fun n => congrFun chP.t0 n
  have htF0 : ∀ n, chF.t 0 n = m n := fun n => congrFun chF.t0 n
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
  refine c2_not_TL_of_nearMax hC hc hca hcb hcC hmax 𝒰 h𝒰
    (T₁ := chP.t i) (T₂ := chF.t j) ?_ (chP.lim i) (chF.lim j) ?_
  · filter_upwards [hTP, hTF] with n h1 h2
    rw [htP0] at h1
    rw [htF0] at h2
    exact ⟨h1.1, h1.2.1.trans h2.2.1, h2.2.2⟩
  · intro ε hε
    filter_upwards [hTP, hTF, hlenP (ε / 2) (half_pos hε),
      hlenF (ε / 2) (half_pos hε)] with n h1 h2 h3 h4
    rw [htP0] at h1 h3
    rw [htF0] at h2 h4
    have hsP := properTimeC2_add3 (hc n) h1.1 h1.2.1 (h2.2.1.trans h2.2.2)
    have hsM := properTimeC2_split (hc n)
      ⟨h1.1.trans h1.2.1, h2.2.1.trans h2.2.2⟩
    have hsF := properTimeC2_add3 (hc n) (h1.1.trans h1.2.1) h2.2.1 h2.2.2
    have hsAll := properTimeC2_add3 (hc n) h1.1 (h1.2.1.trans h2.2.1) h2.2.2
    linarith

end LorentzSpacetimeC2
end SingularityLab.Geometry
