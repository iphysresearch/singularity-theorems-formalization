import SingularityLab.Geometry.C2ChainNoLonger
import SingularityLab.Geometry.C2CausalDisconnectionWitness

/-!
Construct both actual incoming/outgoing chains at one
compact-hit limit of ONE genuine near-maximal original-PW family. Endpoint-limit
branches are excluded by the actual escaping endpoints. The final mixed no-longer
assertion is DERIVED, not supplied. This is not yet geodesic alignment or a line.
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

/-- Compact hits of one original PW family give two actual chains with the same
family, hit parameters, ultrafilter and physical anchor. -/
theorem c2_twoSidedChains_of_compact_hit {K : Set X} (hK : IsCompact K)
    {p q : ℕ → X} (hp : Tendsto p atTop (cocompact X))
    (hq : Tendsto q atTop (cocompact X)) {c : ℕ → ℝ → X} {a b : ℕ → ℝ}
    (hc : ∀ n, S.IsPWFutureCausalC2 (c n) (a n) (b n))
    (hca : ∀ n, c n (a n) = p n) (hcb : ∀ n, c n (b n) = q n)
    (hmeet : ∀ n, ∃ t ∈ Icc (a n) (b n), c n t ∈ K) :
    ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop ∧
      ∃ (m : ℕ → ℝ) (x : X), x ∈ K ∧ (∀ n, m n ∈ Icc (a n) (b n)) ∧
        Tendsto (fun n => c n (m n)) 𝒰 (𝓝 x) ∧
        Nonempty (C2PastChain S 𝒰 c a m x) ∧
        Nonempty (C2FutureChain S 𝒰 c m b x) := by
  classical
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  choose m hm hmK using hmeet
  let 𝒰 := Filter.hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hyperfilter_le_cofinite
  obtain ⟨x, hxK, hx⟩ := exists_tendsto_of_eventually_mem 𝒰 hK
    (Filter.Eventually.of_forall hmK)
  have hesc : ∀ {r : ℕ → X}, Tendsto r atTop (cocompact X) →
      ¬ ∃ z, Tendsto r 𝒰 (𝓝 z) := by
    rintro r hr ⟨z, hz⟩
    obtain ⟨Q, hQc, hQ⟩ := exists_compact_mem_nhds z
    obtain ⟨n, h1, h2⟩ := ((hz.eventually_mem hQ).and
      ((hr.eventually hQc.compl_mem_cocompact).filter_mono h𝒰)).exists
    exact h2 h1
  have hmb : ∀ᶠ n in 𝒰, m n < b n := by
    filter_upwards [(hq.eventually hK.compl_mem_cocompact).filter_mono h𝒰] with n hn
    exact lt_of_le_of_ne (hm n).2 (fun h => hn (by
      rw [← hcb n, ← h]
      exact hmK n))
  have ham : ∀ᶠ n in 𝒰, a n < m n := by
    filter_upwards [(hp.eventually hK.compl_mem_cocompact).filter_mono h𝒰] with n hn
    exact lt_of_le_of_ne (hm n).1 (fun h => hn (by
      rw [← hca n, h]
      exact hmK n))
  have hP : Nonempty (C2PastChain S 𝒰 c a m x) := by
    rcases c2_pastQuasiLimit_chain 𝒰 c a m
        (ham.mono (fun n hn => (hc n).restrict le_rfl hn (hm n).2)) hx
        with ⟨z, hz⟩ | h
    · exact (hesc hp ⟨z, hz.congr hca⟩).elim
    · exact h
  have hF : Nonempty (C2FutureChain S 𝒰 c m b x) := by
    rcases c2_futureQuasiLimit_chain 𝒰 c m b
        (hmb.mono (fun n hn => (hc n).restrict (hm n).1 hn le_rfl)) hx
        with ⟨z, hz⟩ | h
    · exact (hesc hq ⟨z, hz.congr hcb⟩).elim
    · exact h
  exact ⟨𝒰, h𝒰, m, x, hxK, hm, hx, hP, hF⟩

/-- Fully instantiate the genuine near-maximal family and compact-hit chains
from the ORIGINAL actual compact causal-disconnection hypothesis. -/
theorem c2_twoSidedNearMaxChains_of_disconnection (hchr : S.C2IsChronological)
    (hsc : S.C2StronglyCausal) {K : Set X} (hK : IsCompact K)
    (hdisc : S.C2CausalDisconnectionBy K) :
    ∃ (C : ℕ → Set X) (c : ℕ → ℝ → X) (a b m : ℕ → ℝ)
      (𝒰 : Ultrafilter ℕ) (x : X),
      (∀ n, IsCompact (C n)) ∧
      (∀ Q, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ C n) ∧
      (∀ n, S.IsPWFutureCausalC2 (c n) (a n) (b n)) ∧
      (∀ n, ∀ t ∈ Icc (a n) (b n), c n t ∈ C n) ∧
      (∀ n ℓ, S.C2CLIn (C n) (c n (a n)) (c n (b n)) ℓ →
        ℓ < S.properTimeC2 (c n) (a n) (b n) + 1 / ((n : ℝ) + 1)) ∧
      (𝒰 : Filter ℕ) ≤ atTop ∧ x ∈ K ∧ (∀ n, m n ∈ Icc (a n) (b n)) ∧
      ∃ (chP : C2PastChain S 𝒰 c a m x) (chF : C2FutureChain S 𝒰 c m b x),
        ∀ i j, ¬ S.C2TL (chP.y i) (chF.y j)
          ((∑ l ∈ Finset.range i, chP.ℓ l) + ∑ l ∈ Finset.range j, chF.ℓ l) := by
  obtain ⟨p, q, hp, hq, hpq, hmeet⟩ := hdisc
  obtain ⟨C, hCc, hC, c, a, b, hc, hca, hcb, hcC, hmax⟩ :=
    exists_c2_nearMax_family hchr hsc hpq
  have hhit : ∀ n, ∃ t ∈ Icc (a n) (b n), c n t ∈ K := by
    intro n
    exact hmeet n (c n) (a n) (b n)
      ⟨((hc n).lt (fun _ _ _ h => h.1)).le, hc n⟩ (hca n) (hcb n)
  obtain ⟨𝒰, h𝒰, m, x, hxK, hm, hx, ⟨chP⟩, ⟨chF⟩⟩ :=
    c2_twoSidedChains_of_compact_hit hK hp hq hc hca hcb hhit
  have hmax' : ∀ n ℓ, S.C2CLIn (C n) (c n (a n)) (c n (b n)) ℓ →
      ℓ < S.properTimeC2 (c n) (a n) (b n) + 1 / ((n : ℝ) + 1) := by
    intro n ℓ hℓ
    exact hmax n ℓ (by simpa only [hca, hcb] using hℓ)
  refine ⟨C, c, a, b, m, 𝒰, x, hCc, hC, hc, hcC, hmax', h𝒰, hxK, hm,
    chP, chF, ?_⟩
  intro i j
  exact c2_no_longer_mixed_vertices hC hc (fun _ => rfl) (fun _ => rfl)
    hcC hmax' h𝒰 hm chP chF i j

end LorentzSpacetimeC2
end SingularityLab.Geometry
