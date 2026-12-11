import SingularityLab.Geometry.C2PastChainDevelopment
import SingularityLab.Geometry.C2TwoSidedNearMaxChains

/-!
Both genuine chains develop into the SAME actual
maximal affine G/D with derived anchor alignment. Precise true affine lengths,
coinitial/cofinal parameters and actual mixed no-longer comparisons are proved.
No completeness, domain=R, global-geodesic, alignment or length-maximal provider.
The separate SG30 no-two-sided-maximum consumer is intentionally not repeated.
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

/-- The actual two chains have ONE maximal affine development, with exact lengths
on both sides. Every alignment premise is discharged from the actual near-maximal
family. The original maximal domain is retained throughout. -/
theorem c2_twoSided_maximal_development {C : ℕ → Set X}
    (hC : ∀ Q, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ C n)
    {p q : ℕ → X} {c : ℕ → ℝ → X} {a b : ℕ → ℝ}
    (hc : ∀ n, S.IsPWFutureCausalC2 (c n) (a n) (b n))
    (hca : ∀ n, c n (a n) = p n) (hcb : ∀ n, c n (b n) = q n)
    (hcC : ∀ n, ∀ t ∈ Icc (a n) (b n), c n t ∈ C n)
    (hmax : ∀ n ℓ, S.C2CLIn (C n) (p n) (q n) ℓ →
      ℓ < S.properTimeC2 (c n) (a n) (b n) + 1 / ((n : ℝ) + 1))
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    {m : ℕ → ℝ} (hm : ∀ n, m n ∈ Icc (a n) (b n)) {x : X}
    (chP : C2PastChain S 𝒰 c a m x) (chF : C2FutureChain S 𝒰 c m b x) :
    ∃ (G : ℝ → X) (D : Set ℝ) (sP sF : ℕ → ℝ),
      S.IsMaximalSpacetimeGeodesic G D ∧ (0 : ℝ) ∈ D ∧ G 0 = x ∧
      (∀ t ∈ D, S.C2ConeAt (G t) (vel G t)) ∧
      sP 0 = 0 ∧ sF 0 = 0 ∧ StrictAnti sP ∧ StrictMono sF ∧
      (∀ i, sP i ∈ D ∧ G (sP i) = chP.y i) ∧
      (∀ j, sF j ∈ D ∧ G (sF j) = chF.y j) ∧
      (∀ τ ∈ D, ∃ i, sP i < τ) ∧ (∀ τ ∈ D, ∃ j, τ < sF j) ∧
      (∀ i, S.properTimeC2 G (sP i) 0 = ∑ l ∈ Finset.range i, chP.ℓ l) ∧
      (∀ j, S.properTimeC2 G 0 (sF j) = ∑ l ∈ Finset.range j, chF.ℓ l) ∧
      (∀ i j, S.properTimeC2 G (sP i) (sF j) =
        (∑ l ∈ Finset.range i, chP.ℓ l) + ∑ l ∈ Finset.range j, chF.ℓ l) ∧
      ∀ i j, ¬ S.C2TL (G (sP i)) (G (sF j)) (S.properTimeC2 G (sP i) (sF j)) := by
  obtain ⟨G, D, hG, h0, hGx, hGv, hCD, sF, hF0, hFm, hFj, hcof, hFlen⟩ :=
    C2FutureChain.exists_maximal_development hC hc hca hcb hcC hmax h𝒰 hm chF
  obtain ⟨k, hk, hkv⟩ := c2_anchor_positive_alignment
    hC hc hca hcb hcC hmax h𝒰 hm chP chF
  have hPv : vel (E := E) G 0 = k • vel (chP.seg 0).γ 1 := hGv.trans hkv
  obtain ⟨tP, hP0, hPm, hPj, hcoin, hPlen⟩ :=
    C2PastChain.toGeodesic hC hc hca hcb hcC hmax h𝒰 hm chP
      hG h0 hGx hk hPv
  let sP : ℕ → ℝ := fun i => -tP i
  have hP0' : sP 0 = 0 := by simp only [sP, hP0, neg_zero]
  have hPa : StrictAnti sP := by
    intro i j hij
    exact neg_lt_neg (hPm hij)
  have hPi : ∀ i, sP i ∈ D ∧ G (sP i) = chP.y i := hPj
  have hPlen' : ∀ i, S.properTimeC2 G (sP i) 0 =
      ∑ l ∈ Finset.range i, chP.ℓ l := hPlen
  have hPnonpos : ∀ i, sP i ≤ 0 := by
    intro i
    rw [← hP0']
    exact hPa.antitone (Nat.zero_le i)
  have hFnonneg : ∀ j, 0 ≤ sF j := by
    intro j
    rw [← hF0]
    exact hFm.monotone (Nat.zero_le j)
  have hmixlen : ∀ i j, S.properTimeC2 G (sP i) (sF j) =
      (∑ l ∈ Finset.range i, chP.ℓ l) + ∑ l ∈ Finset.range j, chF.ℓ l := by
    intro i j
    rcases lt_or_eq_of_le ((hPnonpos i).trans (hFnonneg j)) with hlt | heq
    · have hsub : Icc (sP i) (sF j) ⊆ D :=
        hG.1.2.1.Icc_subset (hPi i).1 (hFj j).1
      have hcG : S.IsPWFutureCausalC2 G (sP i) (sF j) :=
        PWC2.piece _ (c2_ccPiece_geodesic hG.1 hlt hsub
          (fun t ht => hCD t (hsub ht))) (fun _ _ => rfl)
      rw [properTimeC2_split hcG ⟨hPnonpos i, hFnonneg j⟩, hPlen', hFlen]
    · have hPi0 : sP i = 0 := by linarith [hPnonpos i, hFnonneg j]
      have hFj0 : sF j = 0 := by linarith [hPnonpos i, hFnonneg j]
      have hLP := hPlen' i
      have hLF := hFlen j
      rw [hPi0] at hLP
      rw [hFj0] at hLF
      simp only [properTimeC2, intervalIntegral.integral_same] at hLP hLF
      rw [hPi0, hFj0, ← hLP, ← hLF]
      simp only [properTimeC2, intervalIntegral.integral_same, zero_add]
  refine ⟨G, D, sP, sF, hG, h0, hGx, hCD, hP0', hF0, hPa, hFm,
    hPi, hFj, hcoin, hcof, hPlen', hFlen, hmixlen, ?_⟩
  intro i j hlong
  have hno := c2_no_longer_mixed_vertices hC hc hca hcb hcC hmax h𝒰 hm chP chF i j
  apply hno
  rw [← (hPi i).2, ← (hFj j).2]
  rw [← hmixlen i j]
  exact hlong

/-- Fully actual two-sided development from the ORIGINAL compact disconnection
hypothesis. This conclusion is ready for the independent SG30 conjugacy consumer:
no selected curve, limit chain, alignment, maximality or completeness input remains. -/
theorem c2_twoSided_vertex_maximum_of_disconnection (hchr : S.C2IsChronological)
    (hsc : S.C2StronglyCausal) {K : Set X} (hK : IsCompact K)
    (hdisc : S.C2CausalDisconnectionBy K) :
    ∃ (G : ℝ → X) (D : Set ℝ) (sP sF : ℕ → ℝ),
      S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.C2ConeAt (G t) (vel G t)) ∧
      sP 0 = 0 ∧ sF 0 = 0 ∧ StrictAnti sP ∧ StrictMono sF ∧
      (∀ i, sP i ∈ D) ∧ (∀ j, sF j ∈ D) ∧
      (∀ τ ∈ D, ∃ i, sP i < τ) ∧ (∀ τ ∈ D, ∃ j, τ < sF j) ∧
      ∀ i j, ¬ S.C2TL (G (sP i)) (G (sF j)) (S.properTimeC2 G (sP i) (sF j)) := by
  obtain ⟨C, c, a, b, m, 𝒰, x, hCc, hC, hc, hcC, hmax, h𝒰, hxK, hm,
    chP, chF, hmix⟩ := c2_twoSidedNearMaxChains_of_disconnection hchr hsc hK hdisc
  obtain ⟨G, D, sP, sF, hG, h0, hGx, hCD, hP0, hF0, hPa, hFm,
    hPi, hFj, hcoin, hcof, hPlen, hFlen, hmixlen, hno⟩ :=
    c2_twoSided_maximal_development hC hc (fun _ => rfl) (fun _ => rfl)
      hcC hmax h𝒰 hm chP chF
  exact ⟨G, D, sP, sF, hG, hCD, hP0, hF0, hPa, hFm,
    (fun i => (hPi i).1), (fun j => (hFj j).1), hcoin, hcof, hno⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
