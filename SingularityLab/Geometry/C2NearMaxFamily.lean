import SingularityLab.Geometry.C2CompactCausalLength
import Mathlib.Topology.Compactness.SigmaCompact

/-! Actual near-maximal family is SELECTED by a real supremum
on compact restrictions of the original PW class. Compact length bounds, actual nonempty
Chron connectors and an auxiliary exhaustion discharge all existence and boundedness inputs.
The following construction is not a limiting length-maximal line. -/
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

theorem exists_c2_nearMax_family (hchr : S.C2IsChronological) (hsc : S.C2StronglyCausal)
    {p q : ℕ → X} (hpq : ∀ n, S.C2Chron (p n) (q n)) :
    ∃ C : ℕ → Set X, (∀ n, IsCompact (C n)) ∧
      (∀ Q, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ C n) ∧
      ∃ (c : ℕ → ℝ → X) (a b : ℕ → ℝ),
        (∀ n, S.IsPWFutureCausalC2 (c n) (a n) (b n)) ∧
        (∀ n, c n (a n) = p n) ∧ (∀ n, c n (b n) = q n) ∧
        (∀ n, ∀ t ∈ Icc (a n) (b n), c n t ∈ C n) ∧
        ∀ n ℓ, S.C2CLIn (C n) (p n) (q n) ℓ →
          ℓ < S.properTimeC2 (c n) (a n) (b n) + 1 / ((n : ℝ) + 1) := by
  classical
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let Ex := CompactExhaustion.choice X
  -- compact sets containing a connecting curve
  have hσ : ∀ n, ∃ N : ℕ, n ≤ N ∧ ∃ ℓ, S.C2CLIn (Ex N) (p n) (q n) ℓ := by
    intro n
    obtain ⟨σ, a, b, hσ, hσa, hσb, _⟩ := hpq n
    obtain ⟨M, hM⟩ := Ex.exists_superset_of_isCompact
      (isCompact_Icc.image_of_continuousOn hσ.continuousOn)
    exact ⟨max n M, le_max_left _ _, _, Or.inr ⟨σ, a, b, pw_timelike_causal hσ, hσa, hσb, fun t ht =>
      Ex.subset (le_max_right _ _) (hM ⟨t, ht, rfl⟩), rfl⟩⟩
  choose N hNn hσN using hσ
  set C : ℕ → Set X := fun n => Ex (N n)
  have hC : ∀ Q, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ C n := by
    intro Q hQ
    obtain ⟨M, hM⟩ := Ex.exists_superset_of_isCompact hQ
    filter_upwards [eventually_ge_atTop M] with n hn
    exact hM.trans (Ex.subset (hn.trans (hNn n)))
  -- nearly maximal curves
  have hnm : ∀ n, ∃ (c : ℝ → X) (a b : ℝ), S.IsPWFutureCausalC2 c a b ∧ c a = p n ∧ c b = q n ∧
      (∀ t ∈ Icc a b, c t ∈ C n) ∧
      ∀ ℓ, S.C2CLIn (C n) (p n) (q n) ℓ → ℓ < S.properTimeC2 c a b + 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨B, hB⟩ := exists_bound_c2CLIn (fun x _ => hsc x) (Ex.isCompact (N n)) (p n) (q n)
    set A := {ℓ | S.C2CLIn (C n) (p n) (q n) ℓ}
    have hAne : A.Nonempty := hσN n
    have hAb : BddAbove A := ⟨B, fun ℓ h => hB ℓ h⟩
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨ℓ, hℓA, hℓ⟩ := exists_lt_of_lt_csSup hAne (show sSup A - 1 / ((n : ℝ) + 1) < sSup A
      by linarith)
    rcases hℓA with ⟨heq, -⟩ | ⟨c, a, b, hc, hca, hcb, hcC, rfl⟩
    · exact (hchr _ (heq ▸ hpq n)).elim
    · exact ⟨c, a, b, hc, hca, hcb, hcC, fun ℓ' hℓ' => by have := le_csSup hAb hℓ'; linarith⟩
  choose c a b hc hca hcb hcC hmax using hnm
  exact ⟨C, (fun n => Ex.isCompact (N n)), hC, c, a, b, hc, hca, hcb, hcC, hmax⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
