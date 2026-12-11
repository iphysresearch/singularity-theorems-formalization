import SingularityLab.Geometry.C2PastGeodesicChain
import SingularityLab.Geometry.C2LengthInside

/-!
Genuine accumulation of the already-constructed
per-cell actual proper-time bounds. Arbitrary finite blocks, not merely the
whole prefix, are controlled. No accumulated-length bound is supplied as a
field or hypothesis; exact integral splitting proves it by finite induction.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- Split any ordered subsegment of the actual finite PW integral, including
degenerate subsegments, without asking for a PW witness on a zero interval. -/
theorem properTimeC2_split3 {c : ℝ → X} {a b s t u : ℝ}
    (hc : S.IsPWFutureCausalC2 c a b) (h1 : a ≤ s) (h2 : s ≤ t)
    (h3 : t ≤ u) (h4 : u ≤ b) :
    S.properTimeC2 c s u = S.properTimeC2 c s t + S.properTimeC2 c t u := by
  rcases eq_or_lt_of_le (h2.trans h3) with h | h
  · have hst : s = t := le_antisymm h2 (h ▸ h3)
    subst hst
    rw [← h]
    simp [properTimeC2]
  · exact properTimeC2_split (hc.restrict h1 h h4) ⟨h2, h3⟩

/-- Every finite incoming chain block has the proved actual accumulated
upper-length bound. The original connectors may extend farther into the future
than the incoming family used to construct ch. -/
theorem C2PastChain.bound {ι : Type*} {𝒰 : Ultrafilter ι}
    {c : ι → ℝ → X} {a b : ι → ℝ} {x : X}
    (ch : C2PastChain S 𝒰 c a b x) {b' : ι → ℝ}
    (hc : ∀ᶠ n in 𝒰, S.IsPWFutureCausalC2 (c n) (a n) (b' n))
    (hb : ∀ n, b n ≤ b' n) (k : ℕ) :
    ∀ j, k ≤ j →
      (∀ᶠ n in 𝒰, a n ≤ ch.t j n ∧ ch.t j n ≤ ch.t k n ∧ ch.t k n ≤ b n) ∧
      ∀ ε > 0, ∀ᶠ n in 𝒰,
        S.properTimeC2 (c n) (ch.t j n) (ch.t k n) <
          (∑ l ∈ Finset.Ico k j, ch.ℓ l) + ε := by
  intro j hkj
  induction j, hkj using Nat.le_induction with
  | base =>
    refine ⟨(ch.mono k).mono (fun n h =>
      ⟨h.1.trans h.2.1, le_rfl, h.2.2⟩), fun ε hε => ?_⟩
    exact Filter.Eventually.of_forall (fun n => by simp [properTimeC2, hε])
  | succ j hkj ih =>
    refine ⟨(ih.1.and (ch.mono j)).mono (fun n h =>
      ⟨h.2.1, h.2.2.1.trans h.1.2.1, h.1.2.2⟩), fun ε hε => ?_⟩
    filter_upwards [hc, ih.1, ch.mono j, ih.2 (ε / 2) (half_pos hε),
      ch.len j (ε / 2) (half_pos hε)] with n hcn h1 h2 h3 h4
    rw [properTimeC2_split3 hcn h2.1 h2.2.1 h1.2.1 (h1.2.2.trans (hb n)),
      Finset.sum_Ico_succ_top hkj]
    linarith

end LorentzSpacetimeC2
end SingularityLab.Geometry
