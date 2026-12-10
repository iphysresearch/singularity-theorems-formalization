import SingularityLab.Geometry.C2GSegReverse
import SingularityLab.Geometry.C2PastChainLength

/-!
The actual future chain is obtained from the already
constructed incoming chain for the SAME original family read under actual revC2.
Parameter negation, actual reflected geodesics and actual length identities are
proved explicitly. Accumulated bounds are proved, not assumed as chain fields.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology SG40Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

structure C2FutureChain (S : LorentzSpacetimeC2 E X) {ι : Type*}
    (𝒰 : Ultrafilter ι) (c : ι → ℝ → X) (a b : ι → ℝ) (x : X) where
  y : ℕ → X
  t : ℕ → ι → ℝ
  ℓ : ℕ → ℝ
  seg : ∀ j, C2GSeg S (y j) (y (j + 1)) (ℓ j)
  y0 : y 0 = x
  t0 : t 0 = a
  lim : ∀ j, Tendsto (fun n => c n (t j n)) 𝒰 (𝓝 (y j))
  mono : ∀ j, ∀ᶠ n in 𝒰,
    a n ≤ t j n ∧ t j n ≤ t (j + 1) n ∧ t (j + 1) n ≤ b n
  len : ∀ j, ∀ ε > 0, ∀ᶠ n in 𝒰,
    S.properTimeC2 (c n) (t j n) (t (j + 1) n) < ℓ j + ε
  noLim : ¬ ∃ p, Tendsto y atTop (𝓝 p)

variable {S : LorentzSpacetimeC2 E X}

/-- Actual reversal of the constructed incoming chain, retaining the SAME
original family, ultrafilter, lengths and physical vertex sequence. -/
noncomputable def C2PastChain.toFuture {ι : Type*} {𝒰 : Ultrafilter ι}
    {c : ι → ℝ → X} {a b : ι → ℝ} {x : X}
    (ch : C2PastChain (revC2 S) 𝒰 (fun n t => c n (-t))
      (fun n => -b n) (fun n => -a n) x) :
    C2FutureChain S 𝒰 c a b x := by
  refine ⟨ch.y, fun j n => -ch.t j n, ch.ℓ, fun j => (ch.seg j).of_rev,
    ch.y0, ?_, ?_, ?_, ?_, ch.noLim⟩
  · funext n
    rw [congrFun ch.t0 n]
    simp
  · intro j
    exact ch.lim j
  · intro j
    filter_upwards [ch.mono j] with n hn
    constructor
    · linarith [hn.2.2]
    · constructor <;> linarith [hn.1, hn.2.1]
  · intro j ε hε
    filter_upwards [ch.len j ε hε] with n hn
    have heq : (revC2 S).properTimeC2 (fun t => c n (-t))
        (ch.t (j + 1) n) (ch.t j n) =
        S.properTimeC2 (c n) (-ch.t j n) (-ch.t (j + 1) n) := by
      rw [revC2_properTimeC2]
      simpa only [neg_neg] using
        S.properTimeC2_comp_neg (c n) (-ch.t j n) (-ch.t (j + 1) n)
    rw [heq] at hn
    exact hn

/-- Genuine actual future quasi-limit-chain alternatives. Every proof on the
reversed side is applied to an actual reversed original-PW family. -/
theorem c2_futureQuasiLimit_chain {ι : Type*} (𝒰 : Ultrafilter ι)
    (c : ι → ℝ → X) (a b : ι → ℝ)
    (hc : ∀ᶠ n in 𝒰, S.IsPWFutureCausalC2 (c n) (a n) (b n)) {x : X}
    (hx : Tendsto (fun n => c n (a n)) 𝒰 (𝓝 x)) :
    (∃ z, Tendsto (fun n => c n (b n)) 𝒰 (𝓝 z)) ∨
      Nonempty (C2FutureChain S 𝒰 c a b x) := by
  have hrev : ∀ᶠ n in 𝒰, (revC2 S).IsPWFutureCausalC2
      (fun t => c n (-t)) (-b n) (-a n) := hc.mono (fun n hn => hn.reverse_c2)
  have hxrev : Tendsto (fun n => (fun t => c n (-t)) (-a n)) 𝒰 (𝓝 x) := by
    simpa only [neg_neg] using hx
  rcases c2_pastQuasiLimit_chain (S := revC2 S) 𝒰 (fun n t => c n (-t))
      (fun n => -b n) (fun n => -a n) hrev hxrev with hleft | hright
  · obtain ⟨z, hz⟩ := hleft
    exact Or.inl ⟨z, by simpa only [neg_neg] using hz⟩
  · obtain ⟨ch⟩ := hright
    exact Or.inr ⟨ch.toFuture (S := S) (c := c) (a := a) (b := b)⟩

/-- Every finite future-chain block has the proved accumulated actual upper
length bound. The original family may start before the chain's start parameters. -/
theorem C2FutureChain.bound {ι : Type*} {𝒰 : Ultrafilter ι}
    {c : ι → ℝ → X} {a b : ι → ℝ} {x : X}
    (ch : C2FutureChain S 𝒰 c a b x) {a' : ι → ℝ}
    (hc : ∀ᶠ n in 𝒰, S.IsPWFutureCausalC2 (c n) (a' n) (b n))
    (ha : ∀ n, a' n ≤ a n) (k : ℕ) :
    ∀ j, k ≤ j →
      (∀ᶠ n in 𝒰, a n ≤ ch.t k n ∧ ch.t k n ≤ ch.t j n ∧ ch.t j n ≤ b n) ∧
      ∀ ε > 0, ∀ᶠ n in 𝒰,
        S.properTimeC2 (c n) (ch.t k n) (ch.t j n) <
          (∑ l ∈ Finset.Ico k j, ch.ℓ l) + ε := by
  intro j hkj
  induction j, hkj using Nat.le_induction with
  | base =>
    refine ⟨(ch.mono k).mono (fun n h =>
      ⟨h.1, le_rfl, h.2.1.trans h.2.2⟩), fun ε hε => ?_⟩
    exact Filter.Eventually.of_forall (fun n => by simp [properTimeC2, hε])
  | succ j hkj ih =>
    refine ⟨(ih.1.and (ch.mono j)).mono (fun n h =>
      ⟨h.1.1, h.1.2.1.trans h.2.2.1, h.2.2.2⟩), fun ε hε => ?_⟩
    filter_upwards [hc, ih.1, ch.mono j, ih.2 (ε / 2) (half_pos hε),
      ch.len j (ε / 2) (half_pos hε)] with n hcn h1 h2 h3 h4
    rw [properTimeC2_split3 hcn ((ha n).trans h1.1) h1.2.1 h2.2.1 h2.2.2,
      Finset.sum_Ico_succ_top hkj]
    linarith

end LorentzSpacetimeC2
end SingularityLab.Geometry
