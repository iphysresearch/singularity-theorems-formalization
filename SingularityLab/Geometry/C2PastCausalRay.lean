import SingularityLab.Geometry.C2CausalRelations
import SingularityLab.Geometry.C2PastQuasiLimit

/-!
Production module: actual C² past causal rays from backward vertex chains.

Each backward chain link is still an actual future causal connection from
v(n+1) to v(n). Positive affine changes put these connections on
[-(n+1),-n], and Nat.floor(-t) selects the pieces. Every strictly negative
compact suffix is a finite PWC2 curve. NoPastEnd is exactly absence of a
topological limit at -infinity. No spacetime time reversal, maximal-geodesic
predicate or null/boundary generator conclusion is used.

This module is scoped to actual causal rays; it does not assert a geodesic or boundary-generator result.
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

/-- Every strictly negative compact suffix is an actual finite piecewise causal curve. -/
def C2PastCausalRay (S : LorentzSpacetimeC2 E X) (c : ℝ → X) : Prop :=
  ∀ a < 0, S.IsPWFutureCausalC2 c a 0

/-- The curve has no topological past endpoint. -/
def C2NoPastEnd (c : ℝ → X) : Prop :=
  ¬ ∃ p : X, Tendsto c atBot (𝓝 p)

/-- Distinct globally causally related points have an actual future connection
on [-(n+1),-n], using a positive affine reparametrisation of its actual witness. -/
theorem C2Caus.exists_curve_on_past_unit_interval {x y : X}
    (h : S.C2Caus x y) (hne : x ≠ y) (n : ℕ) :
    ∃ σ : ℝ → X, S.IsPWFutureCausalC2 σ (-((n : ℝ) + 1)) (-(n : ℝ)) ∧
      σ (-((n : ℝ) + 1)) = x ∧ σ (-(n : ℝ)) = y := by
  rcases h with heq | ⟨c, a, b, hc, hca, hcb, _⟩
  · exact (hne heq).elim
  · have hab : a < b := hc.lt (fun _ _ _ hσ => hσ.1)
    have hpos : 0 < b - a := sub_pos.mpr hab
    let m : ℝ := a + (b - a) * ((n : ℝ) + 1)
    let σ : ℝ → X := fun t => c ((b - a) * t + m)
    have hσ := hc.comp_affine (l := b - a) (m := m) hpos
    have ha : (a - m) / (b - a) = -((n : ℝ) + 1) := by
      apply (div_eq_iff hpos.ne').2
      dsimp [m]
      ring
    have hb : (b - m) / (b - a) = -(n : ℝ) := by
      apply (div_eq_iff hpos.ne').2
      dsimp [m]
      ring
    rw [ha, hb] at hσ
    have harg_a : (b - a) * (-((n : ℝ) + 1)) + m = a := by dsimp [m]; ring
    have harg_b : (b - a) * (-(n : ℝ)) + m = b := by dsimp [m]; ring
    refine ⟨σ, hσ, ?_, ?_⟩
    · simpa only [σ, harg_a] using hca
    · simpa only [σ, harg_b] using hcb

/-- Infinite concatenation of actual future causal segments on [-(n+1),-n].
At the left endpoint, floor(-t) selects the next segment. The matching
condition supplies equality there without differentiability at the join. -/
theorem c2PastRay_of_pieces (κ : ℕ → ℝ → X)
    (hκ : ∀ n : ℕ, S.IsPWFutureCausalC2 (κ n) (-((n : ℝ) + 1)) (-(n : ℝ)))
    (hmatch : ∀ n : ℕ, κ (n + 1) (-((n : ℝ) + 1)) = κ n (-((n : ℝ) + 1))) :
    (∀ n : ℕ,
      EqOn (fun t => κ ⌊-t⌋₊ t) (κ n) (Icc (-((n : ℝ) + 1)) (-(n : ℝ)))) ∧
      S.C2PastCausalRay (fun t => κ ⌊-t⌋₊ t) := by
  have heq : ∀ n : ℕ,
      EqOn (fun t => κ ⌊-t⌋₊ t) (κ n) (Icc (-((n : ℝ) + 1)) (-(n : ℝ))) := by
    intro n t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]
      have hfl : ⌊-(-((n : ℝ) + 1))⌋₊ = n + 1 := by
        rw [Nat.floor_eq_iff (by rw [neg_neg]; positivity)]
        push_cast
        constructor <;> linarith
      simp only [hfl]
      exact hmatch n
    · have hfl : ⌊-t⌋₊ = n := by
        rw [Nat.floor_eq_iff (by linarith [ht.2])]
        constructor <;> linarith [ht.2]
      simp only [hfl]
  refine ⟨heq, ?_⟩
  have hpiece : ∀ n : ℕ,
      S.IsPWFutureCausalC2 (fun t => κ ⌊-t⌋₊ t) (-((n : ℝ) + 1)) (-(n : ℝ)) := by
    intro n
    exact PWC2.congr (fun {_ _ _} hσ => hσ.1) (hκ n)
      (fun t ht => (heq n ht).symm)
  have hn : ∀ n : ℕ,
      S.IsPWFutureCausalC2 (fun t => κ ⌊-t⌋₊ t) (-((n : ℝ) + 1)) 0 := by
    intro n
    induction n with
    | zero => simpa using hpiece 0
    | succ n ih =>
      have h1 := hpiece (n + 1)
      push_cast at h1 ⊢
      exact PWC2.trans h1 ih
  intro a ha
  obtain ⟨n, hna⟩ := exists_nat_gt (-a)
  exact (hn n).restrict (by linarith) ha le_rfl

/-- Backward actual causal links with distinct neighbours and no vertex limit
give an actual past causal ray with those negative-integer vertices and no
past endpoint. Every finite segment keeps its original future orientation. -/
theorem exists_c2PastCausalRay_of_vertices (v : ℕ → X)
    (hcaus : ∀ n, S.C2Caus (v (n + 1)) (v n))
    (hne : ∀ n, v n ≠ v (n + 1))
    (hno : ¬ ∃ p, Tendsto v atTop (𝓝 p)) :
    ∃ β : ℝ → X, (∀ n : ℕ, β (-(n : ℝ)) = v n) ∧
      S.C2PastCausalRay β ∧ C2NoPastEnd β := by
  classical
  have hpiece : ∀ n : ℕ, ∃ σ : ℝ → X,
      S.IsPWFutureCausalC2 σ (-((n : ℝ) + 1)) (-(n : ℝ)) ∧
      σ (-((n : ℝ) + 1)) = v (n + 1) ∧ σ (-(n : ℝ)) = v n := by
    intro n
    exact (hcaus n).exists_curve_on_past_unit_interval (hne n).symm n
  choose κ hκ hκa hκb using hpiece
  have hmatch : ∀ n : ℕ, κ (n + 1) (-((n : ℝ) + 1)) = κ n (-((n : ℝ) + 1)) := by
    intro n
    have hleft := hκb (n + 1)
    push_cast at hleft
    exact hleft.trans (hκa n).symm
  obtain ⟨_, hray⟩ := c2PastRay_of_pieces κ hκ hmatch
  let β : ℝ → X := fun t => κ ⌊-t⌋₊ t
  have hβnat : ∀ n : ℕ, β (-(n : ℝ)) = v n := by
    intro n
    simpa only [β, neg_neg, Nat.floor_natCast] using hκb n
  refine ⟨β, hβnat, hray, ?_⟩
  rintro ⟨p, hp⟩
  have hnat : Tendsto (fun n : ℕ => β (-(n : ℝ))) atTop (𝓝 p) :=
    hp.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  exact hno ⟨p, hnat.congr hβnat⟩

/-- If the final points of an actual finite causal family converge but its initial
points have no limit, the incoming quasi-limit gives a past causal ray ending at
the final limit. All causal directions remain future-directed. -/
theorem exists_c2PastCausalRay_of_no_initial_limit {ι : Type*} (𝒰 : Ultrafilter ι)
    (c : ι → ℝ → X) (a b : ι → ℝ)
    (hc : ∀ᶠ i in 𝒰, S.IsPWFutureCausalC2 (c i) (a i) (b i)) {z : X}
    (hz : Tendsto (fun i => c i (b i)) 𝒰 (𝓝 z))
    (hnostart : ¬ ∃ x, Tendsto (fun i => c i (a i)) 𝒰 (𝓝 x)) :
    ∃ β : ℝ → X, β 0 = z ∧ S.C2PastCausalRay β ∧ C2NoPastEnd β ∧
      ∀ t ≤ 0, S.C2Caus (β t) z := by
  rcases pastQuasiLimit 𝒰 c a b hc hz with hfinite | hchain
  · obtain ⟨x, hx, _⟩ := hfinite
    exact (hnostart ⟨x, hx⟩).elim
  · obtain ⟨y, t, q, L, r, hy0, ht0, hr, hy, hsegments, hlinks, hyz, hnonlimit⟩ := hchain
    have hcaus : ∀ j, S.C2Caus (y (j + 1)) (y j) := by
      intro j
      rcases (hlinks j).2.2.1 with heq | ⟨d, u, v, hd, hdu, hdv, _⟩
      · exact Or.inl heq
      · exact Or.inr ⟨d, u, v, hd, hdu, hdv, fun _ _ => mem_univ _⟩
    obtain ⟨β, hβnat, hβray, hβend⟩ := exists_c2PastCausalRay_of_vertices y hcaus
      (fun j => (hlinks j).2.2.2) hnonlimit
    have hβ0 : β 0 = z := by simpa using (hβnat 0).trans hy0
    refine ⟨β, hβ0, hβray, hβend, ?_⟩
    intro s hs
    rcases eq_or_lt_of_le hs with heq | hneg
    · subst s
      exact Or.inl hβ0
    · exact Or.inr ⟨β, s, 0, hβray s hneg, rfl, hβ0, fun _ _ => mem_univ _⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
