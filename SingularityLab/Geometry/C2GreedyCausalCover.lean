import SingularityLab.Geometry.C2UniformChartBall
import SingularityLab.Geometry.C2CausalRelations

/-!
Finite greedy decomposition of ORIGINAL actual PW
causal connectors under a finite actual SC neighbourhood cover. This step is
metric-independent topology plus PW restriction/continuity; it assumes no length
bound, maximizing curve or limit curve. The subsequent actual cover constructor
will discharge every finite neighbourhood hypothesis from actual SC.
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

theorem c2_greedy_chain {R V V' : X → Set X} {F : Finset X}
    (hVo : ∀ i ∈ F, IsOpen (V i)) (hVV' : ∀ i ∈ F, closure (V i) ⊆ V' i)
    (hsc : ∀ i ∈ F, ∀ (c : ℝ → X) (a b : ℝ), S.IsPWFutureCausalC2 c a b → c a ∈ V' i → c b ∈ V' i →
      ∀ t ∈ Icc a b, c t ∈ R i)
    (hV'R : ∀ i ∈ F, V' i ⊆ R i)
    {c : ℝ → X} {a b : ℝ} (hc : S.IsPWFutureCausalC2 c a b) :
    ∀ (n : ℕ) (G : Finset X), G ⊆ F → G.card ≤ n → ∀ a' ∈ Icc a b,
      (∀ t ∈ Icc a' b, c t ∈ ⋃ i ∈ G, V i) →
      ∃ (m : ℕ) (τ : ℕ → ℝ) (ι : ℕ → X), m ≤ G.card ∧ τ 0 = a' ∧ τ m = b ∧
        (∀ j < m, τ j ≤ τ (j + 1)) ∧
        ∀ j < m, ι j ∈ G ∧ c (τ j) ∈ closure (V (ι j)) ∧ c (τ (j + 1)) ∈ closure (V (ι j)) ∧
          ∀ t ∈ Icc (τ j) (τ (j + 1)), c t ∈ R (ι j) := by
  classical
  have hcc := hc.continuousOn
  intro n
  induction n with
  | zero =>
    intro G hGF hG a' ha' hcov
    rcases eq_or_lt_of_le ha'.2 with h | h
    · exact ⟨0, fun _ => b, fun _ => c a, Nat.zero_le _, h.symm, rfl, fun j hj => absurd hj (by omega),
        fun j hj => absurd hj (by omega)⟩
    · have := hcov a' ⟨le_rfl, h.le⟩
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hG)] at this
      simp at this
  | succ n ih =>
    intro G hGF hG a' ha' hcov
    rcases eq_or_lt_of_le ha'.2 with h | hab'
    · exact ⟨0, fun _ => b, fun _ => c a, Nat.zero_le _, h.symm, rfl,
        fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩
    obtain ⟨i, hiG, hi⟩ : ∃ i ∈ G, c a' ∈ V i := by
      have := hcov a' ⟨le_rfl, hab'.le⟩
      simp only [mem_iUnion] at this
      obtain ⟨i, hi, h⟩ := this; exact ⟨i, hi, h⟩
    set A := {t | t ∈ Icc a' b ∧ c t ∈ V i}
    have hAne : A.Nonempty := ⟨a', ⟨le_rfl, hab'.le⟩, hi⟩
    have hAb : BddAbove A := ⟨b, fun t ht => ht.1.2⟩
    set s := sSup A
    have hs₁ : a' ≤ s := le_csSup hAb ⟨⟨le_rfl, hab'.le⟩, hi⟩
    have hs₂ : s ≤ b := csSup_le hAne fun t ht => ht.1.2
    have hsI : s ∈ Icc a b := ⟨ha'.1.trans hs₁, hs₂⟩
    have hcl : c s ∈ closure (V i) := by
      have hsA : s ∈ closure A := csSup_mem_closure hAne hAb
      have hcw : ContinuousWithinAt c A s :=
        (hcc s hsI).mono fun t ht => ⟨ha'.1.trans ht.1.1, ht.1.2⟩
      exact closure_mono (by rintro _ ⟨t, ht, rfl⟩; exact ht.2) (hcw.mem_closure_image hsA)
    have hseg : ∀ t ∈ Icc a' s, c t ∈ R i := by
      rcases eq_or_lt_of_le hs₁ with heq | hlt
      · intro t ht
        have : t = a' := le_antisymm (heq ▸ ht.2) ht.1
        rw [this]; exact hV'R i (hGF hiG) (hVV' i (hGF hiG) (subset_closure hi))
      · exact hsc i (hGF hiG) c a' s (hc.restrict ha'.1 hlt hs₂)
          (hVV' i (hGF hiG) (subset_closure hi)) (hVV' i (hGF hiG) hcl)
    have hafter : ∀ t ∈ Ioc s b, c t ∉ V i := fun t ht hct =>
      absurd (le_csSup hAb ⟨⟨hs₁.trans ht.1.le, ht.2⟩, hct⟩) (not_le.2 ht.1)
    rcases eq_or_lt_of_le hs₂ with hsb | hsb
    · refine ⟨1, fun j => if j = 0 then a' else b, fun _ => i, Finset.one_le_card.2 ⟨i, hiG⟩,
        by simp, by simp, fun j hj => ?_, fun j hj => ?_⟩
      · have : j = 0 := by omega
        subst this; simp [hab'.le]
      · have : j = 0 := by omega
        subst this
        simp only
        exact ⟨hiG, subset_closure hi, hsb ▸ hcl, fun t ht => hseg t (hsb ▸ ht)⟩
    · -- `c s ∉ V i`
      have hcs : c s ∉ V i := by
        intro hcs
        have hcw : ContinuousWithinAt c (Icc a b) s := hcc s hsI
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
          (hcw.preimage_mem_nhdsWithin ((hVo i (hGF hiG)).mem_nhds hcs))
        set t := min b (s + δ / 2)
        have hts : s < t := lt_min hsb (by linarith)
        apply hafter t ⟨hts, min_le_left _ _⟩
        refine hball ⟨?_, ⟨ha'.1.trans (hs₁.trans hts.le), min_le_left _ _⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [min_le_right b (s + δ / 2)]
      have hcov' : ∀ t ∈ Icc s b, c t ∈ ⋃ j ∈ G.erase i, V j := by
        intro t ht
        have hct := hcov t ⟨hs₁.trans ht.1, ht.2⟩
        simp only [mem_iUnion] at hct ⊢
        obtain ⟨j, hj, hjt⟩ := hct
        refine ⟨j, Finset.mem_erase.2 ⟨fun hji => ?_, hj⟩, hjt⟩
        subst hji
        rcases eq_or_lt_of_le ht.1 with h | h
        · subst h; exact hcs hjt
        · exact hafter t ⟨h, ht.2⟩ hjt
      have hcard : (G.erase i).card ≤ n := by
        rw [Finset.card_erase_of_mem hiG]; omega
      obtain ⟨m', τ', ι', hm', hτ0, hτm, hmono, hprop⟩ :=
        ih (G.erase i) ((Finset.erase_subset i G).trans hGF) hcard s hsI hcov'
      refine ⟨m' + 1, fun j => Nat.casesOn (motive := fun _ => ℝ) j a' τ',
        fun j => Nat.casesOn (motive := fun _ => X) j i ι', ?_, rfl, hτm, ?_, ?_⟩
      · have := Finset.card_erase_of_mem hiG (s := G)
        have h1 : 1 ≤ G.card := Finset.one_le_card.2 ⟨i, hiG⟩
        omega
      · intro j hj
        cases j with
        | zero => show a' ≤ τ' 0; rw [hτ0]; exact hs₁
        | succ k => exact hmono k (by omega)
      · intro j hj
        cases j with
        | zero =>
          show i ∈ G ∧ c a' ∈ closure (V i) ∧ c (τ' 0) ∈ closure (V i) ∧
            ∀ t ∈ Icc a' (τ' 0), c t ∈ R i
          rw [hτ0]; exact ⟨hiG, subset_closure hi, hcl, hseg⟩
        | succ k =>
          obtain ⟨h1, h2, h3, h4⟩ := hprop k (by omega)
          exact ⟨(Finset.mem_erase.1 h1).2, h2, h3, h4⟩

/-! ### Proper time along a chain of parameters -/

theorem c2_chain_bounds {τ : ℕ → ℝ} {m : ℕ} (hmono : ∀ j < m, τ j ≤ τ (j + 1)) :
    ∀ j ≤ m, τ 0 ≤ τ j ∧ τ j ≤ τ m := by
  have h1 : ∀ k ≤ m, τ 0 ≤ τ k := by
    intro k hk
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (ih (Nat.le_of_succ_le hk)).trans (hmono k hk)
  have h2 : ∀ j ≤ m, ∀ k ≤ j, τ k ≤ τ j := by
    intro j hj k hkj
    induction j with
    | zero => rw [Nat.le_zero.1 hkj]
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hkj) with h | h
      · exact (ih (Nat.le_of_succ_le hj) (Nat.lt_succ_iff.1 h)).trans (hmono j hj)
      · rw [h]
  exact fun k hk => ⟨h1 k hk, h2 m le_rfl k hk⟩

theorem properTimeC2_chain {c : ℝ → X} {a b : ℝ} (hc : S.IsPWFutureCausalC2 c a b) {τ : ℕ → ℝ} {m : ℕ}
    (hτ0 : τ 0 = a) (hτm : τ m = b) (hmono : ∀ j < m, τ j ≤ τ (j + 1)) :
    S.properTimeC2 c a b = ∑ j ∈ Finset.range m, S.properTimeC2 c (τ j) (τ (j + 1)) := by
  have hb := c2_chain_bounds hmono
  have hint := pw_integrable hc
  unfold properTimeC2
  rw [intervalIntegral.sum_integral_adjacent_intervals fun j hj => hint.mono_set ?_, hτ0, hτm]
  rw [uIcc_of_le (hmono j hj), uIcc_of_le (hc.lt (fun _ _ _ h => h.1)).le]
  exact Icc_subset_Icc (by rw [← hτ0]; exact (hb j hj.le).1)
    (by rw [← hτm]; exact (hb (j + 1) hj).2)


end LorentzSpacetimeC2
end SingularityLab.Geometry
