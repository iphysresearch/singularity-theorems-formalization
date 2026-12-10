import SingularityLab.Geometry.C2EndpointLength

/-!
Actual proper-time competitors inside a set, split/add
algebra and the near-maximal subsegment replacement argument. The near-maximal
family is an explicit mathematical INPUT here; its actual construction from SC
compact length bounds remains a separate obligation. No provider record is added.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology MeasureTheory intervalIntegral SG40Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- Actual connector concatenation retaining both piece readings. -/
theorem IsPWFutureCausalC2.concat_c2 {c₁ c₂ : ℝ → X} {a b a' b' : ℝ}
    (hc₁ : S.IsPWFutureCausalC2 c₁ a b) (hc₂ : S.IsPWFutureCausalC2 c₂ a' b')
    (hj : c₁ b = c₂ a') :
    ∃ c : ℝ → X, S.IsPWFutureCausalC2 c a (b + (b' - a')) ∧
      c a = c₁ a ∧ c (b + (b' - a')) = c₂ b' ∧
      EqOn c c₁ (Icc a b) ∧
      EqOn c (fun t => c₂ (t + (a' - b))) (Icc b (b + (b' - a'))) := by
  have hab := hc₁.lt (fun _ _ _ h => h.1)
  have hab' := hc₂.lt (fun _ _ _ h => h.1)
  have hshift := hc₂.comp_affine (l := 1) (m := a' - b) one_pos
  simp only [one_mul, div_one] at hshift
  rw [show a' - (a' - b) = b by ring,
    show b' - (a' - b) = b + (b' - a') by ring] at hshift
  have hmatch : c₁ b = c₂ (b + (a' - b)) := by simpa using hj
  let c : ℝ → X := fun t => if t ≤ b then c₁ t else c₂ (t + (a' - b))
  have hc : S.IsPWFutureCausalC2 c a (b + (b' - a')) :=
    hc₁.glue_c2 hshift hmatch
  refine ⟨c, hc, ?_, ?_, ?_, ?_⟩
  · simp [c, hab.le]
  · have hB : ¬ b + (b' - a') ≤ b := by linarith
    have harg : b + (b' - a') + (a' - b) = b' := by ring
    simp [c, hB, harg]
  · intro t ht
    simp [c, ht.2]
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      simp [c, hmatch]
    · simp [c, not_le.2 h]

/-- The exact integral can be split at every closed-interval point, even at endpoints. -/
theorem properTimeC2_split {c : ℝ → X} {a b s : ℝ}
    (hc : S.IsPWFutureCausalC2 c a b) (hs : s ∈ Icc a b) :
    S.properTimeC2 c a b = S.properTimeC2 c a s + S.properTimeC2 c s b := by
  have hint := pw_integrable hc
  unfold properTimeC2
  rw [intervalIntegral.integral_add_adjacent_intervals]
  · exact hint.mono_set (by
      rw [uIcc_of_le hs.1, uIcc_of_le (hc.lt (fun _ _ _ h => h.1)).le]
      exact Icc_subset_Icc le_rfl hs.2)
  · exact hint.mono_set (by
      rw [uIcc_of_le hs.2, uIcc_of_le (hc.lt (fun _ _ _ h => h.1)).le]
      exact Icc_subset_Icc hs.1 le_rfl)

/-- Transparent actual causal competitor with prescribed proper time inside C. -/
def C2CLIn (C : Set X) (x y : X) (ℓ : ℝ) : Prop :=
  (x = y ∧ ℓ = 0) ∨ ∃ (c : ℝ → X) (a b : ℝ),
    S.IsPWFutureCausalC2 c a b ∧ c a = x ∧ c b = y ∧
      (∀ t ∈ Icc a b, c t ∈ C) ∧ S.properTimeC2 c a b = ℓ

/-- Transparent actual timelike competitor longer than ℓ. -/
def C2TL (x y : X) (ℓ : ℝ) : Prop :=
  ∃ (c : ℝ → X) (a b : ℝ), S.IsPWFutureTimelikeC2 c a b ∧
    c a = x ∧ c b = y ∧ ℓ < S.properTimeC2 c a b

theorem C2CLIn.trans {C : Set X} {x y z : X} {ℓ₁ ℓ₂ : ℝ} (h₁ : S.C2CLIn C x y ℓ₁)
    (h₂ : S.C2CLIn C y z ℓ₂) : S.C2CLIn C x z (ℓ₁ + ℓ₂) := by
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨c₁, a, b, hc₁, rfl, rfl, hC₁, rfl⟩
  · simpa using h₂
  rcases h₂ with ⟨rfl, rfl⟩ | ⟨c₂, a', b', hc₂, hy, rfl, hC₂, rfl⟩
  · rw [add_zero]; exact Or.inr ⟨c₁, a, b, hc₁, rfl, rfl, hC₁, rfl⟩
  obtain ⟨c, hc, hca, hcb, heq1, heq2⟩ := hc₁.concat_c2 hc₂ hy.symm
  have hab := hc₁.lt (fun _ _ _ h => h.1)
  have hb' : b < b + (b' - a') := by linarith [hc₂.lt (fun _ _ _ h => h.1)]
  refine Or.inr ⟨c, a, b + (b' - a'), hc, hca, hcb, fun t ht => ?_, ?_⟩
  · by_cases htb : t ≤ b
    · rw [heq1 ⟨ht.1, htb⟩]; exact hC₁ t ⟨ht.1, htb⟩
    · push Not at htb
      rw [heq2 ⟨htb.le, ht.2⟩]
      exact hC₂ _ ⟨by linarith, by linarith [ht.2]⟩
  · rw [S.pw_properTime_add (hc.restrict le_rfl hab hb'.le) (hc.restrict hab.le hb' le_rfl),
      S.properTime_congr_piece hab.le heq1]
    congr 1
    rw [S.properTime_congr_piece hb'.le heq2]
    have := S.properTimeC2_comp_affine c₂ one_pos (a' - b) a' b'
    simp only [one_mul, div_one] at this
    rw [show a' - (a' - b) = b by ring, show b' - (a' - b) = b + (b' - a') by ring] at this
    exact this

theorem c2_clIn_restrict {C : Set X} {c : ℝ → X} {a b s t : ℝ} (hc : S.IsPWFutureCausalC2 c a b)
    (hC : ∀ u ∈ Icc a b, c u ∈ C) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    S.C2CLIn C (c s) (c t) (S.properTimeC2 c s t) := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · left; simp [properTimeC2]
  · exact Or.inr ⟨c, s, t, hc.restrict has hlt htb, rfl, rfl,
      fun u hu => hC u ⟨has.trans hu.1, hu.2.trans htb⟩, rfl⟩

theorem C2CLIn.nonneg {C : Set X} {x y : X} {ℓ : ℝ} (h : S.C2CLIn C x y ℓ) : 0 ≤ ℓ := by
  rcases h with ⟨-, rfl⟩ | ⟨c, a, b, hc, -, -, -, rfl⟩
  · exact le_rfl
  · exact S.properTimeC2_nonneg_of_le _ (hc.lt (fun _ _ _ h => h.1)).le

theorem properTimeC2_add3 {c : ℝ → X} {a b s t : ℝ} (hc : S.IsPWFutureCausalC2 c a b) (h1 : a ≤ s)
    (h2 : s ≤ t) (h3 : t ≤ b) :
    S.properTimeC2 c a b = S.properTimeC2 c a s + S.properTimeC2 c s t + S.properTimeC2 c t b := by
  rw [properTimeC2_split hc ⟨h1, h2.trans h3⟩]
  rcases eq_or_lt_of_le (h2.trans h3) with h | h
  · have hst : s = t := le_antisymm h2 (h ▸ h3)
    subst hst; rw [h]; simp [properTimeC2]
  · rw [add_assoc, properTimeC2_split (hc.restrict h1 h le_rfl) ⟨h2, h3⟩]

theorem c2_not_TL_of_nearMax {C : ℕ → Set X} (hC : ∀ Q, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ C n)
    {p q : ℕ → X} {c : ℕ → ℝ → X} {a b : ℕ → ℝ} (hc : ∀ n, S.IsPWFutureCausalC2 (c n) (a n) (b n))
    (hca : ∀ n, c n (a n) = p n) (hcb : ∀ n, c n (b n) = q n)
    (hcC : ∀ n, ∀ t ∈ Icc (a n) (b n), c n t ∈ C n)
    (hmax : ∀ n ℓ, S.C2CLIn (C n) (p n) (q n) ℓ →
      ℓ < S.properTimeC2 (c n) (a n) (b n) + 1 / ((n : ℝ) + 1))
    (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {u v : X} {T₁ T₂ : ℕ → ℝ} {ℓ : ℝ}
    (hT : ∀ᶠ n in 𝒰, a n ≤ T₁ n ∧ T₁ n ≤ T₂ n ∧ T₂ n ≤ b n)
    (hu : Tendsto (fun n => c n (T₁ n)) 𝒰 (𝓝 u)) (hv : Tendsto (fun n => c n (T₂ n)) 𝒰 (𝓝 v))
    (hlen : ∀ ε > 0, ∀ᶠ n in 𝒰, S.properTimeC2 (c n) (T₁ n) (T₂ n) < ℓ + ε) :
    ¬ S.C2TL u v ℓ := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  rintro ⟨κ, α, β, hκ, hκα, hκβ, hlt⟩
  set η := (S.properTimeC2 κ α β - ℓ) / 4
  have hη : 0 < η := by simp only [η]; linarith
  obtain ⟨W₁, hW₁c, hW₁⟩ := exists_compact_mem_nhds (κ α)
  obtain ⟨W₂, hW₂c, hW₂⟩ := exists_compact_mem_nhds (κ β)
  obtain ⟨U, hU, V, hV, hUV⟩ := c2_chron_open_len_in hκ hη hW₁ hW₂
  set Q := κ '' Icc α β ∪ W₁ ∪ W₂
  have hQ : IsCompact Q :=
    ((isCompact_Icc.image_of_continuousOn hκ.continuousOn).union hW₁c).union hW₂c
  have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < η :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hη)
  have hU' : U ∈ 𝓝 u := by rw [← hκα]; exact hU
  have hV' : V ∈ 𝓝 v := by rw [← hκβ]; exact hV
  obtain ⟨n, hTn, hun, hvn, hlenn, hQn, hsn⟩ := (hT.and ((hu.eventually_mem hU').and
    ((hv.eventually_mem hV').and ((hlen η hη).and
      (((hC Q hQ).and hsmall).filter_mono h𝒰))))).exists
  obtain ⟨κ', a', b', hκ', hκ'a, hκ'b, hκ'L, hκ'i⟩ := hUV _ hun _ hvn
  obtain ⟨h1, h2, h3⟩ := hTn
  have hc1 := c2_clIn_restrict (hc n) (hcC n) le_rfl h1 (h2.trans h3)
  have hc3 := c2_clIn_restrict (hc n) (hcC n) (h1.trans h2) h3 le_rfl
  have hc2 : S.C2CLIn (C n) (c n (T₁ n)) (c n (T₂ n)) (S.properTimeC2 κ' a' b') :=
    Or.inr ⟨κ', a', b', pw_timelike_causal hκ', hκ'a, hκ'b, fun t ht => hQn (hκ'i t ht), rfl⟩
  have hall := (hc1.trans hc2).trans hc3
  rw [hca, hcb] at hall
  have hlt' := hmax n _ hall
  have hsplit := properTimeC2_add3 (hc n) h1 h2 h3
  have hηdef : 4 * η = S.properTimeC2 κ α β - ℓ := by simp only [η]; ring
  linarith


end LorentzSpacetimeC2
end SingularityLab.Geometry
