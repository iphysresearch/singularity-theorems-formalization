import SingularityLab.Geometry.C2LengthInside

/-!
Actual timelike length algebra and actual mixed
push-up retaining a strict length threshold. All competitors are ORIGINAL
finite PW curves; no maximality or length-preserving push-up provider is used.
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

theorem IsPWFutureTimelikeC2.concat_c2 {c₁ c₂ : ℝ → X} {a b a' b' : ℝ}
    (hc₁ : S.IsPWFutureTimelikeC2 c₁ a b) (hc₂ : S.IsPWFutureTimelikeC2 c₂ a' b')
    (hj : c₁ b = c₂ a') :
    ∃ c : ℝ → X, S.IsPWFutureTimelikeC2 c a (b + (b' - a')) ∧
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
  have hc : S.IsPWFutureTimelikeC2 c a (b + (b' - a')) :=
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

/-- Proper time of a genuine nondegenerate original timelike PW curve is positive. -/
theorem IsPWFutureTimelikeC2.properTimeC2_pos {c : ℝ → X} {a b : ℝ}
    (h : S.IsPWFutureTimelikeC2 c a b) : 0 < S.properTimeC2 c a b := by
  unfold IsPWFutureTimelikeC2 at h
  induction h with
  | @piece a b σ hσ heq =>
    rw [properTime_congr_piece hσ.1.le heq]
    show 0 < ∫ t in a..b, Real.sqrt (-(S.gA σ (vel σ) (vel σ) t))
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hσ.cc.continuousOn_speed.intervalIntegrable_of_Icc hσ.1.le)
      (fun t ht => ?_) hσ.1
    exact Real.sqrt_pos.2 (neg_pos.2 (hσ.2 t (Ioo_subset_Icc_self ht)).2.2.1)
  | trans h₁ h₂ ih₁ ih₂ =>
    rw [S.pw_properTime_add (pw_timelike_causal h₁) (pw_timelike_causal h₂)]
    linarith

theorem C2TL.chron {x y : X} {ℓ : ℝ} (h : S.C2TL x y ℓ) : S.C2Chron x y := by
  obtain ⟨c, a, b, hc, ha, hb, _⟩ := h
  exact ⟨c, a, b, hc, ha, hb, fun _ _ => mem_univ _⟩

theorem C2TL.mono {x y : X} {ℓ ℓ' : ℝ} (h : S.C2TL x y ℓ) (hle : ℓ' ≤ ℓ) :
    S.C2TL x y ℓ' := by
  obtain ⟨c, a, b, hc, ha, hb, hl⟩ := h
  exact ⟨c, a, b, hc, ha, hb, by linarith⟩

theorem c2TL_of_chron {x y : X} (h : S.C2Chron x y) : S.C2TL x y 0 := by
  obtain ⟨c, a, b, hc, ha, hb, _⟩ := h
  exact ⟨c, a, b, hc, ha, hb, hc.properTimeC2_pos⟩

theorem C2TL.trans {x y z : X} {ℓ₁ ℓ₂ : ℝ} (h₁ : S.C2TL x y ℓ₁) (h₂ : S.C2TL y z ℓ₂) :
    S.C2TL x z (ℓ₁ + ℓ₂) := by
  obtain ⟨c₁, a, b, hc₁, rfl, rfl, hl₁⟩ := h₁
  obtain ⟨c₂, a', b', hc₂, hy, rfl, hl₂⟩ := h₂
  obtain ⟨c, hc, hca, hcb, heq1, heq2⟩ := hc₁.concat_c2 hc₂ hy.symm
  refine ⟨c, a, b + (b' - a'), hc, hca, hcb, ?_⟩
  have hab := hc₁.lt (fun _ _ _ h => h.1)
  have hb' : b < b + (b' - a') := by linarith [hc₂.lt (fun _ _ _ h => h.1)]
  rw [S.pw_properTime_add (pw_timelike_causal (hc.restrict le_rfl hab hb'.le)) (pw_timelike_causal (hc.restrict hab.le hb' le_rfl)),
    properTime_congr_piece hab.le heq1, properTime_congr_piece hb'.le heq2]
  have := S.properTimeC2_comp_affine c₂ one_pos (a' - b) a' b'
  simp only [one_mul, div_one] at this
  rw [show a' - (a' - b) = b by ring, show b' - (a' - b) = b + (b' - a') by ring] at this
  rw [this]; linarith

/-- Actual causal then timelike push-up preserves the strict length threshold. -/
theorem C2Caus.trans_C2TL {x y z : X} {ℓ : ℝ}
    (h₁ : S.C2Caus x y) (h₂ : S.C2TL y z ℓ) : S.C2TL x z ℓ := by
  obtain ⟨κ, a, b, hκ, rfl, rfl, hl⟩ := h₂
  obtain ⟨U, hU, hUc⟩ := exists_c2_start_nbhd_in hκ (sub_pos.2 hl)
    (W := univ) univ_mem
  obtain ⟨y', hy'U, hy'⟩ := S.exists_c2Chron_near_future (κ a) U hU
  obtain ⟨κ', hκ', h1, h2, hl', _⟩ := hUc y' hy'U
  have h3 : S.C2TL x y' 0 := c2TL_of_chron (h₁.trans_chron hy')
  have h4 : S.C2TL y' (κ b) ℓ := ⟨κ', a, b, hκ', h1, h2, by linarith⟩
  simpa only [zero_add] using h3.trans h4

/-- Actual timelike then causal push-up preserves the strict length threshold. -/
theorem C2TL.trans_caus {x y z : X} {ℓ : ℝ}
    (h₁ : S.C2TL x y ℓ) (h₂ : S.C2Caus y z) : S.C2TL x z ℓ := by
  obtain ⟨κ, a, b, hκ, rfl, rfl, hl⟩ := h₁
  obtain ⟨V, hV, hVc⟩ := exists_c2_end_nbhd_in hκ (sub_pos.2 hl)
    (W := univ) univ_mem
  obtain ⟨y', hy'V, hy'⟩ := S.exists_c2Chron_near_past (κ b) V hV
  obtain ⟨κ', hκ', h1, h2, hl', _⟩ := hVc y' hy'V
  have h3 : S.C2TL (κ a) y' ℓ := ⟨κ', a, b, hκ', h1, h2, by linarith⟩
  have h4 : S.C2TL y' z 0 := c2TL_of_chron (hy'.trans_caus h₂)
  simpa only [add_zero] using h3.trans h4

end LorentzSpacetimeC2
end SingularityLab.Geometry
