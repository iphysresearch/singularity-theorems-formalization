import SingularityLab.Geometry.SG30Spec
import SingularityLab.Geometry.C2CausalPW

/-!
# SG-30 §3–§4: actual three-piece joining and one common small parameter in an open set

* `pw3Props`: three actual `C¹` future timelike pieces with equal junction values form an actual
  finite piecewise future timelike curve on the original `[a,b]` (the zero first piece is dropped when
  `a = t₀`; no degenerate `TLPiece` is formed), with the original outer values, closed-piece
  agreement, the additive actual length (adjacent interval integrals of the actual integrable speed)
  and a strictly positive actual length of the nondegenerate middle piece (continuous positive speed).
* `familyStayIn`: actual joint continuity on an open box around `{0} × [a,b]` and compactness of
  `[a,b]` give one common `δ > 0` for the whole segment (tube lemma), not a pointwise `δ(t)`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec
  SG28Spec SG29Spec SG30Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

/-- the actual length of a nondegenerate actual `C¹` future timelike piece is strictly positive. -/
theorem properTimeC2_pos_of_timelike {S : LorentzSpacetimeC2 E X} {σ : ℝ → X} {u v : ℝ}
    (huv : u < v) (h : S.IsFutureTimelikeC1On σ u v) : 0 < S.properTimeC2 σ u v := by
  have hcc : S.CCPiece σ u v := TLPiece.cc ⟨huv, h⟩
  have hcont := hcc.continuousOn_speed
  unfold properTimeC2
  refine intervalIntegral_pos_of_pos_on ?_ ?_ huv
  · exact (hcont.mono (by rw [uIcc_of_le huv.le])).intervalIntegrable
  · intro t ht
    have hneg := (h t (Ioo_subset_Icc_self ht)).2.2.1
    exact Real.sqrt_pos.2 (by linarith)

/-- the actual length is nonnegative on an ordered interval. -/
theorem properTimeC2_nonneg {S : LorentzSpacetimeC2 E X} {σ : ℝ → X} {u v : ℝ} (huv : u ≤ v) :
    0 ≤ S.properTimeC2 σ u v := by
  unfold properTimeC2
  exact intervalIntegral.integral_nonneg huv (fun t _ => Real.sqrt_nonneg _)

/-- §3 **actual three-piece joining on the original interval**. -/
theorem pw3Props (S : LorentzSpacetimeC2 E X) : PW3Props S := by
  intro σ₀ σ₁ σ₂ a t₀ t₁ b hat₀ h01 h1b h0 h1 h2 hj0 hj1
  set c := pw3 σ₀ σ₁ σ₂ t₀ t₁ with hc
  have heq0 : EqOn c σ₀ (Icc a t₀) := fun t ht => by
    show (if t ≤ t₀ then σ₀ t else if t ≤ t₁ then σ₁ t else σ₂ t) = σ₀ t
    rw [if_pos ht.2]
  have heq1 : EqOn c σ₁ (Icc t₀ t₁) := fun t ht => by
    show (if t ≤ t₀ then σ₀ t else if t ≤ t₁ then σ₁ t else σ₂ t) = σ₁ t
    by_cases h : t ≤ t₀
    · have : t = t₀ := le_antisymm h ht.1
      rw [if_pos h, this, hj0]
    · rw [if_neg h, if_pos ht.2]
  have heq2 : EqOn c σ₂ (Icc t₁ b) := fun t ht => by
    show (if t ≤ t₀ then σ₀ t else if t ≤ t₁ then σ₁ t else σ₂ t) = σ₂ t
    have hn0 : ¬ t ≤ t₀ := fun h => by linarith [ht.1]
    rw [if_neg hn0]
    by_cases h : t ≤ t₁
    · have : t = t₁ := le_antisymm h ht.1
      rw [if_pos h, this, hj1]
    · rw [if_neg h]
  have hTL1 : S.TLPiece σ₁ t₀ t₁ := ⟨h01, h1⟩
  have hTL2 : S.TLPiece σ₂ t₁ b := ⟨h1b, h2⟩
  have hP1 : S.IsPWFutureTimelikeC2 c t₀ t₁ := PWC2.piece σ₁ hTL1 heq1
  have hP2 : S.IsPWFutureTimelikeC2 c t₁ b := PWC2.piece σ₂ hTL2 heq2
  have hP12 : S.IsPWFutureTimelikeC2 c t₀ b := PWC2.trans hP1 hP2
  have hPW : S.IsPWFutureTimelikeC2 c a b := by
    rcases eq_or_lt_of_le hat₀ with h | h
    · rw [h]; exact hP12
    · exact PWC2.trans (PWC2.piece σ₀ (show S.TLPiece σ₀ a t₀ from ⟨h, h0⟩) heq0) hP12
  have hca : c a = σ₀ a := heq0 ⟨le_rfl, hat₀⟩
  have hcb : c b = σ₂ b := heq2 ⟨h1b.le, le_rfl⟩
  -- the additive actual length
  have hlen12 : S.properTimeC2 c t₀ b = S.properTimeC2 σ₁ t₀ t₁ + S.properTimeC2 σ₂ t₁ b := by
    rw [pw_properTime_add (pw_timelike_causal hP1) (pw_timelike_causal hP2),
      properTime_congr_piece h01.le heq1, properTime_congr_piece h1b.le heq2]
  have hlen : S.properTimeC2 c a b
      = S.properTimeC2 σ₀ a t₀ + S.properTimeC2 σ₁ t₀ t₁ + S.properTimeC2 σ₂ t₁ b := by
    rcases eq_or_lt_of_le hat₀ with h | h
    · subst h
      have hz : S.properTimeC2 σ₀ a a = 0 := by
        unfold properTimeC2; exact intervalIntegral.integral_same
      rw [hz, zero_add, hlen12]
    · have hP0 : S.IsPWFutureTimelikeC2 c a t₀ :=
        PWC2.piece σ₀ (show S.TLPiece σ₀ a t₀ from ⟨h, h0⟩) heq0
      rw [pw_properTime_add (pw_timelike_causal hP0) (pw_timelike_causal hP12), hlen12,
        properTime_congr_piece h.le heq0]
      ring
  exact ⟨hPW, pw_timelike_causal hPW, hca, hcb, heq0, heq1, heq2, hlen,
    properTimeC2_pos_of_timelike h01 h1, properTimeC2_nonneg hat₀, properTimeC2_nonneg h1b.le⟩

end LorentzSpacetimeC2

/-- §4 **one common small parameter on the compact segment** (tube lemma). -/
theorem familyStayIn : FamilyStayIn X := by
  intro C F η L R a b hC hη hLa hab hbR hF h0
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b, F s t ∈ C := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro t ht
    have hmem : ((0 : ℝ), t) ∈ Ioo (-η) η ×ˢ Ioo L R :=
      ⟨⟨by linarith, hη⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    have hbox : Ioo (-η) η ×ˢ Ioo L R ∈ 𝓝 ((0 : ℝ), t) :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem
    have hcont : ContinuousAt (fun p : ℝ × ℝ => F p.1 p.2) ((0 : ℝ), t) :=
      hF.continuousAt hbox
    exact hcont.preimage_mem_nhds (hC.mem_nhds (h0 t ht))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min ε η, lt_min hε hη, min_le_right _ _, fun s hs t ht => hball ?_ t ht⟩
  rw [Real.dist_eq, sub_zero]
  exact lt_of_lt_of_le hs (min_le_left _ _)

end SingularityLab.Geometry
