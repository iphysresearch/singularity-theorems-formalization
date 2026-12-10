import SingularityLab.Geometry.C2TimeReverse
import SingularityLab.Geometry.C2PastTimelikeExistence

/-!
First actual finite-PW length engine for the two-sided
near-maximal causal-line proof. It supplies literal piece selection/glue, actual
nonnegative proper time, short-tail length decay, time-reversal length and actual
joint phase-cone openness. No maximizing/limit/semicontinuity provider is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology MeasureTheory intervalIntegral SG40Spec

namespace PWC2
variable {Y : Type*} {Q : (ℝ → Y) → ℝ → ℝ → Prop}

/-- Literal finite-PW piece selection, including endpoints. -/
theorem exists_piece_c2 {c : ℝ → Y} {a b : ℝ}
    (hQ : ∀ σ a b, Q σ a b → a < b) (h : PWC2 Q c a b) :
    ∀ t ∈ Icc a b, ∃ σ a' b', Q σ a' b' ∧ EqOn c σ (Icc a' b') ∧
      t ∈ Icc a' b' ∧ Icc a' b' ⊆ Icc a b := by
  induction h with
  | piece σ hσ heq => exact fun t ht => ⟨σ, _, _, hσ, heq, ht, subset_rfl⟩
  | @trans a b d h₁ h₂ ih₁ ih₂ =>
    intro t ht
    rcases le_or_gt t b with htb | hbt
    · obtain ⟨σ, a', b', hσ, heq, hm, hsub⟩ := ih₁ t ⟨ht.1, htb⟩
      exact ⟨σ, a', b', hσ, heq, hm,
        hsub.trans (Icc_subset_Icc le_rfl (h₂.lt hQ).le)⟩
    · obtain ⟨σ, a', b', hσ, heq, hm, hsub⟩ := ih₂ t ⟨hbt.le, ht.2⟩
      exact ⟨σ, a', b', hσ, heq, hm,
        hsub.trans (Icc_subset_Icc (h₁.lt hQ).le le_rfl)⟩

/-- Actual shared-parameter concatenation: no derivative at the join is needed. -/
theorem glue_c2 {c₁ c₂ : ℝ → Y} {a b d : ℝ}
    (hQ : ∀ σ a b, Q σ a b → a < b)
    (h₁ : PWC2 Q c₁ a b) (h₂ : PWC2 Q c₂ b d) (hb : c₁ b = c₂ b) :
    PWC2 Q (fun t => if t ≤ b then c₁ t else c₂ t) a d := by
  apply PWC2.trans
  · exact PWC2.congr (fun {_ _ _} h => hQ _ _ _ h) h₁
      (fun t ht => by simp [ht.2])
  · apply PWC2.congr (fun {_ _ _} h => hQ _ _ _ h) h₂
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      simp [hb]
    · simp [not_le.2 h]
end PWC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

theorem IsPWFutureCausalC2.glue_c2 {c₁ c₂ : ℝ → X} {a b d : ℝ}
    (h₁ : S.IsPWFutureCausalC2 c₁ a b) (h₂ : S.IsPWFutureCausalC2 c₂ b d)
    (hb : c₁ b = c₂ b) :
    S.IsPWFutureCausalC2 (fun t => if t ≤ b then c₁ t else c₂ t) a d :=
  PWC2.glue_c2 (fun _ _ _ h => h.1) h₁ h₂ hb

theorem IsPWFutureTimelikeC2.glue_c2 {c₁ c₂ : ℝ → X} {a b d : ℝ}
    (h₁ : S.IsPWFutureTimelikeC2 c₁ a b) (h₂ : S.IsPWFutureTimelikeC2 c₂ b d)
    (hb : c₁ b = c₂ b) :
    S.IsPWFutureTimelikeC2 (fun t => if t ≤ b then c₁ t else c₂ t) a d :=
  PWC2.glue_c2 (fun _ _ _ h => h.1) h₁ h₂ hb

/-- The sqrt integrand is nonnegative even when integrability is not given. -/
theorem properTimeC2_nonneg_of_le (S : LorentzSpacetimeC2 E X) (c : ℝ → X)
    {a b : ℝ} (hab : a ≤ b) : 0 ≤ S.properTimeC2 c a b := by
  unfold properTimeC2
  exact intervalIntegral.integral_nonneg hab (fun _ _ => Real.sqrt_nonneg _)

/-- A tail inside one actual C¹ piece has proper time tending to zero. -/
theorem CCPiece.tendsto_properTimeC2_left {σ : ℝ → X} {a b : ℝ}
    (hσ : S.CCPiece σ a b) :
    Tendsto (fun t => S.properTimeC2 σ t b) (𝓝[<] b) (𝓝 0) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (CCPiece.continuousOn_speed hσ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM b ⟨hσ.1.le, le_rfl⟩)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min (b - a) (ε / (M + 1)),
    lt_min (sub_pos.mpr hσ.1) (by positivity), fun t ht htb => ?_⟩
  rw [Real.dist_eq] at htb
  rw [Real.dist_eq, sub_zero]
  have htb' : b - t < min (b - a) (ε / (M + 1)) := by
    rw [abs_sub_comm, abs_of_pos (by linarith [show t < b from ht])] at htb
    exact htb
  have hat : a ≤ t := by linarith [min_le_left (b - a) (ε / (M + 1))]
  have hbound : ‖S.properTimeC2 σ t b‖ ≤ M * |b - t| := by
    unfold properTimeC2
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs => ?_)
    rw [uIoc_of_le (le_of_lt ht)] at hs
    exact hM s ⟨hat.trans hs.1.le, hs.2⟩
  rw [Real.norm_eq_abs] at hbound
  calc |S.properTimeC2 σ t b| ≤ M * |b - t| := hbound
    _ = M * (b - t) := by rw [abs_of_pos (by linarith [show t < b from ht])]
    _ ≤ M * (ε / (M + 1)) := by
      gcongr
      exact htb'.le.trans (min_le_right _ _)
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith

/-- Reversing a parameter changes velocity by a sign, hence preserves proper time. -/
theorem properTimeC2_comp_neg (S : LorentzSpacetimeC2 E X) (c : ℝ → X) (a b : ℝ) :
    S.properTimeC2 (fun t => c (-t)) (-b) (-a) = S.properTimeC2 c a b := by
  unfold properTimeC2
  have hint : (fun t : ℝ => Real.sqrt (-(S.gA (fun u => c (-u))
      (vel (fun u => c (-u))) (vel (fun u => c (-u))) t))) =
      fun t => Real.sqrt (-(S.gA c (vel c) (vel c) (-t))) := by
    funext t
    simp only [gA, c2_vel_comp_neg, map_neg, _root_.neg_apply, neg_neg]
  rw [hint]
  simpa only [neg_neg] using
    (intervalIntegral.integral_comp_neg
      (f := fun t : ℝ => Real.sqrt (-(S.gA c (vel c) (vel c) t)))
      (a := -b) (b := -a))

/-- Time orientation does not alter the actual proper-time integrand. -/
theorem revC2_properTimeC2 (S : LorentzSpacetimeC2 E X) (c : ℝ → X) (a b : ℝ) :
    (revC2 S).properTimeC2 c a b = S.properTimeC2 c a b := rfl

/-- Actual joint position/velocity timelike-cone openness, on the real chart target. -/
theorem isOpen_c2ChartT {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) :
    IsOpen {q : E × E | q.1 ∈ e.target ∧ S.coneT e he q.1 q.2} := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have hG : ContinuousAt (S.metric e he).g q.1 :=
    (S.metric e he).c2.continuousOn.continuousAt (by
      rw [S.domain e he]
      exact e.open_target.mem_nhds hq.1)
  have hT : ContinuousAt (S.timeField e he) q.1 :=
    (S.timeField_cont e he).continuousAt (e.open_target.mem_nhds hq.1)
  have hGG : ContinuousAt (fun p : E × E => (S.metric e he).g p.1 p.2 p.2) q :=
    ((hG.comp continuousAt_fst).clm_apply continuousAt_snd).clm_apply continuousAt_snd
  have hTG : ContinuousAt
      (fun p : E × E => (S.metric e he).g p.1 (S.timeField e he p.1) p.2) q :=
    ((hG.comp continuousAt_fst).clm_apply (hT.comp continuousAt_fst)).clm_apply
      continuousAt_snd
  filter_upwards [(e.open_target.preimage continuous_fst).mem_nhds hq.1,
    hGG.eventually (gt_mem_nhds hq.2.1),
    hTG.eventually (gt_mem_nhds hq.2.2)] with p hp hgg htg
  exact ⟨hp, hgg, htg⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
