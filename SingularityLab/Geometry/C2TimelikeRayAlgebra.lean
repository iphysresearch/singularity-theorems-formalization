import SingularityLab.Geometry.C2PastTimelikeExistence
import SingularityLab.Geometry.C2CausalCoreHelpers

/-! Actual timelike ray relation algebra and positive-affine
reparametrization. No global curve existence or regularity provider. -/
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

theorem C2PastTimelikeRay.chron {c : ℝ → X} (hc : S.C2PastTimelikeRay c)
    {a b : ℝ} (hab : a < b) (hb0 : b ≤ 0) : S.C2Chron (c a) (c b) := by
  have ha0 : a < 0 := hab.trans_le hb0
  exact ⟨c, a, b, (hc a ha0).restrict le_rfl hab hb0,
    rfl, rfl, fun _ _ => mem_univ _⟩

theorem C2PastTimelikeRay.shift {c : ℝ → X} (hc : S.C2PastTimelikeRay c) {s : ℝ}
    (hs : s ≤ 0) : S.C2PastTimelikeRay (fun t => c (t + s)) := by
  intro a ha
  have hseg := (hc (a + s) (by linarith)).restrict le_rfl (by linarith : a + s < s) hs
  have h := hseg.comp_affine (l := 1) (m := s) one_pos
  simpa only [one_mul, div_one, add_sub_cancel_right, sub_self] using h

theorem C2PastTimelikeRay.append {κ c : ℝ → X} {a b : ℝ}
    (hκ : S.IsPWFutureTimelikeC2 κ a b) (hc : S.C2PastTimelikeRay c) (hj : κ a = c 0) :
    S.C2PastTimelikeRay (c2AppendRay κ a b c) := by
  have hab := hκ.lt (fun _ _ _ h => h.1)
  intro u hu
  have hκ' : S.IsPWFutureTimelikeC2 (fun t => κ (t + b)) (a - b) 0 := by
    simpa only [one_mul, div_one, sub_self] using hκ.comp_affine (l := 1) (m := b) one_pos
  have hright : EqOn (fun t => κ (t + b)) (c2AppendRay κ a b c) (Icc (a - b) 0) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      rw [c2AppendRay_of_le le_rfl, sub_self]
      change κ (a - b + b) = c 0
      rw [show a - b + b = a by ring]
      exact hj
    · rw [c2AppendRay_of_lt h]
  have hκapp : S.IsPWFutureTimelikeC2 (c2AppendRay κ a b c) (a - b) 0 :=
    PWC2.congr (fun {σ s t} (h : S.TLPiece σ s t) => h.1) hκ' hright
  rcases lt_or_ge u (a - b) with h | h
  · have hc' : S.IsPWFutureTimelikeC2 (fun t => c (t - (a - b))) u (a - b) := by
      have hseg := (hc (u - (a - b)) (by linarith)).comp_affine
        (l := 1) (m := -(a - b)) one_pos
      simp only [one_mul, div_one] at hseg
      rw [show u - (a - b) - -(a - b) = u by ring,
        show (0 : ℝ) - -(a - b) = a - b by ring] at hseg
      simpa only [sub_eq_add_neg] using hseg
    have hleft : EqOn (fun t => c (t - (a - b))) (c2AppendRay κ a b c) (Icc u (a - b)) :=
      fun t ht => (c2AppendRay_of_le ht.2).symm
    exact PWC2.trans
      (PWC2.congr (fun {σ s t} (h : S.TLPiece σ s t) => h.1) hc' hleft) hκapp
  · exact hκapp.restrict h hu le_rfl

theorem C2IsPastInextTimelike.shift {c : ℝ → X} (hc : S.C2IsPastInextTimelike c)
    {s : ℝ} (hs : s ≤ 0) : S.C2IsPastInextTimelike (fun t => c (t + s)) :=
  ⟨hc.1.shift hs, hc.2.shift s⟩

theorem C2IsPastInextTimelike.append {κ c : ℝ → X} {a b : ℝ}
    (hκ : S.IsPWFutureTimelikeC2 κ a b) (hc : S.C2IsPastInextTimelike c)
    (hj : κ a = c 0) : S.C2IsPastInextTimelike (c2AppendRay κ a b c) :=
  ⟨C2PastTimelikeRay.append hκ hc.1 hj, hc.2.append κ a b⟩

theorem C2IsPastInextCausal.shift {c : ℝ → X} (hc : S.C2IsPastInextCausal c)
    {s : ℝ} (hs : s ≤ 0) : S.C2IsPastInextCausal (fun t => c (t + s)) :=
  ⟨hc.1.shift hs, hc.2.shift s⟩

theorem C2IsPastInextCausal.append {κ c : ℝ → X} {a b : ℝ}
    (hκ : S.IsPWFutureCausalC2 κ a b) (hc : S.C2IsPastInextCausal c)
    (hj : κ a = c 0) : S.C2IsPastInextCausal (c2AppendRay κ a b c) :=
  ⟨C2PastCausalRay.append hκ hc.1 hj, hc.2.append κ a b⟩

theorem IsPWFutureTimelikeC2.reparam {c : ℝ → X} {a b A B : ℝ}
    (hc : S.IsPWFutureTimelikeC2 c a b) (hAB : A < B) :
    ∃ κ : ℝ → X, S.IsPWFutureTimelikeC2 κ A B ∧ κ A = c a ∧ κ B = c b := by
  have hab : a < b := hc.lt (fun _ _ _ h => h.1)
  let l : ℝ := (b - a) / (B - A)
  let m : ℝ := a - l * A
  have hl : 0 < l := div_pos (sub_pos.mpr hab) (sub_pos.mpr hAB)
  have hlB : l * (B - A) = b - a := by
    dsimp only [l]
    exact div_mul_cancel₀ _ (sub_pos.mpr hAB).ne'
  have hdomA : (a - m) / l = A := by
    apply (div_eq_iff hl.ne').mpr
    dsimp only [m]
    ring
  have hdomB : (b - m) / l = B := by
    apply (div_eq_iff hl.ne').mpr
    dsimp only [m]
    nlinarith [hlB]
  refine ⟨fun t => c (l * t + m), ?_, ?_, ?_⟩
  · simpa only [hdomA, hdomB] using hc.comp_affine (l := l) (m := m) hl
  · change c (l * A + m) = c a
    congr 1
    dsimp only [m]
    ring
  · change c (l * B + m) = c b
    congr 1
    dsimp only [m]
    nlinarith [hlB]

end LorentzSpacetimeC2
end SingularityLab.Geometry
