import SingularityLab.Geometry.SG29Reparam
import SingularityLab.Geometry.C2HPDefs

/-!
# Actual C² global relation algebra

Finite piecewise causal and timelike curves are stable under increasing affine changes of
parameter. Translation then puts consecutive witnesses on adjoining intervals; equality at the
join gives an actual curve with the same set containment. These are Q3 foundations.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set

namespace PWC2

/-- Join two finite curves inside the same set, translating only the second parameter interval.
The piece hypotheses transport actual pieces; no differentiability at the join is needed. -/
theorem joinIn {Y : Type*} {Q : (ℝ → Y) → ℝ → ℝ → Prop} {R : Set Y}
    (hQlt : ∀ σ a b, Q σ a b → a < b)
    (hshift : ∀ σ a b m, Q σ a b → Q (fun t => σ (t + m)) (a - m) (b - m))
    {c d : ℝ → Y} {a b u v : ℝ} (hc : PWC2 Q c a b) (hd : PWC2 Q d u v)
    (hjoin : c b = d u) (hcR : ∀ t ∈ Icc a b, c t ∈ R)
    (hdR : ∀ t ∈ Icc u v, d t ∈ R) :
    ∃ q : ℝ → Y, PWC2 Q q a (b + (v - u)) ∧ q a = c a ∧
      q (b + (v - u)) = d v ∧ ∀ t ∈ Icc a (b + (v - u)), q t ∈ R := by
  classical
  have hd' := PWC2.comp_affine (l := 1) (m := u - b) (Q' := Q)
    (fun {σ s t} hσ => by
      simpa only [one_mul, div_one] using hshift σ s t (u - b) hσ) hd one_pos
  simp only [one_mul, div_one] at hd'
  have e1 : u - (u - b) = b := by ring
  have e2 : v - (u - b) = b + (v - u) := by ring
  rw [e1, e2] at hd'
  let q : ℝ → Y := fun t => if t ≤ b then c t else d (t + (u - b))
  have hmatch : c b = d (b + (u - b)) := by simpa using hjoin
  have hleft : EqOn c q (Icc a b) := by
    intro t ht
    simp [q, ht.2]
  have hright : EqOn (fun t => d (t + (u - b))) q (Icc b (b + (v - u))) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      simp [q, hmatch]
    · simp [q, not_le.2 h]
  have hp1 : PWC2 Q q a b := PWC2.congr (fun {_ _ _} hσ => hQlt _ _ _ hσ) hc hleft
  have hp2 : PWC2 Q q b (b + (v - u)) :=
    PWC2.congr (fun {_ _ _} hσ => hQlt _ _ _ hσ) hd' hright
  have hab := hc.lt hQlt
  have huv := hd.lt hQlt
  have hfinal : ¬ (b + (v - u) ≤ b) := by linarith
  refine ⟨q, PWC2.trans hp1 hp2, ?_, ?_, ?_⟩
  · simp [q, hab.le]
  · have harg : b + (v - u) + (u - b) = v := by ring
    simp [q, hfinal, harg]
  · intro t ht
    by_cases htb : t ≤ b
    · simpa [q, htb] using hcR t ⟨ht.1, htb⟩
    · have harg : t + (u - b) ∈ Icc u v := by
        constructor <;> linarith [ht.2, not_le.1 htb]
      simpa [q, htb] using hdR (t + (u - b)) harg

end PWC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- Increasing affine reparametrisation preserves the actual finite causal curve class. -/
theorem IsPWFutureCausalC2.comp_affine {c : ℝ → X} {a b l m : ℝ}
    (h : S.IsPWFutureCausalC2 c a b) (hl : 0 < l) :
    S.IsPWFutureCausalC2 (fun u => c (l * u + m)) ((a - m) / l) ((b - m) / l) := by
  unfold IsPWFutureCausalC2 at h ⊢
  exact PWC2.comp_affine (fun {σ s t} hσ => hσ.comp_affine hl) h hl

/-- Increasing affine reparametrisation preserves the actual finite timelike curve class. -/
theorem IsPWFutureTimelikeC2.comp_affine {c : ℝ → X} {a b l m : ℝ}
    (h : S.IsPWFutureTimelikeC2 c a b) (hl : 0 < l) :
    S.IsPWFutureTimelikeC2 (fun u => c (l * u + m)) ((a - m) / l) ((b - m) / l) := by
  unfold IsPWFutureTimelikeC2 at h ⊢
  exact PWC2.comp_affine (fun {σ s t} hσ => hσ.comp_affine hl) h hl

/-- Two actual timelike connections inside one set compose inside that same set. -/
theorem ChronIn.trans {R : Set X} {x y z : X}
    (h₁ : S.ChronIn R x y) (h₂ : S.ChronIn R y z) : S.ChronIn R x z := by
  obtain ⟨c, a, b, hc, hca, hcb, hcR⟩ := h₁
  obtain ⟨d, u, v, hd, hdu, hdv, hdR⟩ := h₂
  have hshift : ∀ σ a b m, S.TLPiece σ a b →
      S.TLPiece (fun t => σ (t + m)) (a - m) (b - m) := by
    intro σ a b m hσ
    simpa only [one_mul, div_one] using hσ.comp_affine (l := 1) (m := m) one_pos
  obtain ⟨q, hq, hq0, hq1, hqR⟩ := PWC2.joinIn (fun _ _ _ hσ => hσ.1) hshift
    hc hd (hcb.trans hdu.symm) hcR hdR
  exact ⟨q, a, b + (v - u), hq, hq0.trans hca, hq1.trans hdv, hqR⟩

/-- Reflexive or actual causal connections inside one set compose inside that same set. -/
theorem CausIn.trans {R : Set X} {x y z : X}
    (h₁ : S.CausIn R x y) (h₂ : S.CausIn R y z) : S.CausIn R x z := by
  rcases h₁ with rfl | ⟨c, a, b, hc, hca, hcb, hcR⟩
  · exact h₂
  rcases h₂ with rfl | ⟨d, u, v, hd, hdu, hdv, hdR⟩
  · exact Or.inr ⟨c, a, b, hc, hca, hcb, hcR⟩
  have hshift : ∀ σ a b m, S.CCPiece σ a b →
      S.CCPiece (fun t => σ (t + m)) (a - m) (b - m) := by
    intro σ a b m hσ
    simpa only [one_mul, div_one] using hσ.comp_affine (l := 1) (m := m) one_pos
  obtain ⟨q, hq, hq0, hq1, hqR⟩ := PWC2.joinIn (fun _ _ _ hσ => hσ.1) hshift
    hc hd (hcb.trans hdu.symm) hcR hdR
  exact Or.inr ⟨q, a, b + (v - u), hq, hq0.trans hca, hq1.trans hdv, hqR⟩

/-- Global actual C² chronology is transitive. -/
theorem C2Chron.trans {x y z : X} (h₁ : S.C2Chron x y) (h₂ : S.C2Chron y z) :
    S.C2Chron x z := ChronIn.trans h₁ h₂

/-- Global actual C² causal reachability is transitive, including its reflexive cases. -/
theorem C2Caus.trans {x y z : X} (h₁ : S.C2Caus x y) (h₂ : S.C2Caus y z) :
    S.C2Caus x z := CausIn.trans h₁ h₂

end LorentzSpacetimeC2

end SingularityLab.Geometry
