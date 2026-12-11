import SingularityLab.Geometry.SG28Spec
import SingularityLab.Geometry.C2CausalMain

/-!
# SG-28 M1a: the actual splice of two causal pieces (contract §3)

For actual `C¹` future causal pieces `σ₀` on `[a,m]` and `σ₁` on `[m,b]` with `σ₀ m = σ₁ m`, the
plain splice `t ↦ if t ≤ m then σ₀ t else σ₁ t`:

* agrees in `X` with `σ₀` on the whole closed left interval and with `σ₁` on the whole closed
  right interval (at the join this uses the strict equality `σ₀ m = σ₁ m`);
* is an actual finite piecewise causal curve on `[a,b]` (`PWC2.trans` of the two pieces);
* has the actual endpoints `σ₀ a` and `σ₁ b`;
* has actual proper time equal to the sum of the two piece proper times
  (`pw_properTime_add` plus the piece identifications).

Nothing here differentiates the splice at the join or reads a corner velocity from it.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set SG27Spec SG28Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- The splice reads the left piece on `t ≤ m`. -/
theorem splice_of_le {σ₀ σ₁ : ℝ → X} {m t : ℝ} (ht : t ≤ m) :
    splice σ₀ σ₁ m t = σ₀ t := if_pos ht

/-- The splice reads the right piece on `m < t`. -/
theorem splice_of_gt {σ₀ σ₁ : ℝ → X} {m t : ℝ} (ht : m < t) :
    splice σ₀ σ₁ m t = σ₁ t := if_neg (not_le.2 ht)

/-- At the join the splice reads the left piece, which equals the right piece by hypothesis. -/
theorem splice_join {σ₀ σ₁ : ℝ → X} {m : ℝ} (h : σ₀ m = σ₁ m) :
    splice σ₀ σ₁ m m = σ₀ m ∧ splice σ₀ σ₁ m m = σ₁ m :=
  ⟨splice_of_le le_rfl, (splice_of_le le_rfl).trans h⟩

/-- §3 block `SpliceProps`: agreement, piecewise structure, endpoints and additive actual proper
time of the actual splice. -/
theorem spliceProps (S : LorentzSpacetimeC2 E X) : SpliceProps S := by
  intro σ₀ σ₁ a m b ham hmb h₀ h₁ hjoin
  have heq0 : EqOn (splice σ₀ σ₁ m) σ₀ (Icc a m) := fun t ht => splice_of_le ht.2
  have heq1 : EqOn (splice σ₀ σ₁ m) σ₁ (Icc m b) := by
    intro t ht
    by_cases htm : t ≤ m
    · have htmeq : t = m := le_antisymm htm ht.1
      subst htmeq
      rw [splice_of_le le_rfl]
      exact hjoin

    · exact splice_of_gt (not_le.1 htm)
  have hpw : S.IsPWFutureCausalC2 (splice σ₀ σ₁ m) a b :=
    PWC2.trans (PWC2.piece σ₀ h₀ heq0) (PWC2.piece σ₁ h₁ heq1)
  have hpw0 : S.IsPWFutureCausalC2 (splice σ₀ σ₁ m) a m := PWC2.piece σ₀ h₀ heq0
  have hpw1 : S.IsPWFutureCausalC2 (splice σ₀ σ₁ m) m b := PWC2.piece σ₁ h₁ heq1
  refine ⟨heq0, heq1, hpw, splice_of_le ham.le, splice_of_gt hmb, ?_⟩
  rw [pw_properTime_add hpw0 hpw1, properTime_congr_piece ham.le heq0,
    properTime_congr_piece hmb.le heq1]

end LorentzSpacetimeC2

end SingularityLab.Geometry
