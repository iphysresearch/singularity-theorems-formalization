import SingularityLab.Geometry.SG29Surgery

/-!
# SG-29 §5: length maximality forces positive proportionality of the join velocities

Two actual `C¹` future causal pieces with a common join, both in an open `C`; if their splice is
length-maximal in `C`, the two actual join velocities are positively proportional.  The proof feeds
the §4 surgery competitor (same interval, same two outer endpoints, same `C`, strictly larger actual
length) into the `LengthMaxIn` quantifier.

Only the join proportionality is concluded: nothing here upgrades two arbitrary causal pieces to
geodesics.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec
  SG28Spec SG29Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- §5 **maximality forces positive proportionality** of the two actual join velocities. -/
theorem maxForcesProportionalProps (S : LorentzSpacetimeC2 E X) :
    MaxForcesProportionalProps S := by
  intro C hC σ₀ σ₁ a m b ham hmb hσ₀ hσ₁ hjoin hC₀ hC₁ hLM
  by_contra hcon
  push Not at hcon
  -- the surgery window straddling the join
  have haα : a < (a + m) / 2 := by linarith
  have hαm : (a + m) / 2 < m := by linarith
  have hmβ : m < (m + b) / 2 := by linarith
  have hβb : (m + b) / 2 < b := by linarith
  obtain ⟨a', b', r, -, -, -, -, -, -, -, -, -, hPW, hCim, hs0a, hs0b, -, -, -, hstrict⟩ :=
    cornerSurgeryProps S C hC σ₀ σ₁ a m b ham hmb hσ₀ hσ₁ hjoin hC₀ hC₁ hcon
      ((a + m) / 2) ((m + b) / 2) haα hαm hmβ hβb
  -- the competitor has the same two endpoints, so maximality bounds it from above
  have hend0 : threeSplice σ₀ r σ₁ a' b' a = splice σ₀ σ₁ m a :=
    hs0a.trans (splice_of_le ham.le).symm
  have hend1 : threeSplice σ₀ r σ₁ a' b' b = splice σ₀ σ₁ m b :=
    hs0b.trans (splice_of_gt hmb).symm
  have hbound := hLM.2.2 (threeSplice σ₀ r σ₁ a' b') a b hPW hCim hend0 hend1
  linarith

end LorentzSpacetimeC2

end SingularityLab.Geometry
