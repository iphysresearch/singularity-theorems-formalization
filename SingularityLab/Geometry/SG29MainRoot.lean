import SingularityLab.Geometry.SG29Rigidity

/-!
# SG-29 main root: the three blocks on one actual space-time

`mainRoot` assembles the actual corner surgery (§4), its join proportionality consequence (§5) and
the actual affine splice rigidity (§6) on the same `LorentzSpacetimeC2` space-time.  No block is a
hypothesis of another beyond the frozen interfaces they are proved from.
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

/-- **SG-29 main root**: the actual corner surgery, the join proportionality consequence and the
actual affine splice rigidity all hold on `S`. -/
theorem mainRoot (S : LorentzSpacetimeC2 E X) : MainRoot S :=
  ⟨cornerSurgeryProps S, maxForcesProportionalProps S, geodesicSpliceRigidityProps S⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry
