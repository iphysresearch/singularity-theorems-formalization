import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_C2PointConeFrameInvariant




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable (S : LorentzSpacetimeC2 E X)

/-- All light-cone directions and all legal physical null frames are tested.
The other two alternatives retain the same actual embedded compact carriers. -/
def C2HP1970AreaInitial : Prop :=
  Nonempty (C2EmbeddedFutureTrappedSurface S) ∨
    (∃ p : X, S.C2PastConeAreaReconvergenceAllFrames p) ∨
    Nonempty (C2EmbeddedCompactSpacelikeHypersurface S)

variable {S}





end LorentzSpacetimeC2
end SingularityLab.Geometry
