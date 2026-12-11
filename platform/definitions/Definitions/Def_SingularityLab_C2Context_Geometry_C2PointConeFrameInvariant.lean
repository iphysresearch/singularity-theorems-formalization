import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_C2HPGlobalBridge
import Definitions.Def_SingularityLab_C2Context_Geometry_C2PointConeTrigger
import Definitions.Def_SingularityLab_C2Context_Geometry_C2NormalDirectionCompactCover



set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open ContinuousLinearMap Filter Topology Set MatrixODE
open scoped Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable [Fact (Module.finrank ℝ E = 4)]
variable {S : LorentzSpacetimeC2 E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}













variable (S)

/-- ALL original directions and ALL legal initial frames, followed on the same
actual past generators with initial -v. -/
def C2PastConeAreaReconvergenceAllFrames (p : X) : Prop :=
  ∀ v : E, S.C2ConeAt p v → (S.met p).g (chartAt E p p) v v = 0 →
    ∀ (l : E) (f : Fin 2 → E), S.C2PointConeFrame p (-v) l f →
      S.C2PointConeAreaReconvergingWith p (-v) l f

variable {S}





end LorentzSpacetimeC2
end SingularityLab.Geometry
