import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_C2PointConeVariation



set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open ContinuousLinearMap Filter Topology Set MatrixODE
open scoped Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable [T2Space X] [SecondCountableTopology X]
variable (S : LorentzSpacetimeC2 E X)

/-- Actual angular cross-sectional Gram matrix. -/
noncomputable def c2PointConeGram (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => S.gA (S.maxGeo p k 0) (S.c2PointConeAngularJ p k l₀ f₀ i)
    (S.c2PointConeAngularJ p k l₀ f₀ j) t

/-- ACTUAL area density from the angular Gram matrix, not abs(det A) by definition. -/
noncomputable def c2PointConeArea (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (t : ℝ) : ℝ :=
  Real.sqrt (S.c2PointConeGram p k l₀ f₀ t).det

/-- Actual log-area derivative. Geometric at regular legal sections. -/
noncomputable def c2PointConeTheta (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (t : ℝ) : ℝ :=
  deriv (fun s => Real.log (S.c2PointConeArea p k l₀ f₀ s)) t

end LorentzSpacetimeC2



namespace LorentzSpacetimeC2

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable {S : LorentzSpacetimeC2 E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}














































end LorentzSpacetimeC2
end SingularityLab.Geometry
