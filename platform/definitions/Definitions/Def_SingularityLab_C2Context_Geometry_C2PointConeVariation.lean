import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_C2HPDefs




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The explicit quadratic angular parametrization in a null frame. -/
noncomputable def c2PointConeDirection (k l : E) (f : Fin 2 → E) (w : Fin 2 → ℝ) : E :=
  k + ∑ j, w j • f j + ((∑ j, w j ^ 2) / 2) • l









variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable (S : LorentzSpacetimeC2 E X)

/-- Purely algebraic actual initial null frame, not a Jacobi/focusing field. -/
structure C2PointConeFrame (p : X) (k l : E) (f : Fin 2 → E) : Prop where
  null_k : (S.met p).g (chartAt E p p) k k = 0
  null_l : (S.met p).g (chartAt E p p) l l = 0
  cross : (S.met p).g (chartAt E p p) k l = -1
  perp_k : ∀ j, (S.met p).g (chartAt E p p) k (f j) = 0
  perp_l : ∀ j, (S.met p).g (chartAt E p p) l (f j) = 0
  orthonormal : ∀ i j, (S.met p).g (chartAt E p p) (f i) (f j) = if i = j then 1 else 0

variable {S}







variable (S)

/-- EXPLICIT actual initial-value family; famC is the already-constructed
actual maxGeo, not a supplied ODE/geodesic family. -/
noncomputable def c2PointConeFamily (p : X) (k l : E) (f : Fin 2 → E)
    (w : Fin 2 → ℝ) : ℝ → X :=
  S.famC (chartAt E p) 0 (chartAt E p p, c2PointConeDirection k l f w)

/-- Its actual angular derivative, not an arbitrarily chosen Jacobi field. -/
noncomputable def c2PointConeAngularJ (p : X) (k l : E) (f : Fin 2 → E)
    (j : Fin 2) : ℝ → E :=
  varField (fun s : ℝ => S.c2PointConeFamily p k l f (Pi.single j s))

variable {S}











end LorentzSpacetimeC2
end SingularityLab.Geometry
