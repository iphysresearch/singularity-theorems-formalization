import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_C2HPDefs




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set SG31Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}



noncomputable def hpG (x : E) : E →L[ℝ] E →L[ℝ] ℝ := -M.g x



























/-- Raw vector coefficient of the actual coordinate covector commutator.
The lower arguments are in HP's printed order c,a,b. -/
noncomputable def hpRiem (x c a b : E) : E :=
  -fderiv ℝ M.Γ x a b c + fderiv ℝ M.Γ x b a c +
    M.Γ x b (M.Γ x a c) - M.Γ x a (M.Γ x b c)





/-- The precise primary-page mixed-tensor dictionary: HP(c,a,b) = -project(a,b)c. -/
theorem hpRiem_eq_neg_riem (x c a b : E) :
    M.hpRiem x c a b = -M.riem x a b c := by
  simp only [hpRiem, riem]
  abel







/-- Contracted input U is in HP's middle lower slot: H(A,U,B). -/
noncomputable def hpRiemOp (x a b : E) : E →ₗ[ℝ] E where
  toFun u := M.hpRiem x a u b
  map_add' u v := by
    simp only [hpRiem_eq_neg_riem]
    change -((M.riemOp x b a) (u + v)) =
      -((M.riemOp x b a) u) + -((M.riemOp x b a) v)
    rw [map_add, neg_add]
  map_smul' r u := by
    simp only [hpRiem_eq_neg_riem]
    change -((M.riemOp x b a) (r • u)) = r • -((M.riemOp x b a) u)
    simp



/-- Actual trace of the HP mixed curvature, not an assigned negative Ricci field. -/
noncomputable def hpRicci (x a b : E) : ℝ :=
  LinearMap.trace ℝ E (M.hpRiemOp x a b)









noncomputable def hpLoweredRiem (x d c a b : E) : ℝ :=
  M.hpG x d (M.hpRiem x c a b)















end LorentzMetricC2



variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)









end LorentzSpacetimeC2
end SingularityLab.Geometry
