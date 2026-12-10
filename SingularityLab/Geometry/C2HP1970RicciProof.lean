import SingularityLab.Geometry.C2PointConeCompact
import SingularityLab.Geometry.C2FaithfulCompactHypersurface

/-!
All three frozen typed initial alternatives consumed
by actual theorems. This proves the frozen Jacobi-expansion target, conditional
on the production dependency proofs; it does not assert the separate literal
angular-cone/area equivalence or final isolated V.
-/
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
variable {S : LorentzSpacetimeC2 E X}

/-- Original frozen p.544 target, with its actual typed all-ray Jacobi predicate. -/
theorem c2_hp1970_ricci : S.C2HP1970RicciStatement := by
  intro _ hdim hchr hRic hgen hinit
  rcases hinit with hsurface | hother
  · obtain ⟨D⟩ := hsurface
    exact D.hp_finite_affine_endpoint hdim hchr hRic hgen
  rcases hother with hcone | hhypersurface
  · obtain ⟨p, hp⟩ := hcone
    exact hp.hp_finite_affine_endpoint hdim hchr hRic hgen
  · obtain ⟨D⟩ := hhypersurface
    exact D.hp_finite_affine_endpoint hdim hchr hRic hgen

end LorentzSpacetimeC2
end SingularityLab.Geometry
