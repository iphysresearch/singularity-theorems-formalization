import SingularityLab.Geometry.C2Q4CompleteBridge

namespace SingularityLab.Geometry

namespace LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

noncomputable section

example (D : C2Q4AllCausalData (S := S)) (hcomp : S.C2IsCausallyComplete) :
    C2Q4Compactness (S := S) (D.toQ4Data hcomp) :=
  c2Q4Compactness_of_allCausal_data D hcomp

example (D : C2TrappedAllCausalData (S := S)) (hcomp : S.C2IsCausallyComplete) :
    C2Q4Compactness (S := S) (D.toAllCausalData.toQ4Data hcomp) :=
  c2Q4Compactness_of_trapped_allCausal_data D hcomp

#print axioms C2NullCongruenceFamilyAllCausal.toFamily
#print axioms c2Q4Compactness_of_allCausal_data
#print axioms c2Q4Compactness_of_trapped_allCausal_data
#print axioms c2_trapped_allCausal_focal_input

end

end LorentzSpacetimeC2

end SingularityLab.Geometry
