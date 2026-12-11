import SingularityLab.Geometry.C2Q4Q5Projection

namespace SingularityLab.Geometry

namespace LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

noncomputable section

example (D : C2TrappedAllCausalData (S := S))
    (P : C2Q4CauchyProjectionData D) :
    S.C2CauchyProjectionObligation P.cauchySet :=
  P.toProjection D

example (D : C2TrappedAllCausalData (S := S))
    (P : C2Q4CauchyProjectionData D) :
    ¬ S.C2IsCausallyComplete :=
  c2_q4_cauchy_projection_not_complete D P

example (D : C2TrappedAllCausalData (S := S))
    (P : C2Q4CauchyProjectionData D) :
    C2Q5Data S :=
  P.toQ5Data D

#print axioms C2Q4CauchyProjectionData.toWitness
#print axioms C2Q4CauchyProjectionData.toProjection
#print axioms c2_q4_cauchy_projection_not_complete
#print axioms C2Q4CauchyProjectionData.toQ5Data

end

end LorentzSpacetimeC2

end SingularityLab.Geometry
