import SingularityLab.Geometry.C2Q3Q5Bridge

namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

noncomputable section

example {Sigma : Set X} {z : X} {v₀ : E}
    (hgen : v₀ ≠ 0 ∧ S.IsFutureVecC2 z v₀ ∧
      S.IsMaximalSpacetimeGeodesic (S.maxGeo z v₀ 0) (S.maxDom z v₀ 0) ∧
      (∀ t ∈ S.maxDom z v₀ 0,
        vel (E := E) (S.maxGeo z v₀ 0) t ≠ 0 ∧
          S.IsFutureVecC2 (S.maxGeo z v₀ 0 t) (vel (E := E) (S.maxGeo z v₀ 0) t) ∧
          S.gA (S.maxGeo z v₀ 0) (vel (E := E) (S.maxGeo z v₀ 0))
            (vel (E := E) (S.maxGeo z v₀ 0)) t = 0))
    {a b : ℝ} (ha : a ∈ S.maxDom z v₀ 0) (hb : b ∈ S.maxDom z v₀ 0)
    (hab : a ≠ b) (haSigma : S.maxGeo z v₀ 0 a ∈ Sigma)
    (hbSigma : S.maxGeo z v₀ 0 b ∈ Sigma) :
    C2CauchyDoubleMeetWitness (S := S) Sigma :=
  c2_future_null_geodesic_to_doubleMeetWitness hgen ha hb hab haSigma hbSigma

#print axioms c2_future_null_geodesic_to_doubleMeetWitness
#print axioms c2_future_null_geodesic_not_complete_of_doubleMeet
#print axioms c2_closed_boundary_to_not_complete_of_doubleMeet
#print axioms c2_future_null_generator_domain_univ_of_complete
#check c2_future_null_geodesic_not_complete_of_finite_upper_bound
#print axioms c2_future_null_geodesic_not_complete_of_finite_upper_bound
#check c2_closed_boundary_to_not_complete_of_finite_upper_bound
#print axioms c2_closed_boundary_to_not_complete_of_finite_upper_bound
#check c2_closed_boundary_generator_domain_univ_of_complete
#print axioms c2_closed_boundary_generator_domain_univ_of_complete

end

end LorentzSpacetimeC2

end SingularityLab.Geometry
