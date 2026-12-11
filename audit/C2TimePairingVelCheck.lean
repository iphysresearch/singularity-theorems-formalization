import SingularityLab.Geometry.C2TimePairingVel

set_option autoImplicit false

namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

#check continuousOn_rep_vel_of_chart_contDiff
#print axioms continuousOn_rep_vel_of_chart_contDiff

example {c : ℝ → X} {K U : Set ℝ}
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hU : IsOpen U) (hKU : K ⊆ U)
    (hsource : ∀ t ∈ K, c t ∈ e.source)
    (hcurve : ∀ t ∈ K, CurveDiffAt (E := E) c t)
    (hC : ContDiffOn ℝ 2 (fun t => e (c t)) U) :
    ContinuousOn (rep e c (vel c)) K :=
  continuousOn_rep_vel_of_chart_contDiff he hU hKU hsource hcurve hC

end LorentzSpacetimeC2

end SingularityLab.Geometry
