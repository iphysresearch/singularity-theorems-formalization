import SingularityLab.Geometry.C2TimePairingSG36

set_option autoImplicit false

namespace SingularityLab.Geometry

open Set Filter Topology SG35Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

#check chordTimelikeOfDensityC_of_fixed_chart
#print axioms chordTimelikeOfDensityC_of_fixed_chart

example {c : ℝ → X} {b : ℝ} (hbpos : 0 < b)
    (hc1 : ∀ t ∈ Icc 0 b, C1CurveAt (E := E) c t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hsource : ∀ t ∈ Icc 0 b, c t ∈ e.source)
    (hcurve : ∀ t ∈ Icc 0 b, CurveDiffAt (E := E) c t)
    (hT : ContinuousOn (rep e c (fun r => S.timeVecC2 (c r))) (Icc 0 b))
    (hV : ContinuousOn (rep e c (vel c)) (Icc 0 b))
    (htime : ∀ t ∈ Icc 0 b, S.gA c (vel c) (vel c) t < 0)
    (hfut0 : S.gA c (fun r => S.timeVecC2 (c r)) (vel c) 0 < 0) :
    S.IsFutureTimelikeC1On c 0 b :=
  chordTimelikeOfDensityC_of_fixed_chart hbpos hc1 he hsource hcurve hT hV htime hfut0

end LorentzSpacetimeC2

end SingularityLab.Geometry
