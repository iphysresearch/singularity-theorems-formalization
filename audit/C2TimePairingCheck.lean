import SingularityLab.Geometry.C2TimePairing

namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

example {c : ℝ → X} {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {t : ℝ}
    (hcurve : CurveDiffAt (E := E) c t) (ht : c t ∈ e.source)
    (hT : ContinuousAt (rep e c (fun r => S.timeVecC2 (c r))) t)
    (hV : ContinuousAt (rep e c (vel c)) t) :
    ContinuousAt (fun s => S.gA c (fun r => S.timeVecC2 (c r)) (vel c) s) t :=
  continuousAt_gA_timeVec_of_chart he hcurve ht hT hV

example {c : ℝ → X} {K : Set ℝ} {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (hsource : ∀ t ∈ K, c t ∈ e.source)
    (hcurve : ∀ t ∈ K, CurveDiffAt (E := E) c t)
    (hT : ContinuousOn (rep e c (fun r => S.timeVecC2 (c r))) K)
    (hV : ContinuousOn (rep e c (vel c)) K) :
    ContinuousOn (fun s => S.gA c (fun r => S.timeVecC2 (c r)) (vel c) s) K :=
  continuousOn_gA_timeVec_of_chart he hsource hcurve hT hV

#print axioms continuousAt_gA_timeVec_of_chart
#print axioms continuousWithinAt_gA_timeVec_of_chart
#print axioms continuousOn_gA_timeVec_of_chart

end LorentzSpacetimeC2

end SingularityLab.Geometry
