import SingularityLab.Geometry.SG36MainB
import SingularityLab.Geometry.C2TimePairing

/-!
# Fixed-chart continuity consumed by SG36's timelike bridge

`C2TimePairing` supplies the moving preferred-chart pairing continuity from explicit fixed-chart
representatives.  This module consumes that continuity in the already proved SG36 theorem, so the
timelike conclusion is available under a single explicit fixed-chart regularity package.  The
package does not infer representative continuity from bare `C1CurveAt`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology SG35Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- A fixed-chart regularity package discharges SG36's moving time-pairing binder and yields an
actual future timelike piece from the pointwise SG36 hypotheses. -/
theorem chordTimelikeOfDensityC_of_fixed_chart
    {c : ℝ → X} {b : ℝ} (hbpos : 0 < b)
    (hc1 : ∀ t ∈ Icc 0 b, C1CurveAt (E := E) c t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hsource : ∀ t ∈ Icc 0 b, c t ∈ e.source)
    (hcurve : ∀ t ∈ Icc 0 b, CurveDiffAt (E := E) c t)
    (hT : ContinuousOn (rep e c (fun r => S.timeVecC2 (c r))) (Icc 0 b))
    (hV : ContinuousOn (rep e c (vel c)) (Icc 0 b))
    (htime : ∀ t ∈ Icc 0 b, S.gA c (vel c) (vel c) t < 0)
    (hfut0 : S.gA c (fun r => S.timeVecC2 (c r)) (vel c) 0 < 0) :
    S.IsFutureTimelikeC1On c 0 b := by
  apply SG36Spec.chordTimelikeOfDensityC S c b hbpos hc1
  · exact continuousOn_gA_timeVec_of_chart (S := S) he hsource hcurve hT hV
  · exact htime
  · exact hfut0

end LorentzSpacetimeC2

end SingularityLab.Geometry
