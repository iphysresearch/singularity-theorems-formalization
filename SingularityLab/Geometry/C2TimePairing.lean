import SingularityLab.Geometry.C2GeodesicFuture

/-!
# Fixed-chart continuity for the preferred time pairing

`SG36` deliberately leaves the moving-preferred-chart pairing
`gA c (timeVecC2 ∘ c) (vel c)` as an explicit regularity input.  This module gives the
precise chart interface needed to discharge that input: if one atlas chart contains the
curve segment and the two fixed-chart representatives are continuous, the actual pairing is
continuous.  The theorem does not claim that bare `C1CurveAt` implies those representative
continuity hypotheses.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- At one parameter, a fixed atlas chart computes the preferred time pairing by a continuous
chart expression whenever the two fixed-chart representatives are continuous. -/
theorem continuousAt_gA_timeVec_of_chart {c : ℝ → X}
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {t : ℝ}
    (hcurve : CurveDiffAt (E := E) c t) (ht : c t ∈ e.source)
    (hT : ContinuousAt (rep e c (fun r => S.timeVecC2 (c r))) t)
    (hV : ContinuousAt (rep e c (vel c)) t) :
    ContinuousAt (fun s => S.gA c (fun r => S.timeVecC2 (c r)) (vel c) s) t := by
  have hsrc : ∀ᶠ s in 𝓝 t, c s ∈ e.source := eventually_mem_source hcurve.1 ht
  have hU : e (c t) ∈ (S.metric e he).U := by
    rw [S.domain e he]
    exact e.map_source ht
  have hG : ContinuousAt (S.metric e he).g (e (c t)) :=
    (S.metric e he).c2.continuousOn.continuousAt
      ((S.metric e he).isOpen_U.mem_nhds hU)
  have hGc : ContinuousAt (fun s => (S.metric e he).g (e (c s))) t :=
    hG.comp (f := fun s : ℝ => e (c s)) (x := t) ((e.continuousAt ht).comp hcurve.1)
  have hchartExpr : ContinuousAt
      (fun s => (S.metric e he).g (e (c s))
        (rep e c (fun r => S.timeVecC2 (c r)) s) (rep e c (vel c) s)) t := by
    exact ((hGc.clm_apply hT).clm_apply hV)
  have hev : (fun s => S.gA c (fun r => S.timeVecC2 (c r)) (vel c) s) =ᶠ[𝓝 t]
      (fun s => (S.metric e he).g (e (c s))
        (rep e c (fun r => S.timeVecC2 (c r)) s) (rep e c (vel c) s)) := by
    filter_upwards [hsrc] with s hs
    exact S.gA_chart he hs
  exact hchartExpr.congr_of_eventuallyEq hev

/-- The same chart computation on a set, allowing the representative hypotheses to be supplied as
`ContinuousWithinAt`; this is the form used to build `ContinuousOn` on a closed parameter interval. -/
theorem continuousWithinAt_gA_timeVec_of_chart {c : ℝ → X} {K : Set ℝ}
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {t : ℝ}
    (hcurve : CurveDiffAt (E := E) c t) (ht : c t ∈ e.source)
    (hT : ContinuousWithinAt (rep e c (fun r => S.timeVecC2 (c r))) K t)
    (hV : ContinuousWithinAt (rep e c (vel c)) K t) :
    ContinuousWithinAt (fun s => S.gA c (fun r => S.timeVecC2 (c r)) (vel c) s) K t := by
  have hsrc : ∀ᶠ s in 𝓝[K] t, c s ∈ e.source :=
    (eventually_mem_source hcurve.1 ht).filter_mono nhdsWithin_le_nhds
  have hU : e (c t) ∈ (S.metric e he).U := by
    rw [S.domain e he]
    exact e.map_source ht
  have hG : ContinuousAt (S.metric e he).g (e (c t)) :=
    (S.metric e he).c2.continuousOn.continuousAt
      ((S.metric e he).isOpen_U.mem_nhds hU)
  have hGc : ContinuousWithinAt (fun s => (S.metric e he).g (e (c s))) K t :=
    (hG.comp (f := fun s : ℝ => e (c s)) (x := t) ((e.continuousAt ht).comp hcurve.1)).continuousWithinAt
  have hchartExpr : ContinuousWithinAt
      (fun s => (S.metric e he).g (e (c s))
        (rep e c (fun r => S.timeVecC2 (c r)) s) (rep e c (vel c) s)) K t := by
    exact ((hGc.clm_apply hT).clm_apply hV)
  have hev : (fun s => S.gA c (fun r => S.timeVecC2 (c r)) (vel c) s) =ᶠ[𝓝[K] t]
      (fun s => (S.metric e he).g (e (c s))
        (rep e c (fun r => S.timeVecC2 (c r)) s) (rep e c (vel c) s)) := by
    filter_upwards [hsrc] with s hs
    exact S.gA_chart he hs
  exact hchartExpr.congr_of_eventuallyEq hev (S.gA_chart he ht)

/-- A fixed atlas chart discharges the `ContinuousOn` time-pairing input used by SG36. -/
theorem continuousOn_gA_timeVec_of_chart {c : ℝ → X} {K : Set ℝ}
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hsource : ∀ t ∈ K, c t ∈ e.source)
    (hcurve : ∀ t ∈ K, CurveDiffAt (E := E) c t)
    (hT : ContinuousOn (rep e c (fun r => S.timeVecC2 (c r))) K)
    (hV : ContinuousOn (rep e c (vel c)) K) :
    ContinuousOn (fun s => S.gA c (fun r => S.timeVecC2 (c r)) (vel c) s) K := by
  intro t ht
  exact continuousWithinAt_gA_timeVec_of_chart (S := S) he (hcurve t ht) (hsource t ht)
    (hT t ht) (hV t ht)

end LorentzSpacetimeC2

end SingularityLab.Geometry
