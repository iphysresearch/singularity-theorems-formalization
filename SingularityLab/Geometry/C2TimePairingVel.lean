import SingularityLab.Geometry.C2TimePairing

/-!
# Fixed-chart velocity representative continuity

An open fixed-chart parameter neighbourhood with `C²` chart reading supplies the continuity of the
fixed-chart representative of the actual velocity.  This is one explicit input for
`C2TimePairing`; it leaves continuity of the preferred time-vector representative as a separate
hypothesis.  No regularity is inferred from a bare pointwise `C1CurveAt` premise.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- A fixed chart whose curve reading is `C²` on an open parameter neighbourhood has a continuous
fixed-chart representative of the actual velocity on any subset of that neighbourhood. -/
theorem continuousOn_rep_vel_of_chart_contDiff
    {c : ℝ → X} {K U : Set ℝ}
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hU : IsOpen U) (hKU : K ⊆ U)
    (hsource : ∀ t ∈ K, c t ∈ e.source)
    (hcurve : ∀ t ∈ K, CurveDiffAt (E := E) c t)
    (hC : ContDiffOn ℝ 2 (fun t => e (c t)) U) :
    ContinuousOn (rep e c (vel c)) K := by
  have hder : ContinuousOn (deriv (fun t => e (c t))) U :=
    hC.continuousOn_deriv_of_isOpen hU (by norm_num)
  intro t ht
  have hct : ContinuousWithinAt (deriv (fun s => e (c s))) K t :=
    (hder t (hKU ht)).mono hKU
  have hev : deriv (fun s => e (c s)) =ᶠ[𝓝[K] t] rep e c (vel c) :=
    by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact deriv_chart (hcurve s hs) he (hsource s hs)
  have hrep : deriv (fun s => e (c s)) t = rep e c (vel c) t :=
    deriv_chart (hcurve t ht) he (hsource t ht)
  exact hct.congr_of_eventuallyEq hev.symm hrep.symm

end LorentzSpacetimeC2

end SingularityLab.Geometry
