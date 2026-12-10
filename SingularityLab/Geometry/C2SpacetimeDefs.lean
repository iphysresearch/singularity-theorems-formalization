import SingularityLab.Geometry.Along
import SingularityLab.Geometry.C2ChartDefs

/-!
# SG-19 (input construction): actual `C²` Lorentz space-times on a smooth atlas — definitions

`LorentzSpacetimeC2 E X` is an **independent** structure (the frozen smooth `LorentzSpacetime` is not
reparametrised).  `E` is an arbitrary finite-dimensional real normed space (no dimension `Fact`);
`X` is Hausdorff, second countable, charted on `E` without boundary with a **smooth** atlas
(`HasGroupoid X (contDiffGroupoid ⊤ 𝓘(ℝ, E))`).  The only data are

* in every atlas chart `e` an actual `C²` Lorentz metric `metric e he : LorentzMetricC2 E` whose
  domain is `e.target`;
* compatibility on overlaps with the actual transition derivative:
  `g_e(y) = (Dτ_y)^* g_{e'}(τ y)` for `τ = transition e e'` (pure algebra `pullForm`, SG-18);
* a chartwise continuous timelike field, compatible on overlaps (same time cone).

No field mentions `Γ`, curvature, their transformation laws, local/global solutions, uniqueness,
maximal domains, flows or completeness; these are constructed / proved in `C2Spacetime` from the
data above.  The smooth atlas does **not** make the metric smooth: each chart metric is only `C²`.
The `C³` coordinate maps needed by SG-18 are obtained by lowering the smooth transitions
(`transitionChart`, an input construction).

Reused frozen **metric-independent** chart tools (no smooth metric/space-time object involved):
`transition`, `transition_contDiffOn`, `transition_isInvertible` (`Geometry/Spacetime`),
`vel` (`Geometry/Along`).

Defined here (transparent): `transitionChart`, `IsSpacetimeGeodesic` (near every parameter, an
actual chart geodesic of the `C²` chart metric — not "in every chart", not a global solution),
`met`, `gA` (metric pairing in the preferred chart), `IsMaximalSpacetimeGeodesic` (same affine
parameter; maximal among space-time geodesics in `X`, not in a chart).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Actual `C²` Lorentz space-time** on a smooth atlas.  Only chart metrics (exactly `C²`, domain
`e.target`), their overlap compatibility under the actual transition derivative, and a chartwise
time orientation are data. -/
structure LorentzSpacetimeC2 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Type*) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))] where
  /-- the actual `C²` metric read in an atlas chart -/
  metric : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → LorentzMetricC2 E
  domain : ∀ e he, (metric e he).U = e.target
  /-- compatibility on overlaps with the actual transition derivative -/
  compat : ∀ e he e' he', ∀ y ∈ (transition e e').source,
    (metric e he).g y =
      LorentzMetricC2.ChartMapC3.pullForm ((metric e' he').g (transition e e' y))
        (fderiv ℝ (transition e e') y)
  /-- time orientation read in a chart -/
  timeField : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E
  timeField_timelike : ∀ e he, ∀ y ∈ e.target,
    (metric e he).g y (timeField e he y) (timeField e he y) < 0
  timeField_cont : ∀ e he, ContinuousOn (timeField e he) e.target
  timeField_compat : ∀ e he e' he', ∀ y ∈ (transition e e').source,
    (metric e' he').g (transition e e' y) (timeField e' he' (transition e e' y))
      (fderiv ℝ (transition e e') y (timeField e he y)) < 0

namespace LorentzSpacetimeC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

/-- (Input construction.)  A smooth atlas transition, lowered to the SG-18 `C³` coordinate map
into the target chart's actual `C²` metric. -/
noncomputable def transitionChart {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) : (S.metric e' he').ChartMapC3 where
  V := (transition e e').source
  isOpen_V := (transition e e').open_source
  φ := transition e e'
  c3 := (transition_contDiffOn he he').1.of_le (WithTop.coe_le_coe.2 le_top)
  maps := fun y hy => by rw [S.domain]; exact ((transition e e').map_source hy).1
  invertible := fun _ hy => transition_isInvertible he he' hy

/-- **Space-time geodesic** of the actual `C²` space-time: `I` is a nonempty open connected
parameter set and near every parameter there are an atlas chart and a parameter interval on which
the curve stays in the chart and its chart reading is an actual geodesic of that chart's `C²`
metric. -/
def IsSpacetimeGeodesic (γ : ℝ → X) (I : Set ℝ) : Prop :=
  IsOpen I ∧ IsPreconnected I ∧ I.Nonempty ∧
    ∀ t ∈ I, ∃ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (K : Set ℝ), t ∈ K ∧ K ⊆ I ∧
      (∀ s ∈ K, γ s ∈ e.source) ∧ (S.metric e he).IsGeodesic (fun s => e (γ s)) K

/-- The actual `C²` metric read in the preferred chart at `x`. -/
noncomputable def met (x : X) : LorentzMetricC2 E := S.metric (chartAt E x) (chart_mem_atlas E x)

/-- Metric pairing along `γ` of fields given in preferred charts (velocity norm:
`S.gA γ (vel γ) (vel γ) t`). -/
noncomputable def gA (γ : ℝ → X) (V W : ℝ → E) (t : ℝ) : ℝ :=
  (S.met (γ t)).g (chartAt E (γ t) (γ t)) (V t) (W t)

/-- **Maximal space-time geodesic** (same affine parameter): no space-time geodesic on a larger
parameter set extends it.  Maximality is relative to the whole of `X`. -/
def IsMaximalSpacetimeGeodesic (γ : ℝ → X) (I : Set ℝ) : Prop :=
  S.IsSpacetimeGeodesic γ I ∧ ∀ (γ' : ℝ → X) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → I ⊆ J →
    EqOn γ γ' I → J ⊆ I

end LorentzSpacetimeC2

end SingularityLab.Geometry
