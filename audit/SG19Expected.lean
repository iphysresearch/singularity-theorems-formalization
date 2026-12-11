import SingularityLab

/-!
# SG-19: the expected targets fixed at C1, closed by the production theorems

Every `example` below has as its type **exactly** one of the named propositions of
`SingularityLab/Geometry/SG19Spec.lean`, which were written, type-checked and committed at
C1 = `74730dd67ded286d037f13cdd7dcc06b801dedbd` (2026-11-03 16:37 +08) **before** any SG-19 main
proof (`SG19Spec.lean` must be byte-identical to its C1 blob; checked by `scripts/sg19_identity.py`).
No revision of any C1 proposition was made.  Each proof is an application of production
theorems; the C1 definitions are unfolded only by definitional unfolding (`fun …`/anonymous
constructors), never weakened.

* P0 (SG-18 control completion, closed in SG-19): `StrictUnitNorm`, `FlatGammaNonzero`.
* §4 general: `MetricGerm`, `Transition`, `ChartIndependence`, `Velocity`, `VelocityNorm`,
  `LocalExistence`, `GlobalUniqueness`, `MaximalExtension`, `OldBridge`.
* §5 control: `ControlAtlas`, `ControlMetric`, `ControlCurve`, `ControlMaximal`,
  `ControlChartBoundary`.
-/

set_option linter.unusedVariables false

open Set Filter Topology Manifold

namespace SingularityLab

namespace SG19Expected

open _root_.SingularityLab.Geometry

set_option maxSynthPendingDepth 2

/-! ### P0 -/

example : SG19Spec.StrictUnitNorm := ShearStrict.g_velocity

example : SG19Spec.FlatGammaNonzero := ShearFlat.Γ_pullback_e0_ne_zero

/-! ### §4 general -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

example : SG19Spec.MetricGerm E := LorentzMetricC2.metric_germ

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

example (S : LorentzSpacetimeC2 E X) : SG19Spec.Transition S :=
  fun _ he _ he' =>
    ⟨S.transitionChart_pullback_g he he', fun _ hy u v => S.Γ_transition he he' hy u v,
      fun _ _ hc hcV => S.geodesic_transition he he' hc hcV,
      fun _ hy u v w => S.riem_transition he he' hy u v w,
      fun _ hy v w => S.ricci_transition he he' hy v w⟩

example (S : LorentzSpacetimeC2 E X) : SG19Spec.ChartIndependence S :=
  fun _ _ h _ he _ hJ hJc hJn hJI hJe => h.chart S he hJ hJc hJn hJI hJe

example (S : LorentzSpacetimeC2 E X) : SG19Spec.Velocity S :=
  ⟨fun _ _ h _ ht => ⟨h.continuousAt S ht, fun _ he hte => h.hasDerivAt_chart S ht he hte⟩,
    fun _ _ _ _ h₁ h₂ _ ht hx _ he h1e =>
      LorentzSpacetimeC2.vel_eq_iff_deriv (h₁.curveDiffAt S ht.1) (h₂.curveDiffAt S ht.2) hx he
        h1e⟩

example (S : LorentzSpacetimeC2 E X) : SG19Spec.VelocityNorm S :=
  fun _ _ h => ⟨fun _ ht _ he hte => S.gA_vel_chart (h.curveDiffAt S ht) he hte,
    fun _ hs _ ht => h.gA_vel_const S hs ht⟩

example (S : LorentzSpacetimeC2 E X) : SG19Spec.LocalExistence S :=
  S.exists_spacetimeGeodesic

example (S : LorentzSpacetimeC2 E X) : SG19Spec.GlobalUniqueness S :=
  fun _ _ _ _ _ h₁ h₂ ht₁ ht₂ hx hv => h₁.eqOn S h₂ ht₁ ht₂ hx hv

example (S : LorentzSpacetimeC2 E X) : SG19Spec.MaximalExtension S :=
  S.exists_maximal_spacetimeGeodesic

example [Fact (Module.finrank ℝ E = 4)] (S : LorentzSpacetime E X) : SG19Spec.OldBridge S :=
  S.toC2_bridge

end General

/-! ### §5 control -/

example : SG19Spec.ControlAtlas := TwoChart.control_atlas

example : SG19Spec.ControlMetric := TwoChart.control_metric

example : SG19Spec.ControlCurve := TwoChart.control_curve

example : SG19Spec.ControlMaximal := TwoChart.control_maximal

example : SG19Spec.ControlChartBoundary := TwoChart.control_chartBoundary

end SG19Expected

end SingularityLab
