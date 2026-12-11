import SingularityLab.Geometry.C2SpacetimeDefs
import SingularityLab.Geometry.C2SpacetimeBridgeDefs
import SingularityLab.Geometry.C2TwoChartDefs
import SingularityLab.Geometry.AlongODE
import SingularityLab.Geometry.C3ShearStrict
import SingularityLab.Geometry.C3ShearFlat

/-!
# SG-19 C1: the complete expected targets as transparent named propositions

Written and type-checked **before** any SG-19 main proof (contract §6).  Every target is a plain
`Prop` built only from the actual inputs/constructions (`LorentzSpacetimeC2`, its chart metrics,
`transition`, `vel`, `gA`, `IsSpacetimeGeodesic`, `IsMaximalSpacetimeGeodesic`, the one-way lowering
`LorentzSpacetime.toC2`, the explicit two-chart object `TwoChart.S`, the frozen SG-18 shear controls)
and ordinary mathematics.  No target refers to a not-yet-existing theorem, and nothing here is a
proof: no `sorry`, `axiom`, `True` placeholder or "result" field.  The final expected harness
(`audit/SG19Expected.lean`) must prove each proposition below, exactly as stated, by the production
theorems.

* P0 (SG-18 control completion, new file, frozen SG-18 sources untouched):
  `StrictUnitNorm`, `FlatGammaNonzero`.
* §4 general (any finite-dimensional `E`, any `X`, any `S : LorentzSpacetimeC2 E X`):
  `MetricGerm`, `Transition`, `ChartIndependence`, `Velocity`, `VelocityNorm`, `LocalExistence`,
  `GlobalUniqueness`, `MaximalExtension`; §4.6 `OldBridge`.
* §5 control (`TwoChart`): `ControlAtlas`, `ControlMetric`, `ControlCurve`, `ControlMaximal`,
  `ControlChartBoundary`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG19Spec

open ContinuousLinearMap Filter Topology Set Manifold

/-! ### P0: SG-18 control completion -/

/-- The SG-18 strict control curve is **unit** timelike for the actual pulled-back strict metric. -/
def StrictUnitNorm : Prop :=
  ∀ s : ℝ, ShearStrict.chart.pullback.g (Shear.c s) (deriv Shear.c s) (deriv Shear.c s) = -1

/-- The actual pulled-back flat connection is nonzero at `e₀` (non-tensorial transformation). -/
def FlatGammaNonzero : Prop :=
  ShearFlat.chart.pullback.Γ (Shear.ev 0) (Shear.ev 0) (Shear.ev 0) ≠ 0

/-! ### §4 general targets -/

section General

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- §4.1 metric germ: equal `C²` metrics on an open set have equal actual `Γ`, Riemann, Ricci
there, and geodesics inside the set transfer. -/
def MetricGerm : Prop :=
  ∀ (M₁ M₂ : LorentzMetricC2 E) (W : Set E), IsOpen W → EqOn M₁.g M₂.g W →
    (∀ x ∈ W, M₁.Γ x = M₂.Γ x) ∧
    (∀ x ∈ W, ∀ u v w : E, M₁.riem x u v w = M₂.riem x u v w) ∧
    (∀ x ∈ W, ∀ v w : E, M₁.ricci x v w = M₂.ricci x v w) ∧
    (∀ (γ : ℝ → E) (I : Set ℝ), M₁.IsGeodesic γ I → (∀ t ∈ I, γ t ∈ W) → W ⊆ M₂.U →
      M₂.IsGeodesic γ I)

variable {E}
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- §4.1 overlap laws between any two atlas charts via the actual transition `ChartMapC3`:
pullback = chart metric on the overlap, actual non-tensorial `Γ` law, geodesic transport, Riemann
and Ricci tensor laws. -/
def Transition (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (e' : OpenPartialHomeomorph X E)
    (he' : e' ∈ atlas E X),
    EqOn (S.transitionChart he he').pullback.g (S.metric e he).g (transition e e').source ∧
    (∀ y ∈ (transition e e').source, ∀ u v : E,
      fderiv ℝ (transition e e') y ((S.metric e he).Γ y u v) =
        fderiv ℝ (fderiv ℝ (transition e e')) y u v +
          (S.metric e' he').Γ (transition e e' y) (fderiv ℝ (transition e e') y u)
            (fderiv ℝ (transition e e') y v)) ∧
    (∀ (c : ℝ → E) (J : Set ℝ), (S.metric e he).IsGeodesic c J →
      (∀ t ∈ J, c t ∈ (transition e e').source) →
      (S.metric e' he').IsGeodesic (fun t => transition e e' (c t)) J) ∧
    (∀ y ∈ (transition e e').source, ∀ u v w : E,
      fderiv ℝ (transition e e') y ((S.metric e he).riem y u v w) =
        (S.metric e' he').riem (transition e e' y) (fderiv ℝ (transition e e') y u)
          (fderiv ℝ (transition e e') y v) (fderiv ℝ (transition e e') y w)) ∧
    (∀ y ∈ (transition e e').source, ∀ v w : E,
      (S.metric e he).ricci y v w =
        (S.metric e' he').ricci (transition e e' y) (fderiv ℝ (transition e e') y v)
          (fderiv ℝ (transition e e') y w))

/-- §4.1 chart independence: a space-time geodesic is an actual chart geodesic in every atlas
chart on every nonempty open connected subinterval mapped into that chart. -/
def ChartIndependence (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (γ : ℝ → X) (I : Set ℝ), S.IsSpacetimeGeodesic γ I →
    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (J : Set ℝ), IsOpen J →
      IsPreconnected J → J.Nonempty → J ⊆ I → (∀ s ∈ J, γ s ∈ e.source) →
        (S.metric e he).IsGeodesic (fun s => e (γ s)) J

/-- §4.2 actual velocity: continuity, differentiability in every chart with the actual transition
derivative of the preferred-chart velocity, and chart-independent comparison of velocities. -/
def Velocity (S : LorentzSpacetimeC2 E X) : Prop :=
  (∀ (γ : ℝ → X) (I : Set ℝ), S.IsSpacetimeGeodesic γ I → ∀ t ∈ I,
    ContinuousAt γ t ∧
    ∀ (e : OpenPartialHomeomorph X E), e ∈ atlas E X → γ t ∈ e.source →
      HasDerivAt (fun s => e (γ s))
        (fderiv ℝ (transition (chartAt E (γ t)) e) (chartAt E (γ t) (γ t)) (vel γ t)) t) ∧
  (∀ (γ₁ γ₂ : ℝ → X) (I₁ I₂ : Set ℝ), S.IsSpacetimeGeodesic γ₁ I₁ →
    S.IsSpacetimeGeodesic γ₂ I₂ → ∀ t ∈ I₁ ∩ I₂, γ₁ t = γ₂ t →
      ∀ (e : OpenPartialHomeomorph X E), e ∈ atlas E X → γ₁ t ∈ e.source →
        (deriv (fun s => e (γ₁ s)) t = deriv (fun s => e (γ₂ s)) t ↔
          vel (E := E) γ₁ t = vel γ₂ t))

/-- §4.2 metric velocity norm: equal to the actual chart pairing of the actual coordinate velocity
in every chart, and constant on the whole (connected) parameter set of a space-time geodesic. -/
def VelocityNorm (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (γ : ℝ → X) (I : Set ℝ), S.IsSpacetimeGeodesic γ I →
    (∀ t ∈ I, ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), γ t ∈ e.source →
      S.gA γ (vel γ) (vel γ) t =
        (S.metric e he).g (e (γ t)) (deriv (fun s => e (γ s)) t) (deriv (fun s => e (γ s)) t)) ∧
    ∀ s ∈ I, ∀ t ∈ I, S.gA γ (vel γ) (vel γ) s = S.gA γ (vel γ) (vel γ) t

/-- §4.3 local existence for arbitrary initial data (including zero velocity). -/
def LocalExistence (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (p : X) (v : E) (t₀ : ℝ), ∃ ε > (0 : ℝ), ∃ γ : ℝ → X, γ t₀ = p ∧ vel γ t₀ = v ∧
    S.IsSpacetimeGeodesic γ (Ioo (t₀ - ε) (t₀ + ε))

/-- §4.4 uniqueness on the whole common parameter set (curves may leave every chart). -/
def GlobalUniqueness (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (γ₁ γ₂ : ℝ → X) (I₁ I₂ : Set ℝ) (t₀ : ℝ), S.IsSpacetimeGeodesic γ₁ I₁ →
    S.IsSpacetimeGeodesic γ₂ I₂ → t₀ ∈ I₁ → t₀ ∈ I₂ → γ₁ t₀ = γ₂ t₀ →
      vel (E := E) γ₁ t₀ = vel γ₂ t₀ →
        EqOn γ₁ γ₂ (I₁ ∩ I₂) ∧ EqOn (vel (E := E) γ₁) (vel γ₂) (I₁ ∩ I₂)

/-- §4.5 maximal extension with the same affine parameter: the domain is the union of the
parameter sets of all actual solutions with the data, it is maximal in `X`, and every solution with
the data is a restriction. -/
def MaximalExtension (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (p : X) (v : E) (t₀ : ℝ), ∃ (γ : ℝ → X) (I : Set ℝ),
    I = ⋃₀ {J | ∃ γ' : ℝ → X, S.IsSpacetimeGeodesic γ' J ∧ t₀ ∈ J ∧ γ' t₀ = p ∧
      vel (E := E) γ' t₀ = v} ∧
    t₀ ∈ I ∧ γ t₀ = p ∧ vel γ t₀ = v ∧ S.IsMaximalSpacetimeGeodesic γ I ∧
    ∀ (γ' : ℝ → X) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → t₀ ∈ J → γ' t₀ = p →
      vel (E := E) γ' t₀ = v → J ⊆ I ∧ EqOn γ' γ J

/-- §4.6 one-way consistency with the frozen smooth layer (same atlas/metric/orientation; same
geodesic and maximal predicates on the same `γ`/`I`; same metric velocity norm). -/
def OldBridge [Fact (Module.finrank ℝ E = 4)] (S : LorentzSpacetime E X) : Prop :=
  (∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
    (S.toC2.metric e he).U = (S.metric e he).U ∧ (S.toC2.metric e he).g = (S.metric e he).g ∧
      S.toC2.timeField e he = S.timeField e he) ∧
  (∀ (γ : ℝ → X) (I : Set ℝ), S.toC2.IsSpacetimeGeodesic γ I ↔ S.IsSpacetimeGeodesic γ I) ∧
  (∀ (γ : ℝ → X) (I : Set ℝ),
    S.toC2.IsMaximalSpacetimeGeodesic γ I ↔ S.IsMaximalSpacetimeGeodesic γ I) ∧
  (∀ (γ : ℝ → X) (t : ℝ), S.toC2.gA γ (vel γ) (vel γ) t = S.gA γ (vel γ) (vel γ) t)

end General

/-! ### §5 two-proper-chart control -/

section Control

open TwoChart

/-- §5.1 the explicit atlas, its chart selection, domains and actual transitions. -/
def ControlAtlas : Prop :=
  atlas E4 Carrier = {eMinus, ePlus} ∧
  (∀ p : Carrier, chartAt E4 p = if (H p) 0 < 0 then eMinus else ePlus) ∧
  eMinus.source = {p | (H p) 0 < 1} ∧ eMinus.target = {y | y 0 < 1} ∧
  ePlus.source = {p | -1 < (H p) 0} ∧ ePlus.target = {y | -1 < y 0} ∧
  (∀ p : Carrier, eMinus p = H p) ∧ (∀ p : Carrier, ePlus p = P (H p)) ∧
  (∀ y : E4, P y = y + (y 0 ^ 2) • StrictC2.ev 1) ∧
  (transition eMinus ePlus).source = {y | -1 < y 0 ∧ y 0 < 1} ∧
  (∀ y : E4, transition eMinus ePlus y = P y) ∧ (∀ y : E4, transition ePlus eMinus y = Pinv y) ∧
  (∀ y ∈ eMinus.target, transition eMinus eMinus y = y) ∧
  (∀ y ∈ ePlus.target, transition ePlus ePlus y = y)

/-- §5.2 the same strict `C²` metric in both charts (restriction / actual `Pinv` pullback), the
`C²`-not-`C³` reading near the origin, and the transported time orientation (a constant `e₀` is
not timelike in `ePlus`). -/
def ControlMetric : Prop :=
  (S.metric eMinus eMinus_mem).U = eMinus.target ∧ (S.metric ePlus ePlus_mem).U = ePlus.target ∧
  (∀ y ∈ eMinus.target, (S.metric eMinus eMinus_mem).g y = StrictC2.metric.g y) ∧
  (∀ y ∈ ePlus.target, ∀ u v : E4, (S.metric ePlus ePlus_mem).g y u v =
    -(u 0 * v 0) + StrictC2.a (y 0) ^ 2 * ((u 1 - 2 * y 0 * u 0) * (v 1 - 2 * y 0 * v 0)) +
      u 2 * v 2 + u 3 * v 3) ∧
  ¬ ContDiffAt ℝ 3 (S.metric eMinus eMinus_mem).g 0 ∧
  (∀ y ∈ eMinus.target, S.timeField eMinus eMinus_mem y = StrictC2.ev 0) ∧
  (∀ y ∈ ePlus.target,
    S.timeField ePlus ePlus_mem y = StrictC2.ev 0 + (2 * y 0) • StrictC2.ev 1) ∧
  (∀ y ∈ ePlus.target, (S.metric ePlus ePlus_mem).g y (S.timeField ePlus ePlus_mem y)
    (S.timeField ePlus ePlus_mem y) = -1) ∧
  0 < (S.metric ePlus ePlus_mem).g (StrictC2.ev 0) (StrictC2.ev 0) (StrictC2.ev 0)

/-- §5.3 the actual cross-chart affine unit timelike geodesic `γ = H⁻¹(s e₀)` on all of `ℝ`, its
chart readings and chart-geodesic readings, the actual transition of velocities, the piecewise
preferred-chart velocity, and parameter witnesses that neither chart contains its image. -/
def ControlCurve : Prop :=
  S.IsSpacetimeGeodesic gamma univ ∧
  (∀ s : ℝ, S.gA gamma (vel gamma) (vel gamma) s = -1) ∧
  (∀ s : ℝ, s < 1 → gamma s ∈ eMinus.source ∧ eMinus (gamma s) = s • StrictC2.ev 0) ∧
  (∀ s : ℝ, -1 < s → gamma s ∈ ePlus.source ∧
    ePlus (gamma s) = s • StrictC2.ev 0 + (s ^ 2) • StrictC2.ev 1) ∧
  (S.metric eMinus eMinus_mem).IsGeodesic (fun s => eMinus (gamma s)) (Iio 1) ∧
  (S.metric ePlus ePlus_mem).IsGeodesic (fun s => ePlus (gamma s)) (Ioi (-1)) ∧
  (∀ s : ℝ, s < 1 → HasDerivAt (fun r => eMinus (gamma r)) (StrictC2.ev 0) s) ∧
  (∀ s : ℝ, -1 < s →
    HasDerivAt (fun r => ePlus (gamma r)) (StrictC2.ev 0 + (2 * s) • StrictC2.ev 1) s) ∧
  (∀ s ∈ Ioo (-1 : ℝ) 1, fderiv ℝ (transition eMinus ePlus) (eMinus (gamma s)) (StrictC2.ev 0) =
    StrictC2.ev 0 + (2 * s) • StrictC2.ev 1) ∧
  (∀ s : ℝ, vel (E := E4) gamma s =
    if s < 0 then StrictC2.ev 0 else StrictC2.ev 0 + (2 * s) • StrictC2.ev 1) ∧
  gamma 2 ∉ eMinus.source ∧ gamma (-2) ∉ ePlus.source ∧
  ¬ (range gamma ⊆ eMinus.source) ∧ ¬ (range gamma ⊆ ePlus.source)

/-- §5.3 the general maximal extension and uniqueness identify every maximal solution with the
data of `γ` at `0` with `γ` on the parameter set `univ`. -/
def ControlMaximal : Prop :=
  S.IsMaximalSpacetimeGeodesic gamma univ ∧
  (∀ (γ' : ℝ → Carrier) (I' : Set ℝ), S.IsMaximalSpacetimeGeodesic γ' I' → (0 : ℝ) ∈ I' →
    γ' 0 = gamma 0 → vel (E := E4) γ' 0 = vel gamma 0 → I' = univ ∧ EqOn γ' gamma univ) ∧
  ∃ (γm : ℝ → Carrier) (I : Set ℝ), (0 : ℝ) ∈ I ∧ γm 0 = gamma 0 ∧
    vel (E := E4) γm 0 = vel gamma 0 ∧ S.IsMaximalSpacetimeGeodesic γm I ∧
    (∀ (γ' : ℝ → Carrier) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → (0 : ℝ) ∈ J →
      γ' 0 = gamma 0 → vel (E := E4) γ' 0 = vel gamma 0 → J ⊆ I ∧ EqOn γ' γm J) ∧
    I = univ ∧ EqOn γm gamma univ

/-- §5.4 negative control: in the `eMinus` coordinate metric the same physical curve `s e₀` has
maximal coordinate domain `Iio 1` (every extension with the same parameter staying a coordinate
geodesic has domain inside `Iio 1`), while the space-time geodesic `γ` continues to all of `ℝ`. -/
def ControlChartBoundary : Prop :=
  (S.metric eMinus eMinus_mem).IsGeodesic StrictC2.gam (Iio 1) ∧
  (∀ (c : ℝ → E4) (J : Set ℝ), (S.metric eMinus eMinus_mem).IsGeodesic c J → Iio 1 ⊆ J →
    EqOn c StrictC2.gam (Iio 1) → J ⊆ Iio 1) ∧
  (∀ s : ℝ, s < 1 → eMinus (gamma s) = StrictC2.gam s) ∧
  S.IsSpacetimeGeodesic gamma univ ∧
  (∀ s : ℝ, 1 ≤ s → gamma s ∉ eMinus.source)

end Control

end SG19Spec

end SingularityLab.Geometry
