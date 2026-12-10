import SingularityLab.Geometry.C2FlowDefs
import SingularityLab.Geometry.C2TwoChartFlowDefs

/-!
# SG-21 C1: the complete expected targets as transparent named propositions

Written and type-checked **before** any SG-21 main proof (contract §7).  Every target is a plain
`Prop` built only from the actual inputs/constructions (`LorentzMetricC2` with its constructed
`Γ`, `covD`, `IsGeodesic`, `IsJacobiField`, spray `geodesicField`; `LorentzSpacetimeC2` with its
chart metrics, `trD`, `rep`, `vel`, `gA`, `transition`, `IsSpacetimeGeodesic`, the SG-20
`covDA`/`IsJacobiAlong`/`jacobiMatA`/`jacobiMatA'`; the SG-21 input definitions of `C2FlowDefs`
(`phaseDom`, `IsC1PhaseFlow`, `initDeriv`, `varPos`, `varVel`, `phaseCurve`, `phaseRead`,
`varField`); the SG-19/20 two-chart object `TwoChart.S` with its fields and the SG-21 control
families of `C2TwoChartFlowDefs`) and ordinary mathematics.  No target refers to a not-yet-existing
theorem; nothing here is a proof (no placeholder, no assumed "result" field).  The final expected
harness (`audit/SG21Expected.lean`) must prove each proposition below, exactly as stated, by the
production theorems.

The flow existence is always an asserted `∃ ε V Φ` (never an input): `IsC1PhaseFlow` only records
the data/spray equation/common `C¹` of the constructed `Φ`; the variational equation, the
derivative decomposition, the Jacobi identification and the uniqueness are separate conclusions.

* §3/§4 `SprayDerivative`, `LocalPhaseFlow` (any `C²` chart metric, any `t₀`, any initial datum).
* §5.2 (chart level) `ChartVariation`.
* §5.1 `PhaseChart`; §5.2 `VariationJacobi`; §5.3 `JacobiRealization` (any `LorentzSpacetimeC2`).
* §6 controls on `TwoChart.S`: `ControlPosition`, `ControlCorrection`, `ControlVelocity`,
  `NegativeSpray`, `NegativeLinear`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG21Spec

open ContinuousLinearMap Filter Topology Set Manifold

/-! ### §3–§5 general targets -/

section General

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- §4 the actual derivative of the actual spray `G(x,v) = (v, −Γ x v v)` on `W = U × E`:
`DG(x,v)(j,w) = (w, −DΓ(x)[j](v,v) − Γ(x)(w,v) − Γ(x)(v,w))` (only `Γ ∈ C¹`). -/
def SprayDerivative : Prop :=
  ∀ (M : LorentzMetricC2 E) (x : E), x ∈ M.U → ∀ v : E,
    HasFDerivAt M.geodesicField (fderiv ℝ M.geodesicField (x, v)) (x, v) ∧
    ∀ j w : E, fderiv ℝ M.geodesicField (x, v) (j, w) =
      (w, -(fderiv ℝ M.Γ x j v v) - M.Γ x w v - M.Γ x v w)

/-- §3–§4 **common local `C¹` phase flow** of the actual spray of any `C²` chart metric, around any
initial datum `z₀ ∈ W` and any initial time `t₀`: a common open `V ∋ z₀` and a common time interval
`I = (t₀−ε, t₀+ε)` with `IsC1PhaseFlow` (initial value, values in `W`, actual spray equation,
common `C¹` of the full phase map on `I × V`); uniqueness on the whole common open interval for
every solution of the same spray equation with the same initial value; position is an actual
geodesic with velocity its actual derivative; the actual initial-value derivative
`Y = initDeriv Φ` of the same `Φ` is a genuine Fréchet derivative, continuous on `I × V`,
`Y(t₀) = Id`, solves `Y′h = DG(Φ)(Yh)`; and the joint derivative splits as
`DΦ(t,z)(δ,h) = δ • G(Φ(t,z)) + Y(t,z)h`. -/
def LocalPhaseFlow : Prop :=
  ∀ (M : LorentzMetricC2 E) (t₀ : ℝ) (z₀ : E × E), z₀ ∈ M.phaseDom →
    ∃ (ε : ℝ) (V : Set (E × E)) (Φ : ℝ × (E × E) → E × E),
      M.IsC1PhaseFlow t₀ ε V Φ ∧ z₀ ∈ V ∧
      (∀ z ∈ V, ∀ (σ : ℝ → E × E) (J : Set ℝ), IsOpen J → IsPreconnected J → t₀ ∈ J →
        σ t₀ = z → (∀ t ∈ J, HasDerivAt σ (M.geodesicField (σ t)) t) →
        EqOn σ (fun t => Φ (t, z)) (J ∩ Ioo (t₀ - ε) (t₀ + ε))) ∧
      (∀ z ∈ V, M.IsGeodesic (fun t => (Φ (t, z)).1) (Ioo (t₀ - ε) (t₀ + ε)) ∧
        ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), deriv (fun τ => (Φ (τ, z)).1) t = (Φ (t, z)).2) ∧
      (∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
        HasFDerivAt (fun q => Φ (t, q)) (initDeriv Φ t z) z) ∧
      ContinuousOn (fun p : ℝ × (E × E) => initDeriv Φ p.1 p.2) (Ioo (t₀ - ε) (t₀ + ε) ×ˢ V) ∧
      (∀ z ∈ V, initDeriv Φ t₀ z = ContinuousLinearMap.id ℝ (E × E)) ∧
      (∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), ∀ h : E × E,
        HasDerivAt (fun τ => initDeriv Φ τ z h)
          (fderiv ℝ M.geodesicField (Φ (t, z)) (initDeriv Φ t z h)) t) ∧
      (∀ p ∈ Ioo (t₀ - ε) (t₀ + ε) ×ˢ V, HasFDerivAt Φ (fderiv ℝ Φ p) p ∧
        ∀ (δ : ℝ) (h : E × E),
          fderiv ℝ Φ p (δ, h) = δ • M.geodesicField (Φ p) + initDeriv Φ p.1 p.2 h)

/-- §5.2 (chart level) for the same kind of constructed flow: every `C¹` curve of initial data
`zc` into `V` gives slices that are actual geodesics on the **same** interval, a jointly `C¹`
family `(s,t) ↦ Φ(t, zc s)`, and its actual parameter derivatives `W = varPos`, `Z = varVel`
equal `Y(t, zc 0)(zc′ 0)` and satisfy `W′ = Z`,
`Z′ = −DΓ[W](v,v) − Γ(Z,v) − Γ(v,Z)`, `D_tW = Z + Γ(v,W)`, the Jacobi equation, with data
`W(t₀) = j`, `D_tW(t₀) = w + Γ(x₀)(v₀,j)` where `zc′(0) = (j,w)`. -/
def ChartVariation : Prop :=
  ∀ (M : LorentzMetricC2 E) (t₀ : ℝ) (z₀ : E × E), z₀ ∈ M.phaseDom →
    ∃ (ε : ℝ) (V : Set (E × E)) (Φ : ℝ × (E × E) → E × E),
      M.IsC1PhaseFlow t₀ ε V Φ ∧ z₀ ∈ V ∧
      ∀ (zc : ℝ → E × E) (δ : ℝ), 0 < δ → (∀ s ∈ Ioo (-δ) δ, zc s ∈ V) →
        ContDiffOn ℝ 1 zc (Ioo (-δ) δ) →
        (∀ s ∈ Ioo (-δ) δ, M.IsGeodesic (fun t => (Φ (t, zc s)).1) (Ioo (t₀ - ε) (t₀ + ε))) ∧
        ContDiffOn ℝ 1 (fun q : ℝ × ℝ => Φ (q.2, zc q.1))
          (Ioo (-δ) δ ×ˢ Ioo (t₀ - ε) (t₀ + ε)) ∧
        (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
          (varPos Φ zc t, varVel Φ zc t) = initDeriv Φ t (zc 0) (deriv zc 0) ∧
          HasDerivAt (varPos Φ zc) (varVel Φ zc t) t ∧
          HasDerivAt (varVel Φ zc)
            (-(fderiv ℝ M.Γ (Φ (t, zc 0)).1 (varPos Φ zc t) (Φ (t, zc 0)).2 (Φ (t, zc 0)).2) -
              M.Γ (Φ (t, zc 0)).1 (varVel Φ zc t) (Φ (t, zc 0)).2 -
              M.Γ (Φ (t, zc 0)).1 (Φ (t, zc 0)).2 (varVel Φ zc t)) t ∧
          M.covD (fun τ => (Φ (τ, zc 0)).1) (varPos Φ zc) t =
            varVel Φ zc t + M.Γ (Φ (t, zc 0)).1 (Φ (t, zc 0)).2 (varPos Φ zc t)) ∧
        M.IsJacobiField (fun τ => (Φ (τ, zc 0)).1) (varPos Φ zc) (Ioo (t₀ - ε) (t₀ + ε)) ∧
        varPos Φ zc t₀ = (deriv zc 0).1 ∧
        M.covD (fun τ => (Φ (τ, zc 0)).1) (varPos Φ zc) t₀ =
          (deriv zc 0).2 + M.Γ (zc 0).1 (zc 0).2 (deriv zc 0).1

variable {E}
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- §5.1 actual `X`-valued families of a chart phase flow, for **any** input atlas chart `e` and
any datum with base point in `e.target`: every slice `phaseCurve e Φ z` is an actual space-time
geodesic on the common interval, stays in `e.source` with chart reading `(Φ(t,z)).1`, starts at
`e.symm z.1` with velocity `z.2` transported by the actual `trD` to the preferred chart; and in
**any** output atlas chart `e'`, near every point of the box mapped into `e'.source`, the actual
phase reading is jointly `C¹` in `(t,z)` and equals the actual transition of the chart phase. -/
def PhaseChart (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (t₀ : ℝ) (z₀ : E × E), z₀.1 ∈ e.target →
    ∃ (ε : ℝ) (V : Set (E × E)) (Φ : ℝ × (E × E) → E × E),
      (S.metric e he).IsC1PhaseFlow t₀ ε V Φ ∧ z₀ ∈ V ∧
      (∀ z ∈ V, S.IsSpacetimeGeodesic (phaseCurve e Φ z) (Ioo (t₀ - ε) (t₀ + ε)) ∧
        (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
          phaseCurve e Φ z t ∈ e.source ∧ e (phaseCurve e Φ z t) = (Φ (t, z)).1) ∧
        phaseCurve e Φ z t₀ = e.symm z.1 ∧
        vel (E := E) (phaseCurve e Φ z) t₀ = trD e (chartAt E (e.symm z.1)) (e.symm z.1) z.2) ∧
      ∀ (e' : OpenPartialHomeomorph X E), e' ∈ atlas E X →
        ∀ p ∈ Ioo (t₀ - ε) (t₀ + ε) ×ˢ V, phaseCurve e Φ p.2 p.1 ∈ e'.source →
          ContDiffAt ℝ 1 (fun q : ℝ × (E × E) => phaseRead e' (phaseCurve e Φ) q.2 q.1) p ∧
          phaseRead e' (phaseCurve e Φ) p.2 p.1 =
            (transition e e' (Φ p).1, fderiv ℝ (transition e e') (Φ p).1 (Φ p).2)

/-- §5.2 actual variations in `X`: for any input atlas chart `e` and the constructed flow, every
`C¹` curve of initial data `zc` into `V` gives an actual family `F s = phaseCurve e Φ (zc s)` of
space-time geodesics on the same interval whose actual variation field `J = varField F` is an
SG-20 Jacobi field along `γ = F 0`; its chart-`e` reading is `W = varPos` and that of `D_tJ` is
`Z + Γ(v,W)`; at `t₀` they are `j` and `w + Γ(x₀)(v₀,j)` (`zc′ 0 = (j,w)`), transported to any
atlas chart `e'` by the actual `trD`. -/
def VariationJacobi (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (t₀ : ℝ) (z₀ : E × E), z₀.1 ∈ e.target →
    ∃ (ε : ℝ) (V : Set (E × E)) (Φ : ℝ × (E × E) → E × E),
      (S.metric e he).IsC1PhaseFlow t₀ ε V Φ ∧ z₀ ∈ V ∧
      ∀ (zc : ℝ → E × E) (δ : ℝ), 0 < δ → (∀ s ∈ Ioo (-δ) δ, zc s ∈ V) →
        ContDiffOn ℝ 1 zc (Ioo (-δ) δ) →
        (∀ s ∈ Ioo (-δ) δ,
          S.IsSpacetimeGeodesic (phaseCurve e Φ (zc s)) (Ioo (t₀ - ε) (t₀ + ε))) ∧
        S.IsJacobiAlong (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s))
          (Ioo (t₀ - ε) (t₀ + ε)) ∧
        (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
          rep e (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s)) t =
            varPos Φ zc t ∧
          rep e (phaseCurve e Φ (zc 0))
              (S.covDA (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s))) t =
            varVel Φ zc t + (S.metric e he).Γ (Φ (t, zc 0)).1 (Φ (t, zc 0)).2 (varPos Φ zc t)) ∧
        rep e (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s)) t₀ =
          (deriv zc 0).1 ∧
        rep e (phaseCurve e Φ (zc 0))
            (S.covDA (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s))) t₀ =
          (deriv zc 0).2 + (S.metric e he).Γ (zc 0).1 (zc 0).2 (deriv zc 0).1 ∧
        ∀ (e' : OpenPartialHomeomorph X E), e' ∈ atlas E X →
          phaseCurve e Φ (zc 0) t₀ ∈ e'.source →
          rep e' (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s)) t₀ =
            trD e e' (phaseCurve e Φ (zc 0) t₀) (deriv zc 0).1 ∧
          rep e' (phaseCurve e Φ (zc 0))
              (S.covDA (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s))) t₀ =
            trD e e' (phaseCurve e Φ (zc 0) t₀)
              ((deriv zc 0).2 + (S.metric e he).Γ (zc 0).1 (zc 0).2 (deriv zc 0).1)

/-- §5.3 **local realization of any given Jacobi field** along any space-time geodesic at any
`t₀ ∈ I`: in the preferred chart `e₀ = chartAt (γ t₀)` with `x₀ = e₀(γ t₀)`,
`v₀ = (e₀∘γ)′(t₀)`, `j = J t₀`, `p = D_tJ(t₀)`, an actual family `F` with initial chart data
`(x₀ + s j, v₀ + s (p − Γ(x₀)(v₀,j)))`, all slices `|s| < δ` actual space-time geodesics on the
common `I′ = (t₀−ε, t₀+ε) ⊆ I`, staying in `e₀.source`, jointly `C¹` phase reading in `e₀`,
`F 0 = γ`, actual `∂_sF(0,·) = J` and equal actual covariant derivative on all of `I′`. -/
def JacobiRealization (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (γ : ℝ → X) (I : Set ℝ) (t₀ : ℝ) (J : ℝ → E), S.IsSpacetimeGeodesic γ I → t₀ ∈ I →
    S.IsJacobiAlong γ J I →
    ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), Ioo (t₀ - ε) (t₀ + ε) ⊆ I ∧ ∃ F : ℝ → ℝ → X,
      (∀ s ∈ Ioo (-δ) δ, S.IsSpacetimeGeodesic (F s) (Ioo (t₀ - ε) (t₀ + ε))) ∧
      (∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), F s t ∈ (chartAt E (γ t₀)).source) ∧
      (∀ s ∈ Ioo (-δ) δ,
        chartAt E (γ t₀) (F s t₀) = chartAt E (γ t₀) (γ t₀) + s • J t₀ ∧
        deriv (fun t => chartAt E (γ t₀) (F s t)) t₀ =
          deriv (fun t => chartAt E (γ t₀) (γ t)) t₀ +
            s • (S.covDA γ J t₀ - (S.met (γ t₀)).Γ (chartAt E (γ t₀) (γ t₀))
              (deriv (fun t => chartAt E (γ t₀) (γ t)) t₀) (J t₀))) ∧
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ => phaseRead (chartAt E (γ t₀)) F q.1 q.2)
        (Ioo (-δ) δ ×ˢ Ioo (t₀ - ε) (t₀ + ε)) ∧
      (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), F 0 t = γ t) ∧
      S.IsJacobiAlong γ (varField F) (Ioo (t₀ - ε) (t₀ + ε)) ∧
      (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), varField F t = J t) ∧
      (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), S.covDA γ (varField F) t = S.covDA γ J t)

end General

/-! ### §6 controls on the SG-19/20 strict two-chart space-time -/

section Control

open TwoChart

/-- §6.1 position variations: the actual timelike / nonzero null translation families are actual
space-time geodesic families on `ℝ` (central curves `gamma`, `gammaN`); their actual variation
fields are the SG-20 `tJ`, `nJ` (physical `e₁`), Jacobi, with actual covariant derivative physical
`(a′/a)e₁`; their left/right phase readings are explicit and related by the actual transition;
and they coincide with the general `eMinus` chart phase-flow families of the physical data
`zT s = (s e₁, e₀)`, `zN s = (s e₁, e₀+e₂)` on a common small box, whose actual initial-value
derivative maps `(e₁, 0)` to `(e₁, 0)` and whose actual variation fields are `tJ`, `nJ`. -/
def ControlPosition : Prop :=
  (∀ s : ℝ, S.IsSpacetimeGeodesic (famT s) univ) ∧
  (∀ s : ℝ, S.IsSpacetimeGeodesic (famN s) univ) ∧
  famT 0 = gamma ∧ famN 0 = gammaN ∧
  (∀ s t : ℝ, S.gA (famT s) (vel (famT s)) (vel (famT s)) t = -1) ∧
  (∀ s t : ℝ, S.gA (famN s) (vel (famN s)) (vel (famN s)) t = 0 ∧ vel (E := E4) (famN s) t ≠ 0) ∧
  (∀ t : ℝ, varField famT t = tJ t) ∧ (∀ t : ℝ, varField famN t = nJ t) ∧
  S.IsJacobiAlong gamma (varField famT) univ ∧ S.IsJacobiAlong gammaN (varField famN) univ ∧
  (∀ t : ℝ, S.covDA gamma (varField famT) t =
    physField gamma (fun r => (StrictC2.da r / StrictC2.a r) • StrictC2.ev 1) t) ∧
  (∀ t : ℝ, S.covDA gammaN (varField famN) t =
    physField gammaN (fun r => (StrictC2.da r / StrictC2.a r) • StrictC2.ev 1) t) ∧
  (∀ s t : ℝ, t < 1 →
    phaseRead eMinus famT s t = (t • StrictC2.ev 0 + s • StrictC2.ev 1, StrictC2.ev 0)) ∧
  (∀ s t : ℝ, -1 < t → phaseRead ePlus famT s t =
    (t • StrictC2.ev 0 + (s + t ^ 2) • StrictC2.ev 1, StrictC2.ev 0 + (2 * t) • StrictC2.ev 1)) ∧
  (∀ s t : ℝ, t < 1 → phaseRead eMinus famN s t =
    (t • (StrictC2.ev 0 + StrictC2.ev 2) + s • StrictC2.ev 1, StrictC2.ev 0 + StrictC2.ev 2)) ∧
  (∀ s t : ℝ, -1 < t → phaseRead ePlus famN s t =
    (t • (StrictC2.ev 0 + StrictC2.ev 2) + (s + t ^ 2) • StrictC2.ev 1,
      StrictC2.ev 0 + StrictC2.ev 2 + (2 * t) • StrictC2.ev 1)) ∧
  (∀ s t : ℝ, -1 < t → t < 1 →
    phaseRead ePlus famT s t = (transition eMinus ePlus (phaseRead eMinus famT s t).1,
      fderiv ℝ (transition eMinus ePlus) (phaseRead eMinus famT s t).1
        (phaseRead eMinus famT s t).2) ∧
    phaseRead ePlus famN s t = (transition eMinus ePlus (phaseRead eMinus famN s t).1,
      fderiv ℝ (transition eMinus ePlus) (phaseRead eMinus famN s t).1
        (phaseRead eMinus famN s t).2)) ∧
  (∃ (ε δ : ℝ) (V : Set (E4 × E4)) (Φ : ℝ × (E4 × E4) → E4 × E4),
    (S.metric eMinus eMinus_mem).IsC1PhaseFlow 0 ε V Φ ∧ 0 < δ ∧
    (∀ s ∈ Ioo (-δ) δ, zT s ∈ V) ∧
    (∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Ioo (-ε) ε, phaseCurve eMinus Φ (zT s) t = famT s t) ∧
    (∀ t ∈ Ioo (-ε) ε, initDeriv Φ t (zT 0) (StrictC2.ev 1, 0) = (StrictC2.ev 1, 0)) ∧
    ∀ t ∈ Ioo (-ε) ε, varField (fun s => phaseCurve eMinus Φ (zT s)) t = tJ t) ∧
  (∃ (ε δ : ℝ) (V : Set (E4 × E4)) (Φ : ℝ × (E4 × E4) → E4 × E4),
    (S.metric eMinus eMinus_mem).IsC1PhaseFlow 0 ε V Φ ∧ 0 < δ ∧
    (∀ s ∈ Ioo (-δ) δ, zN s ∈ V) ∧
    (∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Ioo (-ε) ε, phaseCurve eMinus Φ (zN s) t = famN s t) ∧
    (∀ t ∈ Ioo (-ε) ε, initDeriv Φ t (zN 0) (StrictC2.ev 1, 0) = (StrictC2.ev 1, 0)) ∧
    ∀ t ∈ Ioo (-ε) ε, varField (fun s => phaseCurve eMinus Φ (zN s)) t = nJ t)

/-- §6.1 the connection correction at physical `t₀ = 1` (preferred chart `ePlus`): for the same
position family, `j = e₁`, the actual coordinate velocity parameter derivative is `w = 0`, the
actual `D_tJ(1)` is `(3/2)e₁`, and the actual `ePlus` Christoffel term `Γ(x₀)(v₀,j) = (3/2)e₁`
accounts for the whole difference `p = w + Γ(x₀)(v₀,j) ≠ w`. -/
def ControlCorrection : Prop :=
  chartAt E4 (gamma 1) = ePlus ∧
  ePlus (gamma 1) = StrictC2.ev 0 + StrictC2.ev 1 ∧
  deriv (fun τ => ePlus (gamma τ)) 1 = StrictC2.ev 0 + (2 : ℝ) • StrictC2.ev 1 ∧
  deriv (fun s => ePlus (famT s 1)) 0 = StrictC2.ev 1 ∧
  deriv (fun s => deriv (fun τ => ePlus (famT s τ)) 1) 0 = 0 ∧
  S.covDA gamma (varField famT) 1 = (3 / 2 : ℝ) • StrictC2.ev 1 ∧
  (S.metric ePlus ePlus_mem).Γ (ePlus (gamma 1)) (deriv (fun τ => ePlus (gamma τ)) 1)
    (StrictC2.ev 1) = (3 / 2 : ℝ) • StrictC2.ev 1 ∧
  S.covDA gamma (varField famT) 1 =
    deriv (fun s => deriv (fun τ => ePlus (famT s τ)) 1) 0 +
      (S.metric ePlus ePlus_mem).Γ (ePlus (gamma 1)) (deriv (fun τ => ePlus (gamma τ)) 1)
        (deriv (fun s => ePlus (famT s 1)) 0) ∧
  S.covDA gamma (varField famT) 1 ≠ deriv (fun s => deriv (fun τ => ePlus (famT s τ)) 1) 0

/-- §6.2 velocity variation: `B = ∫₀ a⁻²` (`B(0) = 0`, `B′ = a⁻²`, continuous, `a⁻²` interval
integrable, `B > 0` for `t > 0`); the physical field `B e₁` is an actual Jacobi field along
`gamma` with `D_t` physical `(a⁻² + (a′/a)B)e₁`; and the general `eMinus` chart phase flow of the
physical data `zV s = (0, e₀ + s e₁)` gives an actual geodesic family on a common interval with
central curve `gamma`, actual parameter derivatives `W = B e₁`, `Z = a⁻² e₁` (equivalently the
actual initial-value derivative maps `(0, e₁)` to `(B e₁, a⁻² e₁)`), actual variation
field `B e₁` (Jacobi, data `(0, e₁)`, nonzero for small `t > 0`) and actual matrix column
`A = aB`, `P = a′B + 1/a` against the existing parallel frame `tFrame`. -/
def ControlVelocity : Prop :=
  Bint 0 = 0 ∧ (∀ t : ℝ, HasDerivAt Bint ((StrictC2.a t ^ 2)⁻¹) t) ∧ Continuous Bint ∧
  (∀ u v : ℝ, IntervalIntegrable (fun r => (StrictC2.a r ^ 2)⁻¹) MeasureTheory.volume u v) ∧
  (∀ t : ℝ, 0 < t → 0 < Bint t) ∧
  S.IsJacobiAlong gamma (physField gamma (fun r => Bint r • StrictC2.ev 1)) univ ∧
  (∀ t : ℝ, S.covDA gamma (physField gamma (fun r => Bint r • StrictC2.ev 1)) t =
    physField gamma
      (fun r => ((StrictC2.a r ^ 2)⁻¹ + StrictC2.da r / StrictC2.a r * Bint r) • StrictC2.ev 1) t) ∧
  ∃ (ε δ : ℝ) (V : Set (E4 × E4)) (Φ : ℝ × (E4 × E4) → E4 × E4),
    (S.metric eMinus eMinus_mem).IsC1PhaseFlow 0 ε V Φ ∧ 0 < δ ∧
    (∀ s ∈ Ioo (-δ) δ, zV s ∈ V) ∧
    (∀ s ∈ Ioo (-δ) δ, S.IsSpacetimeGeodesic (phaseCurve eMinus Φ (zV s)) (Ioo (-ε) ε)) ∧
    (∀ t ∈ Ioo (-ε) ε, phaseCurve eMinus Φ (zV 0) t = gamma t) ∧
    (∀ t ∈ Ioo (-ε) ε,
      varPos Φ zV t = Bint t • StrictC2.ev 1 ∧ varVel Φ zV t = (StrictC2.a t ^ 2)⁻¹ • StrictC2.ev 1 ∧
      initDeriv Φ t (zV 0) (0, StrictC2.ev 1) =
        (Bint t • StrictC2.ev 1, (StrictC2.a t ^ 2)⁻¹ • StrictC2.ev 1)) ∧
    (∀ t ∈ Ioo (-ε) ε, varField (fun s => phaseCurve eMinus Φ (zV s)) t =
      physField gamma (fun r => Bint r • StrictC2.ev 1) t) ∧
    S.IsJacobiAlong gamma (varField fun s => phaseCurve eMinus Φ (zV s)) (Ioo (-ε) ε) ∧
    (∀ t ∈ Ioo (-ε) ε, S.covDA gamma (varField fun s => phaseCurve eMinus Φ (zV s)) t =
      physField gamma
        (fun r => ((StrictC2.a r ^ 2)⁻¹ + StrictC2.da r / StrictC2.a r * Bint r) • StrictC2.ev 1) t) ∧
    varField (E := E4) (fun s => phaseCurve eMinus Φ (zV s)) 0 = 0 ∧
    S.covDA gamma (varField fun s => phaseCurve eMinus Φ (zV s)) 0 = StrictC2.ev 1 ∧
    (∀ t ∈ Ioo (-ε) ε, 0 < t → varField (E := E4) (fun s => phaseCurve eMinus Φ (zV s)) t ≠ 0) ∧
    (∀ t ∈ Ioo (-ε) ε, ∀ i : Fin 3,
      S.jacobiMatA gamma tFrame (fun _ => varField fun s => phaseCurve eMinus Φ (zV s)) t i 0 =
        (if i = 0 then StrictC2.a t * Bint t else 0) ∧
      S.jacobiMatA' gamma tFrame (fun _ => varField fun s => phaseCurve eMinus Φ (zV s)) t i 0 =
        (if i = 0 then StrictC2.da t * Bint t + (StrictC2.a t)⁻¹ else 0))

/-- §6.3 (1) negative control: the actual spray of the same strict metric (`eMinus` chart) has
velocity-time component `−a a′ = −3t|t| − 3t⁵` along `(t e₀, e₁)`, whose derivative
`−6|t| − 15t⁴` is not differentiable at `0`; the actual spray is `C¹` but not `C²` at `(0, e₁)`. -/
def NegativeSpray : Prop :=
  (∀ t : ℝ, ((S.metric eMinus eMinus_mem).geodesicField (t • StrictC2.ev 0, StrictC2.ev 1)).2 0 =
    -(3 * t * |t|) - 3 * t ^ 5) ∧
  (∀ t : ℝ, HasDerivAt
    (fun r : ℝ => ((S.metric eMinus eMinus_mem).geodesicField (r • StrictC2.ev 0, StrictC2.ev 1)).2 0)
    (-(6 * |t|) - 15 * t ^ 4) t) ∧
  ¬ DifferentiableAt ℝ (fun t : ℝ => -(6 * |t|) - 15 * t ^ 4) 0 ∧
  ContDiffAt ℝ 1 (S.metric eMinus eMinus_mem).geodesicField (0, StrictC2.ev 1) ∧
  ¬ ContDiffAt ℝ 2 (S.metric eMinus eMinus_mem).geodesicField (0, StrictC2.ev 1)

/-- §6.3 (2) negative control: the linear candidate `L(s,t) = t e₀ + s B(t) e₁` has the right
central curve and the right central first-order field (`B e₁`), but for `s ≠ 0` its actual
time-component geodesic residual in `eMinus` is `s² a′/a³ > 0` at small `t > 0`, so no slice
`s ≠ 0` is an actual space-time geodesic on any parameter set meeting `(0,1)`. -/
def NegativeLinear : Prop :=
  famL 0 = gamma ∧
  (∀ t : ℝ, varField famL t = physField gamma (fun r => Bint r • StrictC2.ev 1) t) ∧
  (∀ s t : ℝ, t < 1 → eMinus (famL s t) = t • StrictC2.ev 0 + (s * Bint t) • StrictC2.ev 1) ∧
  (∀ s t : ℝ, t < 1 →
    (deriv (deriv (fun τ => eMinus (famL s τ))) t +
      (S.metric eMinus eMinus_mem).Γ (eMinus (famL s t)) (deriv (fun τ => eMinus (famL s τ)) t)
        (deriv (fun τ => eMinus (famL s τ)) t)) 0 =
      s ^ 2 * StrictC2.da t / StrictC2.a t ^ 3) ∧
  (∀ s t : ℝ, s ≠ 0 → 0 < t → 0 < s ^ 2 * StrictC2.da t / StrictC2.a t ^ 3) ∧
  (∀ s : ℝ, s ≠ 0 → ∀ J : Set ℝ, (J ∩ Ioo 0 1).Nonempty → ¬ S.IsSpacetimeGeodesic (famL s) J)

end Control

end SG21Spec

end SingularityLab.Geometry
