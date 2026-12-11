import SingularityLab.Geometry.C2ExpDefs
import SingularityLab.Geometry.SG22Spec

/-!
# SG-26 C1 (general part): complete general targets as transparent named propositions

Written and type-checked **before** any SG-26 main proof (contract §8).  Every target is a plain
`Prop` built only from actual inputs and the pure SG-26 constructions `expCurve`, `expPoint`,
`expRead`, `endPair` (`C2ExpDefs`), together with the frozen `famC`/`domC`, `phaseRead`, `rep`,
`vel`, `varField`, `covDA`, `gA`, `IsSpacetimeGeodesic`, `IsJacobiAlong`, `transition` and the
actual chart metric `(S.metric e he).g`.  No target takes a normal neighbourhood, an
invertibility, a logarithm, a Gauss or a causal certificate as input: all such objects are
outputs.  Metric `C²`, `Γ` `C¹`, `R` continuous; the endpoint/log are only claimed `C¹`.

Property blocks (for one chart `e`, base reading `x₀ = e p`, radii `ρ`, `r`, time margin `κ`):

* `ExpDomainProps` (§4.1–4.2): `B(x₀,ρ) ⊆ e.target`; for every `x ∈ B(x₀,ρ)`, `v ∈ B(0,ρ)` and
  `t ∈ J = (−κ, 1+κ)`: `t` lies in the actual maximal domain, the curve stays in `e.source`, it
  is an actual space-time geodesic on `J` with `e`-position/velocity `(x, v)` at `0`; the phase
  reading `(t,x,v) ↦ (e(expCurve), ∂ₜ[e∘expCurve])` is jointly `C¹` and the `X`-valued position
  jointly continuous on `J × B × B`; `expRead` is jointly `C¹` on `B × B`.
* `ExpZeroProps` (§4.3–4.4): `expPoint x 0 = e.symm x`, `expRead x 0 = x`, the actual Fréchet
  derivative of `expRead` at `(x,0)` is `(ξ,η) ↦ ξ + η` (so `D_v expRead(x,0) = id`) and that of
  `endPair` is the shear `(ξ,η) ↦ (ξ, ξ+η)`, an actual continuous linear equivalence.
* `ExpLogProps` (§5): injectivity of `expRead x` on `B(0,ρ)` and an actual continuous linear
  equivalence equal to `fderiv (expRead x) v`; a two-point log `Φ` on `B(x₀,r)²` with values in
  `B(0,ρ)`, `expRead x (Φ x y) = y`, `expPoint x (Φ x y) = e.symm y`, jointly `C¹`, `Φ x x = 0`,
  the explicit local uniqueness range, and `DΦ(x,x)(ξ,η) = η − ξ`, `D_yΦ(x,x) = id`.
* `ExpRadialProps` (§6): `expCurve x v t = expPoint x (t•v)` on `[0,1]` and on a two-sided
  neighbourhood of `1` (with `t•v` still in `B(0,ρ)`), the eventual equality at `1`, and the
  radial derivative `∂ₜ[e∘expCurve](1) = D_v expRead(x,v)(v)`.
* `ExpGaussProps` (§6): the actual variation field of `s ↦ expCurve x (v + s•u)` is an actual
  Jacobi field on `J` with `e`-readings `J(0) = 0`, `D_tJ(0) = u`, `J(1) = D_v expRead(x,v)(u)`,
  velocity readings `v` at `0` and `D_v expRead(x,v)(v)` at `1`, `g(J, γ′)(t) = t·g_x(u,v)`, and the
  Gauss identity `g_{expRead x v}(D_v expRead(u), D_v expRead(v)) = g_x(u, v)` for every `u ∈ E`.

Roots: `ExpCommonDomain`, `ExpZeroSection`, `ExpTwoPointLog`, `ExpRadial`, `ExpGauss`, the main
root `UniformLocalExp` (all blocks with one `ρ, κ, r, Φ`), and `ExpChartChange` (the same actual
curve under the actual transition and its derivative).  None claims geodesic convexity of a ball,
a global inverse, causal comparison, or any part of the `C²` HP.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG26Spec

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- §4.1–4.2 **common actual domain** of the same family on `J × B(x₀,ρ) × B(0,ρ)`. -/
def ExpDomainProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E) (x₀ : E)
    (ρ κ : ℝ) : Prop :=
  Metric.ball x₀ ρ ⊆ e.target ∧
  (∀ x ∈ Metric.ball x₀ ρ, ∀ v ∈ Metric.ball (0 : E) ρ,
    (∀ t ∈ Ioo (-κ) (1 + κ), t ∈ S.domC e 0 (x, v) ∧ S.expCurve e x v t ∈ e.source) ∧
    S.IsSpacetimeGeodesic (S.expCurve e x v) (Ioo (-κ) (1 + κ)) ∧
    S.expCurve e x v 0 = e.symm x ∧
    e (S.expCurve e x v 0) = x ∧ deriv (fun τ => e (S.expCurve e x v τ)) 0 = v ∧
    S.expPoint e x v ∈ e.source) ∧
  ContDiffOn ℝ 1 (fun q : ℝ × (E × E) =>
      (e (S.expCurve e q.2.1 q.2.2 q.1), deriv (fun τ => e (S.expCurve e q.2.1 q.2.2 τ)) q.1))
    (Ioo (-κ) (1 + κ) ×ˢ (Metric.ball x₀ ρ ×ˢ Metric.ball (0 : E) ρ)) ∧
  ContinuousOn (fun q : ℝ × (E × E) => S.expCurve e q.2.1 q.2.2 q.1)
    (Ioo (-κ) (1 + κ) ×ˢ (Metric.ball x₀ ρ ×ˢ Metric.ball (0 : E) ρ)) ∧
  ContDiffOn ℝ 1 (fun z : E × E => S.expRead e z.1 z.2)
    (Metric.ball x₀ ρ ×ˢ Metric.ball (0 : E) ρ)

/-- §4.3–4.4 **zero section**: actual values and actual Fréchet derivatives at every `(x, 0)`;
the two-point map has the actual shear derivative, an actual continuous linear equivalence. -/
def ExpZeroProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E) (x₀ : E)
    (ρ : ℝ) : Prop :=
  (∀ x ∈ Metric.ball x₀ ρ,
    S.expPoint e x 0 = e.symm x ∧ S.expRead e x 0 = x ∧
    HasFDerivAt (fun z : E × E => S.expRead e z.1 z.2)
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) (x, 0) ∧
    HasFDerivAt (S.expRead e x) (ContinuousLinearMap.id ℝ E) 0 ∧
    HasFDerivAt (S.endPair e)
      ((ContinuousLinearMap.fst ℝ E E).prod
        (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)) (x, 0)) ∧
  ∃ L : (E × E) ≃L[ℝ] (E × E),
    (L : E × E →L[ℝ] E × E) = (ContinuousLinearMap.fst ℝ E E).prod
        (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) ∧
    ∀ w : E × E, L.symm w = (w.1, w.2 - w.1)

/-- §5 **two-point local inverse** (output data `r`, `Φ`): fibrewise injectivity and actual
invertible fibre derivative on `B(0,ρ)`, the jointly `C¹` log on `B(x₀,r)²` reading back the
actual endpoint, its diagonal values/derivatives, and the explicit local uniqueness range. -/
def ExpLogProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E) (x₀ : E)
    (ρ r : ℝ) (Φ : E → E → E) : Prop :=
  0 < r ∧ r ≤ ρ ∧
  (∀ x ∈ Metric.ball x₀ ρ, InjOn (S.expRead e x) (Metric.ball (0 : E) ρ) ∧
    ∀ v ∈ Metric.ball (0 : E) ρ,
      HasFDerivAt (S.expRead e x) (fderiv ℝ (S.expRead e x) v) v ∧
      ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = fderiv ℝ (S.expRead e x) v) ∧
  (∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
    Φ x y ∈ Metric.ball (0 : E) ρ ∧ S.expRead e x (Φ x y) = y ∧
      S.expPoint e x (Φ x y) = e.symm y) ∧
  ContDiffOn ℝ 1 (fun w : E × E => Φ w.1 w.2) (Metric.ball x₀ r ×ˢ Metric.ball x₀ r) ∧
  (∀ x ∈ Metric.ball x₀ r, Φ x x = 0) ∧
  (∀ x ∈ Metric.ball x₀ r, ∀ v ∈ Metric.ball (0 : E) ρ, S.expRead e x v ∈ Metric.ball x₀ r →
    Φ x (S.expRead e x v) = v) ∧
  (∀ x ∈ Metric.ball x₀ r,
    HasFDerivAt (fun w : E × E => Φ w.1 w.2)
      (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E) (x, x) ∧
    HasFDerivAt (Φ x) (ContinuousLinearMap.id ℝ E) x)

/-- §6 **actual radial rescaling** of the same family and the actual radial derivative at `1`. -/
def ExpRadialProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E) (x₀ : E)
    (ρ : ℝ) : Prop :=
  ∀ x ∈ Metric.ball x₀ ρ, ∀ v ∈ Metric.ball (0 : E) ρ,
    (∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ Metric.ball (0 : E) ρ ∧
      S.expCurve e x v t = S.expPoint e x (t • v) ∧
      e (S.expCurve e x v t) = S.expRead e x (t • v)) ∧
    (∃ δ > (0 : ℝ), ∀ t ∈ Ioo (1 - δ) (1 + δ), t • v ∈ Metric.ball (0 : E) ρ ∧
      S.expCurve e x v t = S.expPoint e x (t • v) ∧
      e (S.expCurve e x v t) = S.expRead e x (t • v)) ∧
    (fun t => e (S.expCurve e x v t)) =ᶠ[𝓝 1] (fun t => S.expRead e x (t • v)) ∧
    HasDerivAt (fun t => e (S.expCurve e x v t)) (fderiv ℝ (S.expRead e x) v v) 1

/-- §6 **Gauss lemma of the same actual endpoint map**, through the actual initial-value Jacobi
field of the data curve `s ↦ v + s•u` and its actual pairing with the radial velocity. -/
def ExpGaussProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (x₀ : E) (ρ κ : ℝ) : Prop :=
  ∀ x ∈ Metric.ball x₀ ρ, ∀ v ∈ Metric.ball (0 : E) ρ, ∀ u : E,
    S.IsJacobiAlong (S.expCurve e x v) (varField fun s => S.expCurve e x (v + s • u))
      (Ioo (-κ) (1 + κ)) ∧
    rep e (S.expCurve e x v) (varField fun s => S.expCurve e x (v + s • u)) 0 = 0 ∧
    rep e (S.expCurve e x v)
      (S.covDA (S.expCurve e x v) (varField fun s => S.expCurve e x (v + s • u))) 0 = u ∧
    rep e (S.expCurve e x v) (varField fun s => S.expCurve e x (v + s • u)) 1 =
      fderiv ℝ (S.expRead e x) v u ∧
    rep e (S.expCurve e x v) (vel (S.expCurve e x v)) 0 = v ∧
    rep e (S.expCurve e x v) (vel (S.expCurve e x v)) 1 = fderiv ℝ (S.expRead e x) v v ∧
    (∀ t ∈ Ioo (-κ) (1 + κ),
      S.gA (S.expCurve e x v) (varField fun s => S.expCurve e x (v + s • u))
        (vel (S.expCurve e x v)) t = t * (S.metric e he).g x u v) ∧
    (S.metric e he).g (S.expRead e x v) (fderiv ℝ (S.expRead e x) v u)
        (fderiv ℝ (S.expRead e x) v v) = (S.metric e he).g x u v

/-- §4.1–4.2 root: common actual domain at every point of every atlas chart. -/
def ExpCommonDomain (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (e : OpenPartialHomeomorph X E), e ∈ atlas E X → ∀ p ∈ e.source,
    ∃ ρ κ : ℝ, 0 < ρ ∧ 0 < κ ∧ ExpDomainProps S e (e p) ρ κ

/-- §4 root: common domain and actual zero-section derivatives. -/
def ExpZeroSection (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (e : OpenPartialHomeomorph X E), e ∈ atlas E X → ∀ p ∈ e.source,
    ∃ ρ κ : ℝ, 0 < ρ ∧ 0 < κ ∧ ExpDomainProps S e (e p) ρ κ ∧ ExpZeroProps S e (e p) ρ

/-- §5 root: the two-point `C¹` local inverse on the same actual domain. -/
def ExpTwoPointLog (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (e : OpenPartialHomeomorph X E), e ∈ atlas E X → ∀ p ∈ e.source,
    ∃ (ρ κ r : ℝ) (Φ : E → E → E), 0 < ρ ∧ 0 < κ ∧ ExpDomainProps S e (e p) ρ κ ∧
      ExpZeroProps S e (e p) ρ ∧ ExpLogProps S e (e p) ρ r Φ

/-- §6 root: actual radial rescaling on the same actual domain. -/
def ExpRadial (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (e : OpenPartialHomeomorph X E), e ∈ atlas E X → ∀ p ∈ e.source,
    ∃ ρ κ : ℝ, 0 < ρ ∧ 0 < κ ∧ ExpDomainProps S e (e p) ρ κ ∧ ExpRadialProps S e (e p) ρ

/-- §6 root: the Gauss lemma of the same actual endpoint map on the same actual domain. -/
def ExpGauss (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), ∀ p ∈ e.source,
    ∃ ρ κ : ℝ, 0 < ρ ∧ 0 < κ ∧ ExpDomainProps S e (e p) ρ κ ∧ ExpRadialProps S e (e p) ρ ∧
      ExpGaussProps S e he (e p) ρ κ

/-- **Main root** (§4–§6): for every actual `C²` space-time, atlas chart and point, one common
`ρ, κ`, one radius `r` and one log `Φ` carrying all blocks for the same actual `expRead`. -/
def UniformLocalExp (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), ∀ p ∈ e.source,
    ∃ (ρ κ r : ℝ) (Φ : E → E → E), 0 < ρ ∧ 0 < κ ∧
      ExpDomainProps S e (e p) ρ κ ∧ ExpZeroProps S e (e p) ρ ∧ ExpLogProps S e (e p) ρ r Φ ∧
      ExpRadialProps S e (e p) ρ ∧ ExpGaussProps S e he (e p) ρ κ

/-- §7.2 general chart coordination: the same actual curve and maximal domain under the actual
transition of the initial point and the actual transition derivative of the initial velocity, and
the two endpoint readings related by the actual transition. -/
def ExpChartChange (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (e e' : OpenPartialHomeomorph X E), e ∈ atlas E X → e' ∈ atlas E X → ∀ x v : E,
    x ∈ e.target → e.symm x ∈ e'.source →
      S.expCurve e' (transition e e' x) (fderiv ℝ (transition e e') x v) = S.expCurve e x v ∧
      S.domC e' 0 (transition e e' x, fderiv ℝ (transition e e') x v) = S.domC e 0 (x, v) ∧
      (S.expPoint e x v ∈ e.source → S.expPoint e x v ∈ e'.source →
        S.expRead e' (transition e e' x) (fderiv ℝ (transition e e') x v) =
          transition e e' (S.expRead e x v))

end SG26Spec

end SingularityLab.Geometry
