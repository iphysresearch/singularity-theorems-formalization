import SingularityLab.Geometry.C2CausalDefs
import SingularityLab.Geometry.SG26Spec

/-!
# SG-27 C1 (general part): complete general targets as transparent named propositions

Written and type-checked **before** any SG-27 main proof (contract §8).  Every target is a plain
`Prop` built only from actual inputs, the frozen SG-26 blocks (`ExpDomainProps`, `ExpZeroProps`,
`ExpLogProps`, `ExpRadialProps`, `ExpGaussProps`), the frozen `expCurve`/`expRead`/`domC`, `vel`,
`gA`, `properTimeC2`, the actual chart metric/time field, and the pure SG-27 constructions of
`C2CausalDefs`.  No target takes normal data, a cone membership along the curve, a radial length
bound, a timelike perturbation, a comparison certificate, a local causal relation or a global
causal condition as input: all such objects are outputs.  Metric `C²`, `Γ` `C¹`, `R` continuous,
time field only continuous, `Exp`/log only `C¹`.

Blocks (for one chart `e`, base reading `x₀ = e p`, radii `ρ` (initial-data ball), `ro`/`ri`
(outer/inner endpoint balls), time margin `κ`, the output log `Φ`; `R = chartBallSet e x₀ ro`,
`U = chartBallSet e x₀ ri`):

* `LocalCausalDataProps` (§4): `0 < ri ≤ ro ≤ ρ`, the SG-26 blocks of the same actual `Exp` with
  log radius `ro`, `R`/`U` open with `p ∈ U ⊆ R`, `T₀ = timeField_e(x₀)` actual future timelike on
  the whole outer ball, and for `x, y ∈ U` the same actual radial curve `radialC x y` legal on
  `[0,1]`, with outer ends `x`/`y` and all values in `R`.
* `RadialVelocityProps` (§5): for `x ∈ B(x₀,ρ)`, `w ∈ B(0,ρ)`, the actual `e`-velocity of
  `expCurve e x w` on `[0,1]` keeps the norm `g_x(w,w)` and is nonzero for `w ≠ 0`; at `1` it is
  `P = D_v expRead(x,w) w`, and `P` inherits the closed future / nonzero / timelike cone of `w`.
* `QDerivProps` (§5): `Q′ = 2 g_e(η)(η′, P)` for `w(t) = Φ(x, η t)`.
* `SinglePieceCausalProps` / `SinglePieceTimelikeProps` (§5): closed-cone propagation, `Q`
  antitone and the actual integral comparison along a chart `C¹` piece with closed future causal
  (possibly zero) velocity; timelike pieces push the log into the open timelike cone on `(a,b]`.
* `PWProperTimeProps` (§3): integrability, piece identification and additivity of `properTimeC2`
  on actual finite piecewise curves; timelike ⇒ causal.
* `PWCausalCompareProps` / `PWTimelikeCompareProps` (§6): the comparison for actual finite
  piecewise curves in `R`.
* `LocalConnectProps` (§6): on `U`, `RelT ↔ ChronIn R` and `Rel0 ↔ CausIn R`.
* `RadialMaxProps` (§6): the radial curve attains `rho_x(y)` and bounds every finite piecewise
  causal competitor in `R`; the zero log is the reflexive case.

Roots: `LocalCausalData`, `LocalPieceComparison`, `PWProperTime`, `LocalPWComparison`, and the
main root `LocalCausalComparison` (all blocks with one `ρ, κ, ro, ri, Φ`).  None claims geodesic or
causal convexity of `U`/`R`, curves leaving `R`, global maximality, a global `Chron`/`Caus`
system or any part of the complete `C²` HP.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG27Spec

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory SG26Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- §4 **the same internal local data**: SG-26 blocks of the same actual `Exp` (log radius
`ro`), the two sets `U ⊆ R`, the future timelike constant field `T₀` on the outer ball, and the
same actual radial curve between points of `U` legal on `[0,1]` and staying in `R`. -/
def LocalCausalDataProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (p : X) (ρ κ ro ri : ℝ) (Φ : E → E → E) : Prop :=
  0 < ρ ∧ 0 < κ ∧ 0 < ri ∧ ri ≤ ro ∧ ro ≤ ρ ∧
  ExpDomainProps S e (e p) ρ κ ∧ ExpZeroProps S e (e p) ρ ∧ ExpLogProps S e (e p) ρ ro Φ ∧
  ExpRadialProps S e (e p) ρ ∧ ExpGaussProps S e he (e p) ρ κ ∧
  IsOpen (chartBallSet e (e p) ro) ∧ IsOpen (chartBallSet e (e p) ri) ∧
  p ∈ chartBallSet e (e p) ri ∧ chartBallSet e (e p) ri ⊆ chartBallSet e (e p) ro ∧
  (∀ y ∈ Metric.ball (e p) ro, S.coneT e he y (S.timeField e he (e p))) ∧
  ∀ x ∈ chartBallSet e (e p) ri, ∀ y ∈ chartBallSet e (e p) ri,
    logVec e Φ x y ∈ Metric.ball (0 : E) ρ ∧
    S.radialC e Φ x y 0 = x ∧ S.radialC e Φ x y 1 = y ∧
    ∀ s ∈ Icc (0 : ℝ) 1, s ∈ S.domC e 0 (e x, logVec e Φ x y) ∧
      S.radialC e Φ x y s ∈ chartBallSet e (e p) ro

/-- §5 **actual radial velocity**: norm conservation, nonvanishing and the cone of `w` carried to
`P = D_v expRead(x,w) w` along the same actual geodesic `expCurve e x w`. -/
def RadialVelocityProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (x₀ : E) (ρ : ℝ) : Prop :=
  ∀ x ∈ Metric.ball x₀ ρ, ∀ w ∈ Metric.ball (0 : E) ρ,
    HasDerivAt (fun s => e (S.expCurve e x w s)) (fderiv ℝ (S.expRead e x) w w) 1 ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      (S.metric e he).g (e (S.expCurve e x w s)) (deriv (fun r => e (S.expCurve e x w r)) s)
        (deriv (fun r => e (S.expCurve e x w r)) s) = (S.metric e he).g x w w ∧
      (w ≠ 0 → deriv (fun r => e (S.expCurve e x w r)) s ≠ 0)) ∧
    (S.metric e he).g (S.expRead e x w) (fderiv ℝ (S.expRead e x) w w)
      (fderiv ℝ (S.expRead e x) w w) = (S.metric e he).g x w w ∧
    (S.coneC0 e he x w → S.coneC0 e he (S.expRead e x w) (fderiv ℝ (S.expRead e x) w w)) ∧
    (S.coneC e he x w → S.coneC e he (S.expRead e x w) (fderiv ℝ (S.expRead e x) w w)) ∧
    (S.coneT e he x w → S.coneT e he (S.expRead e x w) (fderiv ℝ (S.expRead e x) w w))

/-- §5 **the analytic bridge** `Q′ = 2 g_e(η)(η′, P)` from the same `C¹` log and Gauss. -/
def QDerivProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (x₀ : E) (ro : ℝ) (Φ : E → E → E) : Prop :=
  ∀ x ∈ Metric.ball x₀ ro, ∀ (η : ℝ → E) (t : ℝ), η t ∈ Metric.ball x₀ ro →
    DifferentiableAt ℝ η t →
    HasDerivAt (fun s => (S.metric e he).g x (Φ x (η s)) (Φ x (η s)))
      (2 * (S.metric e he).g (η t) (deriv η t)
        (fderiv ℝ (S.expRead e x) (Φ x (η t)) (Φ x (η t)))) t

/-- §5 **single causal piece** (including null and zero velocities and a zero, null or timelike
initial log): closed-cone propagation, `Q` antitone and the actual integral comparison. -/
def SinglePieceCausalProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (x₀ : E) (ro : ℝ) (Φ : E → E → E) : Prop :=
  ∀ x ∈ chartBallSet e x₀ ro, ∀ (η : ℝ → E) (a b : ℝ), a ≤ b →
    (∀ t ∈ Icc a b, η t ∈ Metric.ball x₀ ro ∧ ContDiffAt ℝ 1 η t ∧
      S.coneC0 e he (η t) (deriv η t)) →
    S.coneC0 e he (e x) (Φ (e x) (η a)) →
    (∀ t ∈ Icc a b, S.coneC0 e he (e x) (Φ (e x) (η t))) ∧
    AntitoneOn (fun t => (S.metric e he).g (e x) (Φ (e x) (η t)) (Φ (e x) (η t))) (Icc a b) ∧
    ∫ t in a..b, Real.sqrt (-((S.metric e he).g (η t) (deriv η t) (deriv η t))) ≤
      S.logRho e he Φ x (e.symm (η b)) - S.logRho e he Φ x (e.symm (η a))

/-- §5 **single timelike piece**: from the same closed initial cone (log zero, null or timelike),
the log is future timelike on `(a,b]`, with the same actual integral comparison. -/
def SinglePieceTimelikeProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (x₀ : E) (ro : ℝ) (Φ : E → E → E) : Prop :=
  ∀ x ∈ chartBallSet e x₀ ro, ∀ (η : ℝ → E) (a b : ℝ), a < b →
    (∀ t ∈ Icc a b, η t ∈ Metric.ball x₀ ro ∧ ContDiffAt ℝ 1 η t ∧
      S.coneT e he (η t) (deriv η t)) →
    S.coneC0 e he (e x) (Φ (e x) (η a)) →
    (∀ t ∈ Ioc a b, S.coneT e he (e x) (Φ (e x) (η t))) ∧
    ∫ t in a..b, Real.sqrt (-((S.metric e he).g (η t) (deriv η t) (deriv η t))) ≤
      S.logRho e he Φ x (e.symm (η b)) - S.logRho e he Φ x (e.symm (η a))

/-- §3 **actual proper time of finite piecewise curves**: integrability, identification with the
piece integral, additivity over consecutive parts; timelike pieces are causal pieces. -/
def PWProperTimeProps (S : LorentzSpacetimeC2 E X) : Prop :=
  (∀ (c : ℝ → X) (a b : ℝ), S.IsPWFutureCausalC2 c a b →
    IntervalIntegrable (fun t => Real.sqrt (-(S.gA c (vel c) (vel c) t))) volume a b) ∧
  (∀ (c : ℝ → X) (a b d : ℝ), S.IsPWFutureCausalC2 c a b → S.IsPWFutureCausalC2 c b d →
    S.properTimeC2 c a d = S.properTimeC2 c a b + S.properTimeC2 c b d) ∧
  (∀ (c σ : ℝ → X) (a b : ℝ), S.CCPiece σ a b → EqOn c σ (Icc a b) →
    S.properTimeC2 c a b = S.properTimeC2 σ a b) ∧
  (∀ (c : ℝ → X) (a b : ℝ), S.IsPWFutureTimelikeC2 c a b → S.IsPWFutureCausalC2 c a b)

/-- §6 **finite piecewise causal comparison** inside `R`. -/
def PWCausalCompareProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (x₀ : E) (ro : ℝ) (Φ : E → E → E) : Prop :=
  ∀ x ∈ chartBallSet e x₀ ro, ∀ (c : ℝ → X) (a b : ℝ), S.IsPWFutureCausalC2 c a b →
    (∀ t ∈ Icc a b, c t ∈ chartBallSet e x₀ ro) → S.logRel0 e he Φ x (c a) →
    (∀ t ∈ Icc a b, S.logRel0 e he Φ x (c t)) ∧
    AntitoneOn (fun t => S.logQ e he Φ x (c t)) (Icc a b) ∧
    S.properTimeC2 c a b ≤ S.logRho e he Φ x (c b) - S.logRho e he Φ x (c a) ∧
    (S.logRelT e he Φ x (c a) → S.logRelT e he Φ x (c b))

/-- §6 **finite piecewise timelike comparison** inside `R`. -/
def PWTimelikeCompareProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (x₀ : E) (ro : ℝ) (Φ : E → E → E) : Prop :=
  ∀ x ∈ chartBallSet e x₀ ro, ∀ (c : ℝ → X) (a b : ℝ), S.IsPWFutureTimelikeC2 c a b →
    (∀ t ∈ Icc a b, c t ∈ chartBallSet e x₀ ro) → S.logRel0 e he Φ x (c a) →
    (∀ t ∈ Ioc a b, S.logRelT e he Φ x (c t)) ∧
    S.properTimeC2 c a b ≤ S.logRho e he Φ x (c b) - S.logRho e he Φ x (c a)

/-- §6 **local connection characterisation** on `U` (connections inside `R`). -/
def LocalConnectProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (x₀ : E) (ro ri : ℝ) (Φ : E → E → E) : Prop :=
  ∀ x ∈ chartBallSet e x₀ ri, ∀ y ∈ chartBallSet e x₀ ri,
    (S.logRelT e he Φ x y ↔ S.ChronIn (chartBallSet e x₀ ro) x y) ∧
    (S.logRel0 e he Φ x y ↔ S.CausIn (chartBallSet e x₀ ro) x y)

/-- §6 **radial attainment and upper bound** in the finite piecewise class inside `R`. -/
def RadialMaxProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (x₀ : E) (ro ri : ℝ) (Φ : E → E → E) : Prop :=
  ∀ x ∈ chartBallSet e x₀ ri, ∀ y ∈ chartBallSet e x₀ ri, S.logRel0 e he Φ x y →
    S.radialC e Φ x y 0 = x ∧ S.radialC e Φ x y 1 = y ∧
    (∀ s ∈ Icc (0 : ℝ) 1, S.radialC e Φ x y s ∈ chartBallSet e x₀ ro) ∧
    S.properTimeC2 (S.radialC e Φ x y) 0 1 = S.logRho e he Φ x y ∧
    (logVec e Φ x y ≠ 0 → S.CCPiece (S.radialC e Φ x y) 0 1) ∧
    (S.logRelT e he Φ x y → S.TLPiece (S.radialC e Φ x y) 0 1) ∧
    (logVec e Φ x y = 0 → x = y ∧ (∀ s ∈ Icc (0 : ℝ) 1, S.radialC e Φ x y s = x) ∧
      S.properTimeC2 (S.radialC e Φ x y) 0 1 = 0) ∧
    ∀ (c : ℝ → X) (a b : ℝ), S.IsPWFutureCausalC2 c a b →
      (∀ t ∈ Icc a b, c t ∈ chartBallSet e x₀ ro) → c a = x → c b = y →
      S.properTimeC2 c a b ≤ S.logRho e he Φ x y

/-- All blocks for one chart, point and one `ρ, κ, ro, ri, Φ`. -/
def LocalComparisonAt (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (p : X) (ρ κ ro ri : ℝ) (Φ : E → E → E) : Prop :=
  LocalCausalDataProps S e he p ρ κ ro ri Φ ∧ RadialVelocityProps S e he (e p) ρ ∧
  QDerivProps S e he (e p) ro Φ ∧
  SinglePieceCausalProps S e he (e p) ro Φ ∧ SinglePieceTimelikeProps S e he (e p) ro Φ ∧
  PWCausalCompareProps S e he (e p) ro Φ ∧ PWTimelikeCompareProps S e he (e p) ro Φ ∧
  LocalConnectProps S e he (e p) ro ri Φ ∧ RadialMaxProps S e he (e p) ro ri Φ

/-- §4 root: the same internal local data at every point of every atlas chart. -/
def LocalCausalData (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), ∀ p ∈ e.source,
    ∃ (ρ κ ro ri : ℝ) (Φ : E → E → E), LocalCausalDataProps S e he p ρ κ ro ri Φ

/-- §5 root: single-piece comparison (causal and timelike) on the same data. -/
def LocalPieceComparison (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), ∀ p ∈ e.source,
    ∃ (ρ κ ro ri : ℝ) (Φ : E → E → E), LocalCausalDataProps S e he p ρ κ ro ri Φ ∧
      RadialVelocityProps S e he (e p) ρ ∧ QDerivProps S e he (e p) ro Φ ∧
      SinglePieceCausalProps S e he (e p) ro Φ ∧ SinglePieceTimelikeProps S e he (e p) ro Φ

/-- §3 root: actual proper time of finite piecewise curves. -/
def PWProperTime (S : LorentzSpacetimeC2 E X) : Prop := PWProperTimeProps S

/-- §6 root: finite piecewise comparison on the same data. -/
def LocalPWComparison (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), ∀ p ∈ e.source,
    ∃ (ρ κ ro ri : ℝ) (Φ : E → E → E), LocalCausalDataProps S e he p ρ κ ro ri Φ ∧
      PWCausalCompareProps S e he (e p) ro Φ ∧ PWTimelikeCompareProps S e he (e p) ro Φ

/-- **Main root** (§4–§6): for every actual `C²` space-time, atlas chart and point, one common
`ρ, κ, ro, ri, Φ` carrying all blocks. -/
def LocalCausalComparison (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), ∀ p ∈ e.source,
    ∃ (ρ κ ro ri : ℝ) (Φ : E → E → E), LocalComparisonAt S e he p ρ κ ro ri Φ

end SG27Spec

end SingularityLab.Geometry
