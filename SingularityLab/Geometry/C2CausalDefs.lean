import SingularityLab.Geometry.C2ExpDefs
import SingularityLab.Geometry.C2RadialDefs

/-!
# SG-27 input definitions (pure constructions): actual chart cones, actual `C²` causal pieces,
finite piecewise curves, the radial log data of an output log `Φ`, and local connections

For an arbitrary actual `C²` space-time `S : LorentzSpacetimeC2 E X` and an atlas chart `e`
(contract §3):

* `coneT`, `coneC0`, `coneC` — the actual future timelike cone, the closed future cone (including
  `0`) and the nonzero closed future cone of the chart metric `g_e(y)` with the chart time field
  `timeField_e(y)` at the reading `y`;
* `IsFutureCausalC1On` — an actual `C¹` future causal curve on `[a,b]` (continuity and `C¹` of the
  preferred-chart expression at every closed-segment point, nonzero actual velocity,
  `gA(vel,vel) ≤ 0`, `IsFutureVecC2`); `TLPiece`/`CCPiece` add the non-degeneracy `a < b` to the
  frozen `IsFutureTimelikeC1On` and to `IsFutureCausalC1On`;
* `PWC2` — the metric-free finite piecewise skeleton (consecutive closed intervals, `c` equal in
  `X` to each piece on its whole closed interval; corners allowed), a fresh copy of the frozen
  metric-free shape (so that no smooth module is imported); `IsPWFutureTimelikeC2`,
  `IsPWFutureCausalC2` its actual `C²` instances;
* for any `Φ : E → E → E`: `logVec` (`w_x(y) = Φ(e x, e y)`), `logQ`, `logRho`
  (`√(-Q)`, Lean's `Real.sqrt` returns `0` on negative input, so `logRho` is NOT a causal
  certificate), `logRel0`, `logRelT`, `radialC` (`s ↦ expCurve e (e x) w_x(y) s`);
* `chartBallSet e x₀ r = e.source ∩ e⁻¹ B(x₀, r)`, and the local connections `ChronIn R`,
  `CausIn R` (existence of an actual finite piecewise `C¹` future timelike / nonzero causal
  connection inside `R`; `CausIn` also holds reflexively).

These are total plain definitions: no propagation, estimate, integrability, existence of
connections or maximality is stored in any of them.  Every statement is made in `SG27Spec`.
-/

namespace SingularityLab.Geometry

open Set

/-- (Construction, metric-free) `c` is piecewise-`Q` on `[a,b]`: a finite concatenation of
`Q`-pieces on consecutive closed intervals, `c` agreeing in `X` with each piece on its whole
closed interval. -/
inductive PWC2 {X : Type*} (Q : (ℝ → X) → ℝ → ℝ → Prop) (c : ℝ → X) : ℝ → ℝ → Prop
  | piece {a b : ℝ} (σ : ℝ → X) (hσ : Q σ a b) (heq : EqOn c σ (Icc a b)) : PWC2 Q c a b
  | trans {a b d : ℝ} : PWC2 Q c a b → PWC2 Q c b d → PWC2 Q c a d

/-- (Construction) `e.source ∩ e⁻¹ B(x₀, r)`. -/
def chartBallSet {E : Type*} [NormedAddCommGroup E] {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X E) (x₀ : E) (r : ℝ) : Set X :=
  e.source ∩ e ⁻¹' Metric.ball x₀ r

/-- (Construction) the radial log vector `w_x(y) = Φ(e x, e y)`. -/
def logVec {E : Type*} {X : Type*} (e : X → E) (Φ : E → E → E) (x y : X) : E := Φ (e x) (e y)

namespace LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

/-- (Construction) actual future timelike cone of the chart `e` at the reading `y`. -/
def coneT (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y v : E) : Prop :=
  (S.metric e he).g y v v < 0 ∧ (S.metric e he).g y (S.timeField e he y) v < 0

/-- (Construction) actual closed future cone (including `0`) of the chart `e` at `y`. -/
def coneC0 (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y v : E) : Prop :=
  (S.metric e he).g y v v ≤ 0 ∧ (S.metric e he).g y (S.timeField e he y) v ≤ 0

/-- (Construction) actual nonzero closed future cone of the chart `e` at `y`. -/
def coneC (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y v : E) : Prop :=
  v ≠ 0 ∧ S.coneC0 e he y v

/-- (Construction) `σ` is an actual `C¹` future-directed causal curve on `[a,b]`. -/
def IsFutureCausalC1On (σ : ℝ → X) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ContinuousAt σ t ∧ ContDiffAt ℝ 1 (fun r => chartAt E (σ t) (σ r)) t ∧
    vel (E := E) σ t ≠ 0 ∧ S.gA σ (vel σ) (vel σ) t ≤ 0 ∧ S.IsFutureVecC2 (σ t) (vel σ t)


/-- (Construction) a non-degenerate actual `C¹` future timelike piece. -/
def TLPiece (σ : ℝ → X) (a b : ℝ) : Prop := a < b ∧ S.IsFutureTimelikeC1On σ a b

/-- (Construction) a non-degenerate actual `C¹` future causal piece. -/
def CCPiece (σ : ℝ → X) (a b : ℝ) : Prop := a < b ∧ S.IsFutureCausalC1On σ a b

/-- (Construction) actual finite piecewise `C¹` future timelike curve. -/
def IsPWFutureTimelikeC2 (c : ℝ → X) (a b : ℝ) : Prop := PWC2 (fun σ s t => S.TLPiece σ s t) c a b

/-- (Construction) actual finite piecewise `C¹` future causal curve. -/
def IsPWFutureCausalC2 (c : ℝ → X) (a b : ℝ) : Prop := PWC2 (fun σ s t => S.CCPiece σ s t) c a b

/-- (Construction) `Q_x(y) = g_e(e x)(w_x(y), w_x(y))`. -/
noncomputable def logQ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (Φ : E → E → E)
    (x y : X) : ℝ :=
  (S.metric e he).g (e x) (logVec e Φ x y) (logVec e Φ x y)

/-- (Construction) `rho_x(y) = √(-Q_x(y))` (meaningful as radial proper time only under a cone
condition; `Real.sqrt` of a negative number is `0`). -/
noncomputable def logRho (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (Φ : E → E → E)
    (x y : X) : ℝ :=
  Real.sqrt (-(S.logQ e he Φ x y))

/-- (Construction) `Rel0(x,y) = CC0_e(e x, w_x(y))`. -/
def logRel0 (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (Φ : E → E → E) (x y : X) :
    Prop :=
  S.coneC0 e he (e x) (logVec e Φ x y)

/-- (Construction) `RelT(x,y) = CT_e(e x, w_x(y))`. -/
def logRelT (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (Φ : E → E → E) (x y : X) :
    Prop :=
  S.coneT e he (e x) (logVec e Φ x y)

/-- (Construction) the actual radial curve `s ↦ expCurve e (e x) w_x(y) s`. -/
noncomputable def radialC (e : OpenPartialHomeomorph X E) (Φ : E → E → E) (x y : X) : ℝ → X :=
  S.expCurve e (e x) (logVec e Φ x y)

/-- (Construction) `x ≪ y` inside `R`: an actual finite piecewise `C¹` future timelike
connection with all values in `R`. -/
def ChronIn (R : Set X) (x y : X) : Prop :=
  ∃ (c : ℝ → X) (a b : ℝ), S.IsPWFutureTimelikeC2 c a b ∧ c a = x ∧ c b = y ∧
    ∀ t ∈ Icc a b, c t ∈ R

/-- (Construction) `x ≤ y` inside `R`: `x = y`, or an actual finite piecewise `C¹` (nonzero)
future causal connection with all values in `R`. -/
def CausIn (R : Set X) (x y : X) : Prop :=
  x = y ∨ ∃ (c : ℝ → X) (a b : ℝ), S.IsPWFutureCausalC2 c a b ∧ c a = x ∧ c b = y ∧
    ∀ t ∈ Icc a b, c t ∈ R

end LorentzSpacetimeC2

end SingularityLab.Geometry
