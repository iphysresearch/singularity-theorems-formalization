import SingularityLab.Geometry.SG27Spec

/-!
# SG-28 C1 (first block): pure splice construction and the complete general targets as
transparent named propositions

Written and type-checked **before** any SG-28 main proof (contract §8).  Every target is a plain
`Prop` built only from actual inputs, the frozen SG-27 data (`LocalComparisonAt`, `CCPiece`,
`IsPWFutureCausalC2`, `properTimeC2`, `radialC`, `logRho`, `logRel0`, `logRelT`, `chartBallSet`),
the actual preferred-chart `vel`, and the pure splice of `SG28Spec`.  No target takes a normal
data certificate, an already-proved equality-rigidity statement, a strict corner inequality, a
longer-curve existence certificate, a chart choice, a domain of a shortened piece or a nonzero log
as input: each of those is an output.

Blocks (one chart `e`, base reading `x₀ = e p`, radii `ro` (outer ball `R`) and `ri` (inner ball
`U`), the SG-27 output log `Φ`):

* `SpliceProps` (§3): the actual splice of two `C¹` causal pieces with a common join is equal to
  each piece on its own closed interval and is an actual finite piecewise causal curve on the
  whole interval, with the actual endpoints and the additive actual proper time.  The splice may
  have no derivative at the join; no corner velocity is read off it.
* `CornerStrictProps` (§4): for two actual `C¹` future causal pieces inside `R`, join `z` in the
  same `X` point, ends in `U`, both ends distinct from the join, and same-point actual velocities
  that are not positive multiples of each other, the actual splice length is the sum of the two
  piece lengths and is strictly smaller than `rho_x(y)`, the local relation `RelT(x,y)` holds, and
  the same actual radial `s ↦ radialC x y` is an actual future timelike `C¹` piece on `[0,1]`,
  stays in `R`, and has actual length exactly `rho_x(y)` (so it is a strictly longer competitor).
* `CornerEqualityProps` (§4): if the same splice attains `rho_x(y)`, then there is `c > 0` with
  the two actual join velocities proportional.  Only this necessary condition; no converse.
* `RadialChainProps` (§6): for `x, z, y ∈ U` with `Rel0(x,z)` and `Rel0(z,y)` and all points
  distinct, the two actual radial curves, shifted and spliced, satisfy the same corner geometry;
  when the shifted join velocities are not positive multiples, the chain length is
  `rho_x(z) + rho_z(y) < rho_x(y)`, `RelT(x,y)` holds, and `radialC x y` is the strictly longer
  future timelike competitor with actual length `rho_x(y)`.
* `CornerShrinkProps` (§6a): for arbitrary actual pieces and any parameter window
  `a < α < m < β < b`, there are `α < a' < m < b' < β` with shortened actual pieces inside `R`,
  ends in `U`, distinct from the join, and the same splice/additivity/strictness/`RelT`/longer
  radial conclusion, all constructed internally (no caller small-domain certificate, no chart, no
  nonzero-log hypothesis).
* `LocalCornerComparison`: the main root, one common `ρ, κ, ro, ri, Φ` carrying the frozen SG-27
  comparison data and all five blocks above.

None claims geodesic or causal convexity of `U`/`R`, competitors leaving `R`, global maximality,
a global `Chron`/`Caus` system, the converse of the equality condition, any part of the complete
`C²` HP, or any statement about arbitrary finite piecewise maximal curves.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG28Spec

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- (Construction) the actual splice `if t ≤ m then σ₀ t else σ₁ t`.  It is a total plain
function; the join value at `m` is the left piece's value, and no derivative at `m` is assumed or
produced. -/
noncomputable def splice (σ₀ σ₁ : ℝ → X) (m : ℝ) : ℝ → X := fun t => if t ≤ m then σ₀ t else σ₁ t


/-- (Construction) the unit shift of a radial curve, `t ↦ r (t - 1)`, so that a radial curve on
its own parameter interval `[0,1]` becomes the second piece on `[1,2]`. -/
def shift (r : ℝ → X) : ℝ → X := fun t => r (t - 1)

/-- §3 **actual splice of two causal pieces**: agreement with each piece on its closed interval,
the finite piecewise causal structure of the splice on the whole interval, its actual endpoints
and the additive actual proper time. -/
def SpliceProps (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (σ₀ σ₁ : ℝ → X) (a m b : ℝ), a < m → m < b →
    S.CCPiece σ₀ a m → S.CCPiece σ₁ m b → σ₀ m = σ₁ m →
    EqOn (splice σ₀ σ₁ m) σ₀ (Icc a m) ∧ EqOn (splice σ₀ σ₁ m) σ₁ (Icc m b) ∧
    S.IsPWFutureCausalC2 (splice σ₀ σ₁ m) a b ∧
    splice σ₀ σ₁ m a = σ₀ a ∧ splice σ₀ σ₁ m b = σ₁ b ∧
    S.properTimeC2 (splice σ₀ σ₁ m) a b
      = S.properTimeC2 σ₀ a m + S.properTimeC2 σ₁ m b

/-- §4 **strict corner comparison** for two actual `C¹` future causal pieces inside `R` with the
same join point and same-point actual velocities that are not positive multiples: the actual
splice length is the sum of the piece lengths, is strictly smaller than `rho_x(y)`, `RelT(x,y)`
holds, and the same actual radial curve from `x` to `y` is an actual future timelike `C¹` piece
on `[0,1]`, stays in `R`, and has actual length exactly `rho_x(y)`. -/
def CornerStrictProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (x₀ : E) (ro ri : ℝ) (Φ : E → E → E) : Prop :=
  ∀ (σ₀ σ₁ : ℝ → X) (a m b : ℝ), a < m → m < b →
    S.CCPiece σ₀ a m → S.CCPiece σ₁ m b → σ₀ m = σ₁ m →
    (∀ t ∈ Icc a m, σ₀ t ∈ chartBallSet e x₀ ro) →
    (∀ t ∈ Icc m b, σ₁ t ∈ chartBallSet e x₀ ro) →
    σ₀ a ∈ chartBallSet e x₀ ri → σ₁ b ∈ chartBallSet e x₀ ri →
    σ₀ a ≠ σ₀ m → σ₁ m ≠ σ₁ b →
    (∀ c : ℝ, 0 < c → vel (E := E) σ₁ m ≠ c • vel (E := E) σ₀ m) →
    S.IsPWFutureCausalC2 (splice σ₀ σ₁ m) a b ∧
    S.properTimeC2 (splice σ₀ σ₁ m) a b
      = S.properTimeC2 σ₀ a m + S.properTimeC2 σ₁ m b ∧
    S.properTimeC2 (splice σ₀ σ₁ m) a b < S.logRho e he Φ (σ₀ a) (σ₁ b) ∧
    S.logRelT e he Φ (σ₀ a) (σ₁ b) ∧
    S.TLPiece (S.radialC e Φ (σ₀ a) (σ₁ b)) 0 1 ∧
    S.properTimeC2 (S.radialC e Φ (σ₀ a) (σ₁ b)) 0 1 = S.logRho e he Φ (σ₀ a) (σ₁ b) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, S.radialC e Φ (σ₀ a) (σ₁ b) t ∈ chartBallSet e x₀ ro

/-- §4 **necessary equality condition**: if the same actual splice attains the radial bound, then
the two same-point actual velocities are positively proportional.  No converse is stated. -/
def CornerEqualityProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (x₀ : E) (ro ri : ℝ) (Φ : E → E → E) : Prop :=
  ∀ (σ₀ σ₁ : ℝ → X) (a m b : ℝ), a < m → m < b →
    S.CCPiece σ₀ a m → S.CCPiece σ₁ m b → σ₀ m = σ₁ m →
    (∀ t ∈ Icc a m, σ₀ t ∈ chartBallSet e x₀ ro) →
    (∀ t ∈ Icc m b, σ₁ t ∈ chartBallSet e x₀ ro) →
    σ₀ a ∈ chartBallSet e x₀ ri → σ₁ b ∈ chartBallSet e x₀ ri →
    σ₀ a ≠ σ₀ m → σ₁ m ≠ σ₁ b →
    S.properTimeC2 (splice σ₀ σ₁ m) a b = S.logRho e he Φ (σ₀ a) (σ₁ b) →
    ∃ c : ℝ, 0 < c ∧ vel (E := E) σ₁ m = c • vel (E := E) σ₀ m

/-- §6 **direct consumption of the two actual radial curves**: for `x, z, y ∈ U` with
`Rel0(x,z)`, `Rel0(z,y)` and distinct points, the shifted second radial spliced with the first is
the corner curve whose join velocities are the actual radial join velocities; when these are not
positive multiples, the chain length is `rho_x(z) + rho_z(y) < rho_x(y)`, `RelT(x,y)` holds, and
`radialC x y` is an actual future timelike `C¹` piece with actual length `rho_x(y)`. -/
def RadialChainProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (x₀ : E) (ro ri : ℝ) (Φ : E → E → E) : Prop :=
  ∀ x ∈ chartBallSet e x₀ ri, ∀ z ∈ chartBallSet e x₀ ri,
    ∀ y ∈ chartBallSet e x₀ ri,
    S.logRel0 e he Φ x z → S.logRel0 e he Φ z y → x ≠ z → z ≠ y →
    (∀ c : ℝ, 0 < c →
      vel (E := E) (shift (S.radialC e Φ z y)) 1 ≠ c • vel (E := E) (S.radialC e Φ x z) 1) →
    S.properTimeC2 (splice (S.radialC e Φ x z) (shift (S.radialC e Φ z y)) 1) 0 2
      = S.logRho e he Φ x z + S.logRho e he Φ z y ∧
    S.properTimeC2 (splice (S.radialC e Φ x z) (shift (S.radialC e Φ z y)) 1) 0 2
      < S.logRho e he Φ x y ∧
    S.logRelT e he Φ x y ∧
    S.TLPiece (S.radialC e Φ x y) 0 1 ∧
    S.properTimeC2 (S.radialC e Φ x y) 0 1 = S.logRho e he Φ x y ∧
    ∀ t ∈ Icc (0 : ℝ) 1, S.radialC e Φ x y t ∈ chartBallSet e x₀ ro

/-- §6a **internal shortening at an arbitrary actual corner**: for arbitrary actual pieces on
`[a,m]` and `[m,b]`, any window `a < α < m < β < b` contains three internal parameters
`α < a' < m < b' < β` for which the shortened actual pieces lie in `R`, the shortened ends lie in
`U` and are distinct from the join, and the same splice/additivity/strict-corner/`RelT`/strictly
longer radial conclusion holds.  All of `a'`, `b'`, the chart, the domains and the nonzero logs
are outputs, not hypotheses. -/
def CornerShrinkProps (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (σ₀ σ₁ : ℝ → X) (a m b α β : ℝ), a < m → m < b → a < α → α < m → m < β → β < b →
    S.CCPiece σ₀ a m → S.CCPiece σ₁ m b → σ₀ m = σ₁ m →
    (∀ c : ℝ, 0 < c → vel (E := E) σ₁ m ≠ c • vel (E := E) σ₀ m) →
    ∃ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (p : X) (ρ κ ro ri : ℝ)
      (Φ : E → E → E) (a' b' : ℝ),
      p ∈ e.source ∧ LocalComparisonAt S e he p ρ κ ro ri Φ ∧
      α < a' ∧ a' < m ∧ m < b' ∧ b' < β ∧
      S.CCPiece σ₀ a' m ∧ S.CCPiece σ₁ m b' ∧
      σ₀ a' ≠ σ₀ m ∧ σ₁ m ≠ σ₁ b' ∧
      σ₀ a' ∈ chartBallSet e (e p) ri ∧ σ₁ b' ∈ chartBallSet e (e p) ri ∧
      (∀ t ∈ Icc a' m, σ₀ t ∈ chartBallSet e (e p) ro) ∧
      (∀ t ∈ Icc m b', σ₁ t ∈ chartBallSet e (e p) ro) ∧
      S.properTimeC2 (splice σ₀ σ₁ m) a' b'
        = S.properTimeC2 σ₀ a' m + S.properTimeC2 σ₁ m b' ∧
      S.properTimeC2 (splice σ₀ σ₁ m) a' b' < S.logRho e he Φ (σ₀ a') (σ₁ b') ∧
      S.logRelT e he Φ (σ₀ a') (σ₁ b') ∧
      S.TLPiece (S.radialC e Φ (σ₀ a') (σ₁ b')) 0 1 ∧
      S.properTimeC2 (S.radialC e Φ (σ₀ a') (σ₁ b')) 0 1
        = S.logRho e he Φ (σ₀ a') (σ₁ b') ∧
      ∀ t ∈ Icc (0 : ℝ) 1, S.radialC e Φ (σ₀ a') (σ₁ b') t ∈ chartBallSet e (e p) ro


/-- **Main root** (§3, §4, §6, §6a): for every actual `C²` space-time, atlas chart and point, one
common `ρ, κ, ro, ri, Φ` carrying the frozen SG-27 comparison data together with all SG-28
blocks of the same data. -/
def LocalCornerComparison (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), ∀ p ∈ e.source,
    ∃ (ρ κ ro ri : ℝ) (Φ : E → E → E), LocalComparisonAt S e he p ρ κ ro ri Φ ∧
      SpliceProps S ∧
      CornerStrictProps S e he (e p) ro ri Φ ∧
      CornerEqualityProps S e he (e p) ro ri Φ ∧
      RadialChainProps S e he (e p) ro ri Φ ∧
      CornerShrinkProps S


end SG28Spec

end SingularityLab.Geometry
