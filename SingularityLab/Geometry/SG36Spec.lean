import SingularityLab.Geometry.SG35Spec

/-!
# SG-36 C1 (P-03 main line Q2b, bounded): pointwise timelike surface-to-geodesic connection

Written and type-checked **before** any SG-36 proof (C1 commit; "C1" = per-round prior
registration, not `C¹` regularity).  P-03 main line, second half of Q2 ("Q2b"): the SG-35 result
`E″(0) = surfaceIndex < 0` is an **integrated** statement about `½ ∫ g(ẋ, ẋ)`; it does not by itself
give a pointwise sign of `g(ẋ, ẋ)` on any slice, and it says nothing about the time orientation.
This file registers, before any proof, the objects and the exact targets/controls by which Q2b is
to be attacked in the same actual `C²` space-time `S`, the same surface `σ`, null normal `ℓ`, base
parameter `u₀`, focus `t₁` and fixed end `γ(b)`.

## The construction (chord surface connection)

In the chart `c = chartAt E (σ u₀)` the *chord* from the moved surface point to the fixed end is

* `chordRead … b s t = A(s) + (t/b) • (c(γ b) − A(s))`, `A(s) = c(σ (u₀ + s w))`,
  `chordPoint = c⁻¹ ∘ chordRead`, `chordSlice s = t ↦ chordPoint … s t`,

so every slice is chart-affine in `t` (hence `C¹` and its chart velocity `chordVel` is constant in
`t`), starts **exactly** on `σ` at `σ(u₀ + s w)` and ends **exactly** at `γ(b)`.  The pointwise
energy density is `(S.met (chordPoint t)).g (chordVel) (chordVel)`, a single chart quadratic form
per slice — no correction field is needed for regularity, and no null sub-arc is contained in the
slice (`γ` itself is null, so a timelike curve cannot contain `γ` as a sub-arc; this is why the
Q2b curve is not the SG-35 variation slice, which has `γ` as its central slice).

## Why the SG-35 family cannot be repaired by a vertical correction (registered as a target)

On a radial piece `exp_{γt}(s (V + (s/2) Z)(t))` with screen field `V` and longitudinal correction
`Z = −h L`, `g(γ′, L) = −1`, the pointwise density coefficient is
`q_V(t) + g(D_t Z, γ′) = q_V(t) + h′(t)`; choosing `h′ = c − q_V` makes it the constant `c`, and the
frozen SG-25 endpoint conditions (`Z(a) = 0`, `Z(b) = 0`) then force the weighted-average identity

  `c₁ t₁ + c₂ (b − t₁) = I(V₁; 0, t₁) + I(V₂; t₁, b)`

(the `Z`-normalizations and the junction matching `h₁(t₁) = h₂(t₁)` give it; proved below with the
frozen `corrPrim` machinery).  Hence *both* radial pieces can be pointwise timelike only if the
piece-index sum is negative.  The SG-35 broken field carries its negativity in the surface term
`χ = −II_ℓ` (the piece index sum is `79/121 > 0` in the Minkowski control), so the SG-25
vertical-correction mechanism provably cannot produce a pointwise-timelike family with the fixed end
`γ(b)` from the SG-35 variation.  This is registered as a *negative result to be proved*, not as a
gap to be papered over.

## Targets

* G16 `ChordRegular` — the chord slice is an actual curve: start on `σ` at `σ(u₀+sw)`, end `γ(b)`,
  continuous on `[0,b]`, `C¹` on `[0,b]`, chart velocity `chordVel` at every `t`.
* G17 `FutureSignPersists` — a continuous nowhere-zero real function that is negative at the left
  endpoint is negative on the whole interval (the future/past sign cannot change along a connected
  interval without passing through zero, i.e. without leaving the timelike cone).
* G18 `ChordTimelikeOfDensity` — if every slice has strictly negative pointwise density on `[0,b]`
  and is future-directed at `t = 0`, then it is an actual `C¹` future-directed timelike curve
  (`IsFutureTimelikeC1On`) from `σ(u₀+sw)` to `γ(b)`.
* G19 `SurfaceStartObstruction` — in the actual `C²` Minkowski inward sphere, the SG-35 family has
  `E″(0) = −42/121 < 0` **and** its slice at `t = 3/2` is spacelike for `s ≠ 0`, and no two-piece
  uniform-density correction with the fixed end `γ(2)` can be pointwise timelike on both pieces.
* G20 `ChordConnectionWitness` — in the same actual `C²` Minkowski inward sphere with `b = 2`, the
  chord slice is a pointwise future-directed timelike `C¹` curve from `σ(s)` to `γ(2)` with negative
  energy, for every small `s ≠ 0` (the Q2b-type conclusion, realised in the same actual space-time).

**Not claimed** (remaining gaps, P-03 OPEN): the general threshold `κ < 0` for arbitrary trapped
surface data beyond the explicit Minkowski witness (the SG-34/SG-35 link stops at the focal point
`t₁`, and no general inequality `b_* ≤ t₁` is proved); Q3 global causality, Q4 compactness, Q5
Cauchy-surface contradiction, real (global) incompleteness, the complete `C²` Hawking–Penrose
theorem; the inward pre-focal all-field sharpness stays OPEN.  P-07+ stays `OPEN_WITH_CONTROLS`; no
weakening or novelty is claimed.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG36Spec

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec SG32Spec SG33Spec SG34Spec
  SG35Spec
open Minkowski (E4 ev)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-! ### Constructions (transparent) -/

/-- (Construction) the fixed end read in the chart `c = chartAt E (σ u₀)`: `c(γ b)`. -/
noncomputable def chordEnd (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) (b : ℝ) : E :=
  chartAt E (σ u₀) (normalGeo S σ ℓ u₀ b)

/-- (Construction) the chord velocity in the chart `c`: `(c(γ b) − c σ(u₀ + sw)) / b`. -/
noncomputable def chordVel (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (b s : ℝ) : E :=
  (1 / b) • (chordEnd S σ ℓ u₀ b - surfRead σ u₀ (u₀ + s • w))

/-- (Construction) the chord read in the chart `c`:
`A(s) + (t/b) • (c(γ b) − A(s))`, `A(s) = c σ(u₀ + sw)`. -/
noncomputable def chordRead (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (b s t : ℝ) : E :=
  surfRead σ u₀ (u₀ + s • w) + (t / b) • (chordEnd S σ ℓ u₀ b - surfRead σ u₀ (u₀ + s • w))

/-- (Construction) the chord point `c⁻¹ ∘ chordRead`. -/
noncomputable def chordPoint (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (b s t : ℝ) : X :=
  (chartAt E (σ u₀)).symm (chordRead S σ ℓ u₀ w b s t)

/-- (Construction) the chord slice `t ↦ chordPoint … s t` (one actual curve per `s`). -/
noncomputable def chordSlice (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (b s : ℝ) : ℝ → X :=
  fun t => chordPoint S σ ℓ u₀ w b s t

/-- (Construction) the normalized energy `½ ∫₀^b g(ẋ, ẋ)` of the chord slice. -/
noncomputable def chordEnergy (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (b s : ℝ) : ℝ :=
  S.curveEnergyC2 (chordSlice S σ ℓ u₀ w b s) 0 b

/-! ### Predicates -/

variable {S' : LorentzSpacetimeC2 E X}

/-- A curve is pointwise timelike on `[a, b]` (strictly negative actual metric norm of its actual
velocity).  No orientation is asserted. -/
def IsPointwiseTimelikeOn (Sn : LorentzSpacetimeC2 E X) (c : ℝ → X) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, Sn.gA c (vel c) (vel c) t < 0

/-- **The actual chord surface connection**: relative to the surface `σ`, null normal `ℓ`, base
parameter `u₀`, surface direction `w` and fixed end `γ(b)`, every small `s ≠ 0` slice starts exactly
on `σ` at `σ(u₀ + s w)`, ends exactly at `γ(b)`, is continuous on `[0,b]`, `C¹` at every point of
`[0,b]`, is pointwise future-directed timelike, and has negative normalized energy. -/
def IsChordSurfaceConnection (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (b δ : ℝ) : Prop :=
  0 < b ∧ 0 < δ ∧
  ∀ s ∈ Ioo (-δ) δ, s ≠ 0 →
    chordPoint S σ ℓ u₀ w b s 0 = σ (u₀ + s • w) ∧
    chordPoint S σ ℓ u₀ w b s b = normalGeo S σ ℓ u₀ b ∧
    ContinuousOn (chordSlice S σ ℓ u₀ w b s) (Icc 0 b) ∧
    (∀ t ∈ Icc 0 b, C1CurveAt (E := E) (chordSlice S σ ℓ u₀ w b s) t) ∧
    IsPointwiseTimelikeOn S (chordSlice S σ ℓ u₀ w b s) 0 b ∧
    S.IsFutureTimelikeC1On (chordSlice S σ ℓ u₀ w b s) 0 b ∧
    chordEnergy S σ ℓ u₀ w b s < 0

/-! ### Targets -/

/-- **G16: the chord slice is an actual curve.**  Read in `c = chartAt E (σ u₀)`: start on `σ` at
`σ(u₀ + sw)`, end `γ(b)`, continuous on `[0,b]`, `C¹` at every point, with chart velocity
`chordVel` throughout. -/
def ChordRegular (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ) (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ →
    ∀ b : ℝ, 0 < b → normalGeo S σ ℓ u₀ b ∈ (chartAt E (σ u₀)).source →
      (∀ t ∈ Icc 0 b, normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source) →
      ∀ s : ℝ, (∀ t ∈ Icc 0 b, chordPoint S σ ℓ u₀ w b s t ∈ (chartAt E (σ u₀)).source) →
        chordPoint S σ ℓ u₀ w b s 0 = σ (u₀ + s • w) ∧
        chordPoint S σ ℓ u₀ w b s b = normalGeo S σ ℓ u₀ b ∧
        (∀ t ∈ Icc 0 b, C1CurveAt (E := E) (chordSlice S σ ℓ u₀ w b s) t) ∧
        (∀ t ∈ Icc 0 b,
          HasDerivAt (fun r => chartAt E (σ u₀) (chordSlice S σ ℓ u₀ w b s r))
            (chordVel S σ ℓ u₀ w b s) t)

/-- **G17: the future/past sign persists.**  A continuous nowhere-zero real function that is
negative at the left endpoint stays negative on the whole closed interval: the sign cannot change
without passing through `0`, i.e. without the velocity leaving the timelike cone. -/
def FutureSignPersists : Prop :=
  ∀ (f : ℝ → ℝ) (a b : ℝ), a ≤ b → ContinuousOn f (Icc a b) →
    (∀ t ∈ Icc a b, f t ≠ 0) → f a < 0 → ∀ t ∈ Icc a b, f t < 0

/-- **G18: pointwise negative density + future at the start gives an actual future timelike
curve.**  For a curve that is `C¹` on `[0,b]`, has strictly negative pointwise density there and is
future-directed at `0`, the chord slice is `IsFutureTimelikeC1On`. -/
def ChordTimelikeOfDensity (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (c : ℝ → X) (b : ℝ), 0 < b →
    (∀ t ∈ Icc 0 b, C1CurveAt (E := E) c t) →
    IsPointwiseTimelikeOn S c 0 b →
    S.IsFutureVecC2 (c 0) (vel c 0) →
    S.IsFutureTimelikeC1On c 0 b

/-- **G21: the weighted-average identity of two uniform-density pieces.**  Along a null geodesic
`γ` on `I`, with a parallel `L`, `g(γ′, L) = −1`, `a ≤ m ≤ b`, and screen fields `V₁, V₂`, the
frozen SG-25 endpoint/junction conditions on the two correction pieces (`Z₁ a = 0`,
`Z₁ m = Z₂ m`, `Z₂ b = 0`, where `Z_i = −h_i L` is built from the frozen `corrPrim`) force

  `c₁ (m − a) + c₂ (b − m) = I(V₁; a, m) + I(V₂; m, b)`

as soon as *both* pieces have the constant density `c₁`, `c₂`.  Consequently two uniform pieces with
the fixed end `γ b` are both pointwise timelike only if the piece-index sum is negative. -/
def CorrectionWeightedAverage (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (γ : ℝ → X) (I : Set ℝ) (V₁ V₂ L : ℝ → E) (a m b c₁ c₂ : ℝ),
    S.IsSpacetimeGeodesic γ I → a < m → m < b → Icc a b ⊆ I →
    (∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = 0) →
    C1Along γ V₁ I → C1Along γ V₂ I →
    S.IsParallelAlong γ L I → (∀ t ∈ I, S.gA γ (vel γ) L t = -1) →
    (∀ t ∈ Icc a m, S.corrDensity γ V₁ (corrField L (S.corrPrim γ V₁ c₁ 0 a)) t = c₁) →
    (∀ t ∈ Icc m b, S.corrDensity γ V₂ (corrField L (S.corrPrim γ V₂ c₂
      (S.corrPrim γ V₁ c₁ 0 a m) m)) t = c₂) →
    c₁ * (m - a) + c₂ * (b - m) = S.indexForm γ V₁ a m + S.indexForm γ V₂ m b

end General

/-! ### Controls and obstruction (actual `C²` Minkowski `Smink`, inward unit sphere, `d = 2`,
`w = uStd 0`); registered before any proof -/

section Control

/-- **G19 (obstruction)**: in the actual `C²` Minkowski inward sphere (i) the SG-35 broken family has
`E″(0) = −42/121 < 0`; (ii) nevertheless its slice at `t = 3/2` is *spacelike* for `s ≠ 0`; (iii)
the two-piece uniform-density corrected family with fixed end `γ(2)` satisfies
`c₁ · 1 + c₂ · 1 = I(V₁;0,1) + I(V₂;1,2) = 79/121 > 0`, so the two pieces cannot both be pointwise
timelike. -/
def SurfaceStartObstruction : Prop :=
  -- (i) SG-35 energy second derivative at the surface start
  HasDerivAt (deriv (surfStartEnergy Smink sphS ellIn 0 (uStd 0) ctlV₁ ctlV₂ (1 / 2) 1 2))
    (-42 / 121) 0 ∧
  -- (ii) the slice at t = 3/2 of the SG-35 family is spacelike
  (∀ s : ℝ, s ≠ 0 →
    0 < Smink.gA (fun t => surfStartVar Smink sphS ellIn 0 (uStd 0) ctlV₁ ctlV₂ (1 / 2) 1 s t)
      (vel (E := E4)
        (fun t => surfStartVar Smink sphS ellIn 0 (uStd 0) ctlV₁ ctlV₂ (1 / 2) 1 s t))
      (vel (E := E4)
        (fun t => surfStartVar Smink sphS ellIn 0 (uStd 0) ctlV₁ ctlV₂ (1 / 2) 1 s t)) (3 / 2)) ∧
  -- (iii) the piece-index sum (the weighted-average identity's right-hand side)
  Smink.indexForm (normalGeo Smink sphS ellIn 0) ctlV₁ 0 1 +
    Smink.indexForm (normalGeo Smink sphS ellIn 0) ctlV₂ 1 2 = 79 / 121

/-- **G20 (witness)**: in the same actual `C²` Minkowski inward sphere with `b = 2`, the chord from
`σ(s)` to `γ(2)` is an actual chord surface connection: `∃ δ > 0`, `IsChordSurfaceConnection`. -/
def ChordConnectionWitness : Prop :=
  ∃ δ : ℝ, IsChordSurfaceConnection Smink sphS ellIn 0 (uStd 0) 2 δ

/-- The chord `Smink` closed form: `chordRead` at `b = 2` is
`(0, s, 0, √(1 − s²)) + (t/2) • (2, −s, 0, −1 − √(1 − s²))` read in the identity chart. -/
def ChordClosedForm : Prop :=
  ∀ s t : ℝ,
    chordRead Smink sphS ellIn 0 (uStd 0) 2 s t =
      ![0, s, 0, Real.sqrt (1 - s ^ 2)] +
        (t / 2) • (![2, -s, 0, -1 - Real.sqrt (1 - s ^ 2)] : E4)

/-- All SG-36 controls. -/
def SG36Controls : Prop :=
  SurfaceStartObstruction ∧ ChordClosedForm

end Control

end SG36Spec

end SingularityLab.Geometry
