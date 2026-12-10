import SingularityLab.Geometry.SG36SpecC
import SingularityLab.Geometry.SG23CtlSpec

/-!
# SG-37 C1 (P-03 main line, general Q2, bounded): a uniform second-order criterion for the actual
chord in a general `C²` space-time

Written and type-checked **before** any SG-37 proof ("C1" = per-round prior registration, not
`C¹` regularity).  Same actual objects as SG-36: a `C²` space-time `S`, a surface `σ` with null
normal `ℓ` at `u₀` (`IsNullNormalSurfaceAt`), surface direction `w`, the maximal null normal
geodesic `γ = normalGeo S σ ℓ u₀`, the fixed end `γ(b)`, and the SG-36 chord
`chordRead`/`chordPoint`/`chordSlice` in the fixed chart `c = chartAt E (σ u₀)`.  No exponential map
is used anywhere (in particular no `C²` regularity of `exp` is assumed).

## Targets (general `S`)

* G22 = SG-36's **original** C1 target `SG36Spec.ChordTimelikeOfDensity S` (unchanged statement):
  `C¹` + pointwise timelike + future at the start ⇒ `IsFutureTimelikeC1On`, **without** SG-36's
  extra C1b premise (continuity of the moving preferred-chart time pairing).  Nothing is claimed
  about that continuity itself.
* G23 `UniformSecondOrderSign` (abstract analytic lemma, bound to the actual chord by G24–G26):
  joint `C²` near `{0} × [0,b]` + `F(0,t) = 0`, `∂ₛF(0,t) = 0`, `∂ₛ²F(0,t) < 0` for every `t`
  ⇒ one `δ` that works for **all** `t ∈ [0,b]` (uniform in the curve parameter).
* G24 `ChordDensityBinding`: the actual preferred-chart velocity norm of the actual chord slice equals
  the fixed-chart `chordDensity`; for negative density, the actual `IsFutureVecC2` (relative to
  `timeField`) is equivalent to the fixed-chart pairing `chordTimePair < 0`.
* G25 `ChordDensityC2`: `(s,t) ↦ chordDensity` is jointly `C²` at `(0,t)` whenever the base chord
  point is in the chart target (from the `C²` metric and the `C²` surface reading).
* G26 `ChordUniformCriterion`: null base chord + vanishing first order + strictly negative second
  order at every `t ∈ [0,b]` + future base pairing at the start ⇒ `∃ δ, IsChordSurfaceConnection`
  (start on `σ`, end `γ(b)`, continuous, `C¹`, pointwise timelike, future, negative energy for every
  `0 < |s| < δ`).  Chart conditions (end in `c.source`, base chord in `c.target`) are explicit; the
  moved start `σ(u₀ + s w) ∈ c.source` and the slice chart conditions are **derived** for small `s`.

## Controls (same actual curved object `SG23Spec.Spw`, the `C²` plane wave `q ≡ 2`)

Brinkmann coordinates `(u, v, x, y)`, `g = −H du² − 2 du dv + dx² + dy²`, `H = x² + y²`; nonzero
curvature `R(e_x, γ′)γ′ = e_x`, `Ric(γ′, γ′) = 2` along the base geodesic.  Surface
`σ(p,q) = (0, −(p²+q²)/2, p, q)`, null normal `ℓ(p,q) = (1, 0, −p, −q)`, `χ = −1`, `θ = −2`,
`γ(t) = (t, 0, 0, 0)`; chord density `s²(1/b² − 1/b − (1 − t/b)²)` — the last term is the plane-wave
curvature (focusing) contribution.

* Direct (before any general proof): surface data, closed forms, witness at `b = 2` for every `s ≠ 0`,
  exact energy `−(7/12)s²`.
* Consumer (must go through G26): hypotheses of G26 checked, `∃ δ, IsChordSurfaceConnection`.
* Negative controls: N1 zero parameter null; N2 reversed (past-directed relative to `timeField`);
  N3 negative energy `−s²/120` but locally spacelike at `b = 4/5`; N3b focal boundary `b = 1`
  (density vanishes at `t = b`); N4 missing uniform remainder control (abstract function, not a
  curve); N5 endpoint-free future curve misses `γ(2)`; N5b splice through `γ` contains a null arc.

**Not claimed**: a criterion when the base chord is not null (in a general chart `γ` is not
chart-straight); any statement about Q3–Q5, global incompleteness, complete `C²` HP, pre-focal
sharpness.  P-03 OPEN; P-07+ `OPEN_WITH_CONTROLS`; no weakening or novelty.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG37Spec

open ContinuousLinearMap Filter Topology Set SG31Spec SG32Spec SG33Spec SG34Spec SG35Spec SG36Spec
open Minkowski (E4 ev)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-! ### Constructions (transparent) -/

/-- (Construction) the chord density read in the fixed chart `c = chartAt E (σ u₀)`:
`g_c(chordRead s t)(chordVel s, chordVel s)`. -/
noncomputable def chordDensity (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (b s t : ℝ) : ℝ :=
  (S.met (σ u₀)).g (chordRead S σ ℓ u₀ w b s t) (chordVel S σ ℓ u₀ w b s)
    (chordVel S σ ℓ u₀ w b s)

/-- (Construction) the time pairing in the fixed chart `c` with the chart's own time field:
`g_c(chordRead s t)(T_c(chordRead s t), chordVel s)`. -/
noncomputable def chordTimePair (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (b s t : ℝ) : ℝ :=
  (S.met (σ u₀)).g (chordRead S σ ℓ u₀ w b s t)
    (S.timeField (chartAt E (σ u₀)) (chart_mem_atlas E (σ u₀)) (chordRead S σ ℓ u₀ w b s t))
    (chordVel S σ ℓ u₀ w b s)

/-! ### Targets -/

/-- **G23: uniform second-order sign** (abstract analytic lemma).  Joint `C²` at every `(0,t)`,
`t ∈ [0,b]`, with `F(0,t) = 0`, `∂ₛF(0,t) = 0` and `∂ₛ²F(0,t) < 0` gives a single `δ` such that
`F(s,t) < 0` for all `0 < |s| < δ` and **all** `t ∈ [0,b]`. -/
def UniformSecondOrderSign : Prop :=
  ∀ (F : ℝ → ℝ → ℝ) (b : ℝ), 0 ≤ b →
    (∀ t ∈ Icc 0 b, ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2) (0, t)) →
    (∀ t ∈ Icc 0 b, F 0 t = 0) →
    (∀ t ∈ Icc 0 b, deriv (fun s => F s t) 0 = 0) →
    (∀ t ∈ Icc 0 b, deriv (deriv (fun s => F s t)) 0 < 0) →
    ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ → ∀ t ∈ Icc 0 b, F s t < 0

/-- **G24: binding to the actual curve.**  If the chord read at `(s,t)` lies in the chart target,
the actual (preferred-chart) velocity norm of the actual chord slice at `t` is `chordDensity`, and for
negative density the actual future property relative to `timeField` is `chordTimePair < 0`. -/
def ChordDensityBinding (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ) (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (b s t : ℝ),
    chordRead S σ ℓ u₀ w b s t ∈ (chartAt E (σ u₀)).target →
    S.gA (chordSlice S σ ℓ u₀ w b s) (vel (chordSlice S σ ℓ u₀ w b s))
        (vel (chordSlice S σ ℓ u₀ w b s)) t = chordDensity S σ ℓ u₀ w b s t ∧
      (chordDensity S σ ℓ u₀ w b s t < 0 →
        (S.IsFutureVecC2 (chordSlice S σ ℓ u₀ w b s t) (vel (chordSlice S σ ℓ u₀ w b s) t) ↔
          chordTimePair S σ ℓ u₀ w b s t < 0))

/-- **G25: joint `C²` regularity of the chord density** at `(0,t)` (from the `C²` chart metric and
the `C²` surface reading of `IsNullNormalSurfaceAt`). -/
def ChordDensityC2 (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ) (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (b t : ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ →
    chordRead S σ ℓ u₀ w b 0 t ∈ (chartAt E (σ u₀)).target →
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => chordDensity S σ ℓ u₀ w b p.1 p.2) (0, t)

/-- **G26: the uniform second-order chord criterion** in a general `C²` space-time. -/
def ChordUniformCriterion (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ) (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (b : ℝ), 0 < b →
    IsNullNormalSurfaceAt S σ ℓ u₀ →
    normalGeo S σ ℓ u₀ b ∈ (chartAt E (σ u₀)).source →
    (∀ t ∈ Icc 0 b, chordRead S σ ℓ u₀ w b 0 t ∈ (chartAt E (σ u₀)).target) →
    (∀ t ∈ Icc 0 b, chordDensity S σ ℓ u₀ w b 0 t = 0) →
    (∀ t ∈ Icc 0 b, deriv (fun s => chordDensity S σ ℓ u₀ w b s t) 0 = 0) →
    (∀ t ∈ Icc 0 b, deriv (deriv (fun s => chordDensity S σ ℓ u₀ w b s t)) 0 < 0) →
    chordTimePair S σ ℓ u₀ w b 0 0 < 0 →
    ∃ δ : ℝ, IsChordSurfaceConnection S σ ℓ u₀ w b δ

/-- **SG-37 main root**: G22 (SG-36 original C1 statement) ∧ G23 ∧ G24 ∧ G25 ∧ G26. -/
def SG37MainRoot (S : LorentzSpacetimeC2 E X) : Prop :=
  ChordTimelikeOfDensity S ∧ UniformSecondOrderSign ∧ ChordDensityBinding S ∧ ChordDensityC2 S ∧
    ChordUniformCriterion S

end General

/-! ### Controls in the actual `C²` plane wave `SG23Spec.Spw` (`q ≡ 2`, curved); registered before
any proof -/

section Control

/-- (Input) the surface `σ(p,q) = (0, −(p²+q²)/2, p, q)` (Brinkmann coordinates `(u,v,x,y)`). -/
noncomputable def sigPW (u : Fin 2 → ℝ) : E4 := ![0, -(u 0 ^ 2 + u 1 ^ 2) / 2, u 0, u 1]

/-- (Input) the null normal field `ℓ(p,q) = (1, 0, −p, −q)`. -/
noncomputable def ellPW (u : Fin 2 → ℝ) : E4 := ![1, 0, -u 0, -u 1]

/-- **Ctl-A: surface data in the same actual curved object.**  Premises, orthonormal tangent basis,
`χ = −1`, `θ = −2`, complete null normal geodesic `t ↦ (t,0,0,0)`, and nonzero curvature along it:
`R(e_x, γ′)γ′ = e_x`, `Ric(γ′,γ′) = 2`. -/
def PWSurfaceData : Prop :=
  IsNullNormalSurfaceAt SG23Spec.Spw sigPW ellPW 0 ∧ IsOrthonormalTangent SG23Spec.Spw sigPW 0 uStd ∧
  chiMat SG23Spec.Spw sigPW ellPW 0 uStd = -1 ∧ nullExpansion SG23Spec.Spw sigPW ellPW 0 uStd = -2 ∧
  normalDom SG23Spec.Spw sigPW ellPW 0 = univ ∧
  (∀ t : ℝ, normalGeo SG23Spec.Spw sigPW ellPW 0 t = ![t, 0, 0, 0]) ∧
  (∀ t : ℝ, SG23Spec.Spw.riemA (normalGeo SG23Spec.Spw sigPW ellPW 0) (fun _ => (ev 2 : E4))
    (vel (normalGeo SG23Spec.Spw sigPW ellPW 0)) (vel (normalGeo SG23Spec.Spw sigPW ellPW 0)) t =
      ev 2) ∧
  ∀ t : ℝ, SG23Spec.Spw.ricA (normalGeo SG23Spec.Spw sigPW ellPW 0) t = 2

/-- **Ctl-B: chord closed forms** (`b > 0`, `w = uStd 0`). -/
def PWChordClosedForm : Prop :=
  ∀ b s t : ℝ, 0 < b →
    chordRead SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s t =
      ![t, -(s ^ 2 / 2) * (1 - t / b), s * (1 - t / b), 0] ∧
    chordDensity SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s t =
      s ^ 2 * (1 / b ^ 2 - 1 / b - (1 - t / b) ^ 2) ∧
    chordTimePair SG23Spec.Spw sigPW ellPW 0 (uStd 0) b s t =
      -(s ^ 2 / (2 * b)) - (1 + s ^ 2 * (1 - t / b) ^ 2) / 2

/-- **Ctl-C: direct witness** (`b = 2`): an actual chord surface connection for every `δ > 0`. -/
def PWChordWitness : Prop :=
  ∀ δ : ℝ, 0 < δ → IsChordSurfaceConnection SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 δ

/-- **Ctl-D: exact energy** of the `b = 2` chord slices. -/
def PWChordEnergy : Prop :=
  ∀ s : ℝ, chordEnergy SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 s = -(7 / 12) * s ^ 2

/-- **Consumer (through G26)**: the hypotheses of G26 hold for the curved control at `b = 2` and the
general criterion yields an actual chord surface connection. -/
def PWChordViaCriterion : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 2, chordDensity SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 0 t = 0) ∧
  (∀ t ∈ Icc (0 : ℝ) 2,
    deriv (fun s => chordDensity SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 s t) 0 = 0) ∧
  (∀ t ∈ Icc (0 : ℝ) 2,
    deriv (deriv (fun s => chordDensity SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 s t)) 0 =
      -2 * (1 / 4 + (1 - t / 2) ^ 2)) ∧
  chordTimePair SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 0 0 = -1 / 2 ∧
  ∃ δ : ℝ, IsChordSurfaceConnection SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 δ

/-- **N1: zero parameter is null** (`s = 0` slice is not pointwise timelike). -/
def PWZeroParamNull : Prop :=
  (∀ t : ℝ, chordDensity SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 0 t = 0) ∧
  ¬ IsPointwiseTimelikeOn SG23Spec.Spw (chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 0) 0 2

/-- (Input) the reversed `b = 2` chord slice `r ↦ chordSlice s (2 − r)` (from `γ(2)` to `σ(s)`). -/
noncomputable def revSlice (s : ℝ) : ℝ → E4 :=
  fun r => chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) 2 s (2 - r)

/-- **N2: future reversed.**  For `s ≠ 0` the reversed slice is pointwise timelike but past-directed
relative to `timeField` at every point. -/
def PWReversedPast : Prop :=
  ∀ s : ℝ, s ≠ 0 →
    revSlice s 0 = normalGeo SG23Spec.Spw sigPW ellPW 0 2 ∧ revSlice s 2 = sigPW (0 + s • uStd 0) ∧
    IsPointwiseTimelikeOn SG23Spec.Spw (revSlice s) 0 2 ∧
    (∀ t ∈ Icc (0 : ℝ) 2, ¬ SG23Spec.Spw.IsFutureVecC2 (revSlice s t) (vel (revSlice s) t)) ∧
    ¬ SG23Spec.Spw.IsFutureTimelikeC1On (revSlice s) 0 2

/-- **N3: negative energy but locally spacelike** (`b = 4/5`): energy `−s²/120 < 0`, but the slice is
spacelike at `t = b` and the second-order coefficient of G26 is positive there. -/
def PWNegEnergySpacelike : Prop :=
  (∀ s : ℝ, s ≠ 0 →
    chordEnergy SG23Spec.Spw sigPW ellPW 0 (uStd 0) (4 / 5) s = -(s ^ 2 / 120) ∧
    0 < SG23Spec.Spw.gA (chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) (4 / 5) s)
      (vel (chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) (4 / 5) s))
      (vel (chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) (4 / 5) s)) (4 / 5) ∧
    ¬ IsPointwiseTimelikeOn SG23Spec.Spw
      (chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) (4 / 5) s) 0 (4 / 5)) ∧
  0 < deriv (deriv (fun s => chordDensity SG23Spec.Spw sigPW ellPW 0 (uStd 0) (4 / 5) s (4 / 5))) 0

/-- **N3b: focal boundary** (`b = 1`): the density vanishes at `t = b` for every `s` and the
second-order coefficient of G26 is `0` there. -/
def PWFocalBoundary : Prop :=
  (∀ s : ℝ, chordDensity SG23Spec.Spw sigPW ellPW 0 (uStd 0) 1 s 1 = 0 ∧
    ¬ IsPointwiseTimelikeOn SG23Spec.Spw (chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) 1 s) 0 1) ∧
  deriv (deriv (fun s => chordDensity SG23Spec.Spw sigPW ellPW 0 (uStd 0) 1 s 1)) 0 = 0

/-- (Input) an abstract function with pointwise-in-`t` second-order data but no joint regularity. -/
noncomputable def nuF (s t : ℝ) : ℝ := if t = 0 then -s ^ 2 else s ^ 2 * (s ^ 2 - t)

/-- **N4: missing uniform remainder control** (abstract analytic counterexample, not a curve):
the pointwise hypotheses of G23 hold for every `t ∈ [0,1]`, yet no single `δ` works. -/
def NoUniformRemainder : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, nuF 0 t = 0) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, deriv (fun s => nuF s t) 0 = 0) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, deriv (deriv (fun s => nuF s t)) 0 < 0) ∧
  ¬ ∃ δ > (0 : ℝ), ∀ s : ℝ, s ≠ 0 → |s| < δ → ∀ t ∈ Icc (0 : ℝ) 1, nuF s t < 0

/-- (Input) the endpoint-free curve `t ↦ σ(s) + t e_u`. -/
noncomputable def freeSlice (s : ℝ) : ℝ → E4 := fun t => sigPW (0 + s • uStd 0) + t • ev 0

/-- **N5: endpoint-free.**  Future timelike from `σ(s)` is cheap; it misses the fixed end `γ(2)`. -/
def PWEndpointFree : Prop :=
  ∀ s : ℝ, s ≠ 0 →
    freeSlice s 0 = sigPW (0 + s • uStd 0) ∧ SG23Spec.Spw.IsFutureTimelikeC1On (freeSlice s) 0 2 ∧
    freeSlice s 2 ≠ normalGeo SG23Spec.Spw sigPW ellPW 0 2

/-- (Input) a splice: the `b = 1` chord to `γ(1)`, then `γ` itself on `[1, 2]`. -/
noncomputable def brokenSlice (s : ℝ) : ℝ → E4 := fun t =>
  if t ≤ 1 then chordSlice SG23Spec.Spw sigPW ellPW 0 (uStd 0) 1 s t
  else normalGeo SG23Spec.Spw sigPW ellPW 0 t

/-- **N5b: splice through `γ`.**  Start on `σ`, end `γ(2)`, continuous, but null on `(1, 2)`. -/
def PWBrokenSplice : Prop :=
  ∀ s : ℝ,
    brokenSlice s 0 = sigPW (0 + s • uStd 0) ∧ brokenSlice s 2 = normalGeo SG23Spec.Spw sigPW ellPW 0 2 ∧
    ContinuousOn (brokenSlice s) (Icc 0 2) ∧
    (∀ t ∈ Ioo (1 : ℝ) 2,
      SG23Spec.Spw.gA (brokenSlice s) (vel (brokenSlice s)) (vel (brokenSlice s)) t = 0) ∧
    ¬ IsPointwiseTimelikeOn SG23Spec.Spw (brokenSlice s) 0 2

/-- All SG-37 direct controls (positive and negative). -/
def SG37Controls : Prop :=
  PWSurfaceData ∧ PWChordClosedForm ∧ PWChordWitness ∧ PWChordEnergy ∧ PWZeroParamNull ∧
    PWReversedPast ∧ PWNegEnergySpacelike ∧ PWFocalBoundary ∧ NoUniformRemainder ∧ PWEndpointFree ∧
    PWBrokenSplice

end Control

end SG37Spec

end SingularityLab.Geometry
