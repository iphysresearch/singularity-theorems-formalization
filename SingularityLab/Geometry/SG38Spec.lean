import SingularityLab.Geometry.SG37SpecB
import SingularityLab.Geometry.C2TwoChartDefs

/-!
# SG-38 C1 (P-03 main line, general Q2): actual variation families with a non-straight baseline,
across charts, with longitudinal corrections

Written and type-checked **before** any SG-38 proof ("C1" = per-round prior registration, not `C¹`
regularity).  SG-37 is sealed as a **fixed-chart straight-baseline chord** result (its G26 needs the
straight chart chord from `σ(u₀)` to `γ(b)` in `chartAt E (σ u₀)` to be null and `γ(b)` in that
chart).  SG-38 replaces the chord by an **arbitrary actual family** `c : ℝ → ℝ → X` of curves in the
same actual `C²` space-time `S`:

* the base slice `c 0` is the actual maximal null normal geodesic `γ = normalGeo S σ ℓ u₀` (in general
  **not** a straight chart line);
* regularity is only required **chart-locally** near every `(0,t)`, `t ∈ [0,b]`, in **some** atlas chart
  that may depend on `t` (cross-chart; no single chart has to contain the family);
* the density is the actual preferred-chart metric norm `famDensity S c s t = gA (c s) (vel (c s))
  (vel (c s)) t` (chart independent).

## Targets (general `S`)

* G27 `FamilyDensityC2`: chart-local `C²` regularity of the family (reading and `t`-velocity reading)
  at `(0,t)` ⇒ `(s,t) ↦ famDensity` is jointly `C²` at `(0,t)`.
* G28 `FamilyUniformCriterion` (cross-chart): chart-local regularity at every `(0,t)`, null base,
  vanishing first order, strictly negative second order for every `t ∈ [0,b]`, and a future base
  velocity at `t = 0` ⇒ `∃ δ` such that every slice `0 < |s| < δ` is continuous, `C¹`, pointwise
  timelike, future-directed relative to `timeField` (`IsFutureTimelikeC1On`) with negative energy.
* G29 `NormalBaseNullFuture`: along the actual null normal geodesic the actual velocity norm vanishes
  on its whole maximal domain, and `ℓ(u₀)` future (relative to `timeField`) makes its initial velocity
  future — the base data of G28 are **derived** from the surface and the geodesic, not assumed.
* G30 `NormalFamilyCriterion`: G28 for families based on `γ` (start `σ(u₀+sw)`, end `γ(b)`); null base and
  base future derived by G29.  The endpoint identities are properties of the given family (hypotheses
  passed through); timelike/future/`C¹`/energy/uniform `δ` are derived.
* G31 `LongitudinalAveraging` (abstract scalar mechanism of longitudinal corrections): (a) a negative
  integral `∫₀^b Q < 0` admits a correction profile `ν`, `ν(0) = ν(b) = 0`, with `Q − 4ν′ ≡ avg Q < 0`;
  (b) obstruction: if `∫₀^b Q ≥ 0`, every admissible `ν` leaves `Q − 4ν′ ≥ 0` somewhere.  The geometric
  identity "second-order coefficient of a longitudinally corrected family = `Q − 4ν′`" is **not** a
  general target (OPEN); it is checked only by exact closed forms in the controls.

## Controls (same actual object: the strict `C²` two-chart space-time `TwoChart.S`)

`g = −dt² + a(t)² dx² + dy² + dz²`, `a = 1 + |t|³` (not `C³` at `t = 0`), atlas `{eMinus (t<1),
ePlus (t>−1)}`, preferred chart switches at `t = 0`.  Surface `σ(p,q) = (−5/4 − q²/4, p, −5/4 + q²/4, q)`,
null normal `ℓ = (1 + q²/4, 0, 1 − q²/4, −q)` (read in `eMinus = chartAt (σ 0)`), `w = ∂_q`,
`γ(t) = (−5/4 + t, 0, −5/4 + t, 0)`, `b = 5/2`: `γ(0)` lies only in `eMinus`, `γ(b)` only in `ePlus`
(no atlas chart contains the base; SG-37 G26 inapplicable).  Family (physical coordinates)
`Φ_ν(s,t) = γ(t) + φ(t)(σ(0,s) − σ(0,0)) + s²ν(t)L`, `φ = (1 − 2t/5)³`, `L = (1/2, 0, −1/2, 0)`;
density `s²(φ′ + φ′² − 2ν′)`; the corrected `ν = nuTC` gives the constant `−(14/125)s²`, while the
uncorrected `ν = 0` is spacelike at `t = 0` (`(6/25)s²`) with the same energy `−(7/50)s²`.

**Not claimed**: the general corrected-family identity; a general construction of families from a
non-straight baseline (regularity of chart readings of `γ` beyond `C²` is not formalized); Q3–Q5;
global (in)completeness; complete `C²` HP; pre-focal sharpness.  P-03 OPEN; P-07+ is a separate track
(`SG38P07Spec`), `OPEN_WITH_CONTROLS`; no weakening or novelty.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG38Spec

open ContinuousLinearMap Filter Topology Set SG32Spec SG35Spec SG36Spec

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-! ### Constructions (transparent) -/

/-- (Construction) the actual density of slice `s` at `t`: the preferred-chart metric norm of the
actual velocity of the actual curve `c s` (chart independent). -/
noncomputable def famDensity (S : LorentzSpacetimeC2 E X) (c : ℝ → ℝ → X) (s t : ℝ) : ℝ :=
  S.gA (c s) (vel (c s)) (vel (c s)) t

/-- (Construction) the reading `(s,t) ↦ e (c s t)` of the family in a chart `e`. -/
noncomputable def famRead (e : OpenPartialHomeomorph X E) (c : ℝ → ℝ → X) (p : ℝ × ℝ) : E :=
  e (c p.1 p.2)

/-- (Construction) the `t`-velocity reading `(s,t) ↦ ∂_t e (c s t)` in a chart `e`. -/
noncomputable def famVelRead (e : OpenPartialHomeomorph X E) (c : ℝ → ℝ → X) (p : ℝ × ℝ) : E :=
  deriv (fun r => e (c p.1 r)) p.2

/-! ### Premise and conclusion predicates -/

/-- **Chart-local `C²` regularity** of the family at `(0,t)` in **some** atlas chart (the chart may
depend on `t`): the family stays in the chart source near `(0,t)`, and both the reading and the
`t`-velocity reading are jointly `C²` at `(0,t)`. -/
def IsChartC2FamilyAt (c : ℝ → ℝ → X) (t : ℝ) : Prop :=
  ∃ e : OpenPartialHomeomorph X E, e ∈ atlas E X ∧
    (∀ᶠ p in 𝓝 ((0 : ℝ), t), c p.1 p.2 ∈ e.source) ∧
    ContDiffAt ℝ 2 (famRead e c) (0, t) ∧ ContDiffAt ℝ 2 (famVelRead e c) (0, t)

/-- **Conclusion: actual timelike connection by the family.**  Every slice `0 < |s| < δ` is
continuous on `[0,b]`, `C¹` at every point of `[0,b]`, pointwise timelike, future-directed timelike
relative to `timeField`, and has negative normalized energy. -/
def IsFamilyTimelikeConnection (S : LorentzSpacetimeC2 E X) (c : ℝ → ℝ → X) (b δ : ℝ) : Prop :=
  0 < b ∧ 0 < δ ∧
  ∀ s ∈ Ioo (-δ) δ, s ≠ 0 →
    ContinuousOn (c s) (Icc 0 b) ∧ (∀ t ∈ Icc 0 b, C1CurveAt (E := E) (c s) t) ∧
    IsPointwiseTimelikeOn S (c s) 0 b ∧ S.IsFutureTimelikeC1On (c s) 0 b ∧
    S.curveEnergyC2 (c s) 0 b < 0

/-- **Conclusion: actual surface connection by the family**: the timelike connection, the base slice
is the actual null normal geodesic on `[0,b]`, and every slice starts on `σ` at `σ(u₀ + s w)` and ends
at `γ(b)`. -/
def IsFamilySurfaceConnection (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (c : ℝ → ℝ → X) (b δ : ℝ) : Prop :=
  IsFamilyTimelikeConnection S c b δ ∧
  (∀ t ∈ Icc 0 b, c 0 t = normalGeo S σ ℓ u₀ t) ∧
  ∀ s ∈ Ioo (-δ) δ, c s 0 = σ (u₀ + s • w) ∧ c s b = normalGeo S σ ℓ u₀ b

/-! ### Targets -/

/-- **G27: joint `C²` regularity of the actual density** from chart-local regularity. -/
def FamilyDensityC2 (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (c : ℝ → ℝ → X) (t : ℝ), IsChartC2FamilyAt (E := E) c t →
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => famDensity S c p.1 p.2) (0, t)

/-- **G28: uniform second-order criterion for actual families (cross-chart).** -/
def FamilyUniformCriterion (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (c : ℝ → ℝ → X) (b : ℝ), 0 < b →
    (∀ t ∈ Icc 0 b, IsChartC2FamilyAt (E := E) c t) →
    (∀ t ∈ Icc 0 b, famDensity S c 0 t = 0) →
    (∀ t ∈ Icc 0 b, deriv (fun s => famDensity S c s t) 0 = 0) →
    (∀ t ∈ Icc 0 b, deriv (deriv (fun s => famDensity S c s t)) 0 < 0) →
    S.IsFutureVecC2 (c 0 0) (vel (c 0) 0) →
    ∃ δ : ℝ, IsFamilyTimelikeConnection S c b δ

/-- **G29: null base and future base from the surface and the geodesic.** -/
def NormalBaseNullFuture (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ) (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ →
    (∀ t ∈ normalDom S σ ℓ u₀,
      S.gA (normalGeo S σ ℓ u₀) (vel (normalGeo S σ ℓ u₀)) (vel (normalGeo S σ ℓ u₀)) t = 0) ∧
    (S.IsFutureVecC2 (σ u₀) (ℓ u₀) →
      S.IsFutureVecC2 (normalGeo S σ ℓ u₀ 0) (vel (normalGeo S σ ℓ u₀) 0))

/-- **G30: the criterion for actual families based on the null normal geodesic.** -/
def NormalFamilyCriterion (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ) (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (b : ℝ)
    (c : ℝ → ℝ → X), 0 < b →
    IsNullNormalSurfaceAt S σ ℓ u₀ → S.IsFutureVecC2 (σ u₀) (ℓ u₀) →
    Icc 0 b ⊆ normalDom S σ ℓ u₀ →
    c 0 = normalGeo S σ ℓ u₀ →
    (∀ s, c s 0 = σ (u₀ + s • w)) → (∀ s, c s b = normalGeo S σ ℓ u₀ b) →
    (∀ t ∈ Icc 0 b, IsChartC2FamilyAt (E := E) c t) →
    (∀ t ∈ Icc 0 b, deriv (fun s => famDensity S c s t) 0 = 0) →
    (∀ t ∈ Icc 0 b, deriv (deriv (fun s => famDensity S c s t)) 0 < 0) →
    ∃ δ : ℝ, IsFamilySurfaceConnection S σ ℓ u₀ w c b δ

/-- **G31: the averaging mechanism of longitudinal corrections** (abstract, scalar). -/
def LongitudinalAveraging : Prop :=
  (∀ (Q : ℝ → ℝ) (b : ℝ), 0 < b → Continuous Q → (∫ r in (0 : ℝ)..b, Q r) < 0 →
    ∃ ν : ℝ → ℝ, ν 0 = 0 ∧ ν b = 0 ∧
      ∀ t, HasDerivAt ν ((Q t - (∫ r in (0 : ℝ)..b, Q r) / b) / 4) t) ∧
  (∀ (Q ν ν' : ℝ → ℝ) (b : ℝ), 0 < b → ContinuousOn Q (Icc 0 b) → ContinuousOn ν' (Icc 0 b) →
    (∀ t ∈ Icc 0 b, HasDerivAt ν (ν' t) t) → ν 0 = 0 → ν b = 0 →
    0 ≤ ∫ r in (0 : ℝ)..b, Q r → ∃ t ∈ Icc 0 b, 0 ≤ Q t - 4 * ν' t)

/-- **SG-38 main root**: G27 ∧ G28 ∧ G29 ∧ G30 ∧ G31. -/
def SG38MainRoot (S : LorentzSpacetimeC2 E X) : Prop :=
  FamilyDensityC2 S ∧ FamilyUniformCriterion S ∧ NormalBaseNullFuture S ∧
    NormalFamilyCriterion S ∧ LongitudinalAveraging

end General

/-! ### Controls in the strict `C²` two-chart space-time `TwoChart.S` (registered before any proof) -/

section Control

/-- (Input) the surface in physical coordinates `σ(p,q) = (−5/4 − q²/4, p, −5/4 + q²/4, q)`. -/
noncomputable def sigPhys (u : Fin 2 → ℝ) : StrictC2.E4 :=
  ![-5 / 4 - u 1 ^ 2 / 4, u 0, -5 / 4 + u 1 ^ 2 / 4, u 1]

/-- (Input) the surface `σ = H⁻¹ ∘ sigPhys` in the carrier. -/
noncomputable def sigTC (u : Fin 2 → ℝ) : TwoChart.Carrier := TwoChart.H.symm (sigPhys u)

/-- (Input) the null normal field read in `eMinus = chartAt (σ 0)`: `(1 + q²/4, 0, 1 − q²/4, −q)`. -/
noncomputable def ellTC (u : Fin 2 → ℝ) : StrictC2.E4 :=
  ![1 + u 1 ^ 2 / 4, 0, 1 - u 1 ^ 2 / 4, -u 1]

/-- (Input) the base curve `γ(t) = H⁻¹(−5/4 + t, 0, −5/4 + t, 0)`. -/
noncomputable def gamTC (t : ℝ) : TwoChart.Carrier := TwoChart.H.symm ![-5 / 4 + t, 0, -5 / 4 + t, 0]

/-- (Input) the variation profile `φ(t) = (1 − 2t/5)³` (`φ(0) = 1`, `φ(5/2) = 0`). -/
noncomputable def phiTC (t : ℝ) : ℝ := (1 - 2 * t / 5) ^ 3

/-- (Input) the longitudinal correction coefficient
`ν(t) = ((1 − 2t/5)³ − 1 + (18/25)(1 − (1 − 2t/5)⁵) + (14/125) t) / 2` (`ν(0) = ν(5/2) = 0`). -/
noncomputable def nuTC (t : ℝ) : ℝ :=
  ((1 - 2 * t / 5) ^ 3 - 1 + 18 / 25 * (1 - (1 - 2 * t / 5) ^ 5) + 14 / 125 * t) / 2

/-- (Input) the family in physical coordinates
`Φ_ν(s,t) = γ(t) + φ(t)(σ(0,s) − σ(0,0)) + s² ν(t) (1/2, 0, −1/2, 0)`. -/
noncomputable def famPhys (ν : ℝ → ℝ) (s t : ℝ) : StrictC2.E4 :=
  ![-5 / 4 + t - phiTC t * s ^ 2 / 4 + s ^ 2 * ν t / 2, 0,
    -5 / 4 + t + phiTC t * s ^ 2 / 4 - s ^ 2 * ν t / 2, phiTC t * s]

/-- (Input) the actual family `H⁻¹ ∘ Φ_ν` (one actual curve per `s`). -/
noncomputable def famTC (ν : ℝ → ℝ) (s t : ℝ) : TwoChart.Carrier := TwoChart.H.symm (famPhys ν s t)

/-- (Input) the reversed corrected slice `r ↦ c s (5/2 − r)` (from `γ(5/2)` to `σ(0,s)`). -/
noncomputable def revTC (s : ℝ) : ℝ → TwoChart.Carrier := fun r => famTC nuTC s (5 / 2 - r)

/-- (Input) an `x`-direction coordinate displacement family `H⁻¹(−5/4 + t, s(1 − 2t/5), −5/4 + t, 0)`. -/
noncomputable def famXTC (s t : ℝ) : TwoChart.Carrier :=
  TwoChart.H.symm ![-5 / 4 + t, s * (1 - 2 * t / 5), -5 / 4 + t, 0]

/-- **Ctl-A: surface data in the same actual object.**  Null normal surface at `u₀ = 0` (read in
`chartAt (σ 0) = eMinus`), `ℓ(0)` future relative to `timeField`, `χ(∂_q, ∂_q) = −1`, the maximal null
normal geodesic is `γ` on all of `ℝ`. -/
def TCSurfaceData : Prop :=
  IsNullNormalSurfaceAt TwoChart.S sigTC ellTC 0 ∧
  chartAt StrictC2.E4 (sigTC 0) = TwoChart.eMinus ∧
  TwoChart.S.IsFutureVecC2 (sigTC 0) (ellTC 0) ∧
  chiForm TwoChart.S sigTC ellTC 0 (uStd 1) (uStd 1) = -1 ∧
  normalDom TwoChart.S sigTC ellTC 0 = univ ∧
  ∀ t : ℝ, normalGeo TwoChart.S sigTC ellTC 0 t = gamTC t

/-- **Ctl-B: closed forms.**  Corrected density `−(14/125)s²`; uncorrected density
`s²(φ′ + φ′²)` with `φ′ = −(6/5)(1 − 2t/5)²`; equal energies `−(7/50)s²`. -/
def TCFamilyClosedForm : Prop :=
  (∀ s t : ℝ, famDensity TwoChart.S (famTC nuTC) s t = -(14 / 125) * s ^ 2) ∧
  (∀ s t : ℝ, famDensity TwoChart.S (famTC fun _ => 0) s t =
    s ^ 2 * (-(6 / 5) * (1 - 2 * t / 5) ^ 2 + 36 / 25 * (1 - 2 * t / 5) ^ 4)) ∧
  (∀ s : ℝ, TwoChart.S.curveEnergyC2 (famTC nuTC s) 0 (5 / 2) = -(7 / 50) * s ^ 2) ∧
  (∀ s : ℝ, TwoChart.S.curveEnergyC2 (famTC (fun _ => 0) s) 0 (5 / 2) = -(7 / 50) * s ^ 2)

/-- **Ctl-C: direct witness** (every `δ > 0`): an actual family surface connection, crossing charts. -/
def TCFamilyWitness : Prop :=
  ∀ δ : ℝ, 0 < δ →
    IsFamilySurfaceConnection TwoChart.S sigTC ellTC 0 (uStd 1) (famTC nuTC) (5 / 2) δ

/-- **Consumer (through G30)**: the hypotheses of G30 hold for the control family and the general
criterion yields an actual family surface connection. -/
def TCFamilyViaCriterion : Prop :=
  (∀ t ∈ Icc (0 : ℝ) (5 / 2), IsChartC2FamilyAt (E := StrictC2.E4) (famTC nuTC) t) ∧
  (∀ t ∈ Icc (0 : ℝ) (5 / 2), deriv (fun s => famDensity TwoChart.S (famTC nuTC) s t) 0 = 0) ∧
  (∀ t ∈ Icc (0 : ℝ) (5 / 2),
    deriv (deriv (fun s => famDensity TwoChart.S (famTC nuTC) s t)) 0 = -(28 / 125)) ∧
  ∃ δ : ℝ, IsFamilySurfaceConnection TwoChart.S sigTC ellTC 0 (uStd 1) (famTC nuTC) (5 / 2) δ

/-- **N1: zero parameter is null** (the base slice is `γ`, not pointwise timelike). -/
def TCZeroParamNull : Prop :=
  (∀ t : ℝ, famDensity TwoChart.S (famTC nuTC) 0 t = 0) ∧
  ¬ IsPointwiseTimelikeOn TwoChart.S (famTC nuTC 0) 0 (5 / 2)

/-- **N2: the uncorrected real variation** (same start/end) is spacelike at `t = 0` for every
`s ≠ 0`, has the same negative energy, and the G28 second-order hypothesis fails at `t = 0`. -/
def TCUncorrectedSpacelike : Prop :=
  (∀ s : ℝ, s ≠ 0 →
    famTC (fun _ => 0) s 0 = sigTC (0 + s • uStd 1) ∧ famTC (fun _ => 0) s (5 / 2) = gamTC (5 / 2) ∧
    0 < famDensity TwoChart.S (famTC fun _ => 0) s 0 ∧
    ¬ IsPointwiseTimelikeOn TwoChart.S (famTC (fun _ => 0) s) 0 (5 / 2) ∧
    TwoChart.S.curveEnergyC2 (famTC (fun _ => 0) s) 0 (5 / 2) < 0) ∧
  0 < deriv (deriv (fun s => famDensity TwoChart.S (famTC fun _ => 0) s 0)) 0

/-- **N3: future reversed.**  For `s ≠ 0` the reversed corrected slice is pointwise timelike but
past-directed relative to `timeField` at every point. -/
def TCReversedPast : Prop :=
  ∀ s : ℝ, s ≠ 0 →
    IsPointwiseTimelikeOn TwoChart.S (revTC s) 0 (5 / 2) ∧
    (∀ t ∈ Icc (0 : ℝ) (5 / 2), ¬ TwoChart.S.IsFutureVecC2 (revTC s t) (vel (revTC s) t)) ∧
    ¬ TwoChart.S.IsFutureTimelikeC1On (revTC s) 0 (5 / 2)

/-- **N4: family choice matters.**  The `x`-direction coordinate displacement (same start on `σ`,
same end `γ(5/2)`) has density `(4/25) s² a(−5/4 + t)² > 0`: spacelike everywhere for `s ≠ 0`. -/
def TCDirectionX : Prop :=
  ∀ s : ℝ, s ≠ 0 →
    famXTC s 0 = sigTC (0 + s • uStd 0) ∧ famXTC s (5 / 2) = gamTC (5 / 2) ∧
    (∀ t : ℝ, famDensity TwoChart.S famXTC s t = 4 / 25 * s ^ 2 * StrictC2.a (-5 / 4 + t) ^ 2) ∧
    ∀ t ∈ Icc (0 : ℝ) (5 / 2), 0 < famDensity TwoChart.S famXTC s t

/-- **N5: cross-chart, non-straight baseline (scope evidence).**  No atlas chart contains the base on
`[0, 5/2]`; `γ(5/2)` is outside `chartAt (σ 0)` (the SG-37 G26 premise fails); the `ePlus` reading of
`γ` is not straight; along every slice the preferred chart switches from `eMinus` to `ePlus`. -/
def TCCrossChart : Prop :=
  (∀ e ∈ atlas StrictC2.E4 TwoChart.Carrier, ∃ t ∈ Icc (0 : ℝ) (5 / 2), gamTC t ∉ e.source) ∧
  normalGeo TwoChart.S sigTC ellTC 0 (5 / 2) ∉ (chartAt StrictC2.E4 (sigTC 0)).source ∧
  TwoChart.ePlus (gamTC (3 / 2)) ≠
    (1 / 2 : ℝ) • (TwoChart.ePlus (gamTC 1) + TwoChart.ePlus (gamTC 2)) ∧
  ∀ s : ℝ, chartAt StrictC2.E4 (famTC nuTC s 0) = TwoChart.eMinus ∧
    chartAt StrictC2.E4 (famTC nuTC s (5 / 2)) = TwoChart.ePlus

/-- All SG-38 direct controls (positive and negative). -/
def SG38Controls : Prop :=
  TCSurfaceData ∧ TCFamilyClosedForm ∧ TCFamilyWitness ∧ TCZeroParamNull ∧ TCUncorrectedSpacelike ∧
    TCReversedPast ∧ TCDirectionX ∧ TCCrossChart

end Control

end SG38Spec

end SingularityLab.Geometry
