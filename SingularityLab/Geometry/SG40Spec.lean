import SingularityLab.Geometry.SG39Spec
import SingularityLab.Geometry.C2CausalDefs

/-!
# SG-40 C1 (P-03 main line, Q2, bounded): the actual corrected SG-35 surface-start family and a
weak-regularity uniform bridge to actual piecewise `C¹` future timelike connections

Written and type-checked **before** any SG-40 proof ("C1" = per-round prior registration, not `C¹`
regularity).  SG-39 closed the Q2 bridge only at the level of second-order density coefficients:
the correction clause of G35(a) was never instantiated for any SG-35 family (review M2), and there
was no uniform small-parameter criterion below the SG-38 joint-`C²` premise.

## Targets (general actual `C²` space-time `S`)

* G36a `SurfFamChartRegular`: on every open piece and in **every** atlas chart containing the base
  point, the actual SG-35 family `surfFam` has fixed-`t` `C²` readings in `s` (position and
  `t`-velocity) and `t`-differentiable slices (the fixed-`t` regularity left open in SG-39).
* G36 `CorrectedSurfaceFamily`: the explicit corrected family `corrSurfFam` (chart-linear correction
  `s² ν L₁` in the head chart `c₀ = chartAt E (σ u₀)` on `t ≤ t₁`, `s² ν L₂` in an atlas chart
  `e₂` on `t > t₁`) on the same `S`, `σ`, `γ = normalGeo`: start on `σ(u₀ + s w)`, end fixed at
  `γ(b)`, slices continuous on `[0,b]` (exact splice at `t₁` from the affine compatibility of the
  transition along `L` — a hypothesis on the atlas, not on the family), central curve `γ`,
  variation field `V₁`/`V₂`, `IsChartCorrectionAt` at every point of the open pieces, and
  `famSecond c′ = famSecond c − 4ν′` there.
* G36b `CorrectionClauseInstance`: the G35(a) profile exists **and** its correction clause is
  instantiated by `corrSurfFam` (non-vacuous): `famSecond c′ ≡ 2·surfaceIndex/b` on the pieces.
* G37 `CorrectedPieceCriterion` (bridge, weaker than joint `C²`): for a chart-`e` correction
  `chartCorr e F ν L` of an actual family `F` over an actual geodesic, assuming only continuity of
  the chart readings and of the `t`-velocity reading on a box, and `s`-direction second derivatives
  of the **uncorrected** density with a jointly continuous second derivative (no `t`-regularity of
  any `s`-derivative): (a) the uniform second-order expansion of the corrected density with
  coefficient `D₂(0,t) − 4ν′(t)` (uniform remainder control, proved by compactness), and (b) if this
  coefficient is negative on `[a,b]` and the base is future at `a`, a single `δ` such that every
  slice `0 < |s| < δ` is an actual `C¹` future timelike piece on `[a,b]` (`TLPiece`).
* G38 `SurfaceFamilyConnection` (Q2 for the actual corrected SG-35 family): screen fields
  (`g(Vᵢ, γ′) ≡ 0`), future `ℓ(u₀)`, the chart data of G36 and `surfaceIndex < 0` give a G35(a)
  profile `ν` whose correction clause holds for `corrSurfFam`, and a single `δ` such that every
  slice `0 < |s| < δ` is an actual piecewise `C¹` future timelike curve (`IsPWFutureTimelikeC2`)
  from `σ(u₀ + s w)` to `γ(b)`.
* Root `SG40MainRoot S = G36a ∧ G36 ∧ G36b ∧ G37 ∧ G38`.

## Controls (same actual object `TwoChart.S`, strict `C²`, two charts; frozen `σ = sigTC`,
`ℓ = ellTC`, `γ = gamTC`, `b = 5/2`; mixed direction `w_B`, `V_B`; `τ = 1`, `t₁ = 2`)

* Ctl-1 `TCCorrectionData` (direct): the correction direction `lB = (0,0,−1,0)` (zero time component)
  is normalized against `γ′` in **both** atlas charts, the transition `eMinus → ePlus` is affine along
  it, it is spacelike (`g(lB,lB) = 1`; only `g(L,γ′) = −1` is used), and the corrected family keeps
  both endpoints for every admissible profile.
* N-splice `TCNaiveSplice` (direct): with SG-39's `lVec` (nonzero time component) the transition is
  not affine along it, and the two chart corrections of the base family differ at the switch
  (`s ≠ 0`): naive chart-wise splicing is discontinuous.
* N-unif `TCNoUniformRemainder` (direct): an actual family in `TwoChart.S` with fixed-`t` coefficients
  `(0, −2)` at every `t ∈ [0,1]` but no uniform `δ` (its density is positive at `t = s`).
* N-rev `TCReversedPast` (direct): with the reversed time orientation `revC2 TwoChart.S` the base is
  past at `0`, and future in `TwoChart.S` excludes future in the reversal for nonzero causal vectors.
* N-null `TCZeroSliceNull` (direct): the slice `s = 0` of the corrected family is `γ`, with density `0`.
* N-energy `TCNegEnergySpacelike` (direct): the **uncorrected** mixed SG-35 family has
  `surfaceIndex < 0` and negative energy for all small `s ≠ 0`, yet positive density at a radial point
  for all small `s ≠ 0` (locally spacelike).
* Consumers (through the SG-40 general theorems): `TCCorrectedInstance` (G36a/G36/G36b: the G35(a)
  clause instantiated in `TwoChart.S`, coefficient `≡ avgB < 0`, the correction holding in **both**
  atlas charts on the overlap) and `TCCorrectedConnection` (G38: actual piecewise `C¹` future
  timelike slices from `σ(s w_B)` to `γ(5/2)` across both charts; not future for `revC2`).

Honest scope: in `TwoChart.S` curvature only defocuses; in the mixed direction the curvature term
`a a″ f²` is visible in `q_V`, but the negativity comes from the flat `z` sector and `χ` — the
controls are **not** curvature-driven.  The general splice needs the affine compatibility hypothesis;
splicing across a nonlinear transition (smooth division by `s²`) stays OPEN.  Q3–Q5, complete `C²`
HP, pre-focal sharpness: OPEN.  No weakening or novelty is claimed.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG40Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory
open SG32Spec SG34Spec SG35Spec SG36Spec SG38Spec SG39Spec

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-! ### Constructions (transparent) -/

/-- (Construction) chart-`e` linear correction of an actual family: `e⁻¹(e(c s t) + s² ν(t) L(t))`. -/
noncomputable def chartCorr (e : OpenPartialHomeomorph X E) (c : ℝ → ℝ → X) (ν : ℝ → ℝ)
    (L : ℝ → E) (s t : ℝ) : X :=
  e.symm (e (c s t) + (s ^ 2 * ν t) • L t)

/-- (Construction) **the corrected SG-35 surface-start family**: correction `s² ν L₁` in the head
chart `c₀ = chartAt E (σ u₀)` for `t ≤ t₁`, correction `s² ν L₂` in the atlas chart `e₂` for
`t > t₁`. -/
noncomputable def corrSurfFam (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (V₁ V₂ : ℝ → E) (τ t₁ : ℝ)
    (e₂ : OpenPartialHomeomorph X E) (ν : ℝ → ℝ) (L₁ L₂ : ℝ → E) (s t : ℝ) : X :=
  if t ≤ t₁ then chartCorr (chartAt E (σ u₀)) (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) ν L₁ s t
  else chartCorr e₂ (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) ν L₂ s t

/-- (Construction) the actual space-time with the **reversed time orientation** (`−timeField`). -/
noncomputable def revC2 (S : LorentzSpacetimeC2 E X) : LorentzSpacetimeC2 E X where
  metric := S.metric
  domain := S.domain
  compat := S.compat
  timeField := fun e he y => -S.timeField e he y
  timeField_timelike := fun e he y hy => by simpa using S.timeField_timelike e he y hy
  timeField_cont := fun e he => (S.timeField_cont e he).neg
  timeField_compat := fun e he e' he' y hy => by simpa using S.timeField_compat e he e' he' y hy

/-! ### Premise predicates -/

/-- **Affine compatibility of the transition `e₁ → e₂` along the correction direction** near the
reading `y₀`: on a neighbourhood `U ⊆ e₁.target` of `y₀`, moving along `v₁` in `e₁` is moving along
`v₂` in `e₂`.  (A hypothesis on the atlas and the direction only.) -/
def IsAffineAlongAt (e₁ e₂ : OpenPartialHomeomorph X E) (y₀ v₁ v₂ : E) : Prop :=
  ∃ U ∈ 𝓝 y₀, U ⊆ e₁.target ∧ ∀ y ∈ U, ∀ a : ℝ, y + a • v₁ ∈ U →
    e₁.symm y ∈ e₂.source ∧ e₁.symm (y + a • v₁) ∈ e₂.source ∧
      e₂ (e₁.symm (y + a • v₁)) = e₂ (e₁.symm y) + a • v₂

/-- **Chart-specific** normalized correction (the body of `IsChartCorrectionAt` with the chart
`e` fixed). -/
def IsChartCorrectionIn (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (c c' : ℝ → ℝ → X) (t : ℝ) (ν : ℝ → ℝ) : Prop :=
  ∃ (he : e ∈ atlas E X) (N : ℝ → ℝ → E) (L : ℝ → E),
    (∀ᶠ p in 𝓝 ((0 : ℝ), t), c p.1 p.2 ∈ e.source ∧ c' p.1 p.2 ∈ e.source ∧
      e (c' p.1 p.2) = e (c p.1 p.2) + p.1 ^ 2 • N p.1 p.2) ∧
    (∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun r => e (c s r)) t ∧
      DifferentiableAt ℝ (fun r => N s r) t) ∧
    ContDiffAt ℝ 2 (fun s => e (c s t)) 0 ∧ ContDiffAt ℝ 2 (fun s => famVelRead e c (s, t)) 0 ∧
    ContDiffAt ℝ 2 (fun s => N s t) 0 ∧ ContDiffAt ℝ 2 (fun s => deriv (fun r => N s r) t) 0 ∧
    (∀ᶠ r in 𝓝 t, N 0 r = ν r • L r) ∧ DifferentiableAt ℝ ν t ∧ DifferentiableAt ℝ L t ∧
    (∀ᶠ r in 𝓝 t, (S.metric e he).g (e (c 0 r)) (L r) (deriv (fun r' => e (c 0 r')) r) = -1)

/-! ### Targets -/

/-- **G36a: fixed-`t` chart regularity of the actual SG-35 family** on the open pieces, in every
atlas chart containing the base point. -/
def SurfFamChartRegular (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ) (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ →
    ∀ (V₁ V₂ : ℝ → E) (τ t₁ b : ℝ),
      C1Along (normalGeo S σ ℓ u₀) V₁ (normalDom S σ ℓ u₀) →
      C1Along (normalGeo S σ ℓ u₀) V₂ (normalDom S σ ℓ u₀) →
      0 < τ → τ < t₁ → t₁ < b → b ∈ normalDom S σ ℓ u₀ →
      (∀ t ∈ Icc 0 τ, normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source) →
      ∀ t ∈ pieceSet τ t₁ b, ∀ e : OpenPartialHomeomorph X E, e ∈ atlas E X →
        normalGeo S σ ℓ u₀ t ∈ e.source →
        (∀ᶠ p in 𝓝 ((0 : ℝ), t), surfFam S σ ℓ u₀ w V₁ V₂ τ t₁ p.1 p.2 ∈ e.source) ∧
        (∀ᶠ s in 𝓝 (0 : ℝ),
          DifferentiableAt ℝ (fun r => e (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁ s r)) t) ∧
        ContDiffAt ℝ 2 (fun s => e (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁ s t)) 0 ∧
        ContDiffAt ℝ 2 (fun s => famVelRead e (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) (s, t)) 0

/-- **G36: the corrected actual SG-35 family** (construction properties for every admissible
profile `ν`). -/
def CorrectedSurfaceFamily (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ) (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ →
    ∀ (V₁ V₂ : ℝ → E) (τ t₁ b : ℝ),
      C1Along (normalGeo S σ ℓ u₀) V₁ (normalDom S σ ℓ u₀) →
      C1Along (normalGeo S σ ℓ u₀) V₂ (normalDom S σ ℓ u₀) →
      0 < τ → τ < t₁ → t₁ < b → b ∈ normalDom S σ ℓ u₀ →
      V₁ 0 = surfTan σ u₀ w → V₁ t₁ = V₂ t₁ → V₂ b = 0 →
      ∀ (e₂ : OpenPartialHomeomorph X E) (he₂ : e₂ ∈ atlas E X) (L₁ L₂ : ℝ → E) (ν : ℝ → ℝ),
      (∀ t ∈ Icc 0 t₁, normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source) →
      (∀ t ∈ Icc t₁ b, normalGeo S σ ℓ u₀ t ∈ e₂.source) →
      ContDiff ℝ 1 L₁ → ContDiff ℝ 1 L₂ →
      (∀ t ∈ Icc 0 t₁, (S.met (σ u₀)).g (chartAt E (σ u₀) (normalGeo S σ ℓ u₀ t)) (L₁ t)
        (deriv (fun r => chartAt E (σ u₀) (normalGeo S σ ℓ u₀ r)) t) = -1) →
      (∀ t ∈ Icc t₁ b, (S.metric e₂ he₂).g (e₂ (normalGeo S σ ℓ u₀ t)) (L₂ t)
        (deriv (fun r => e₂ (normalGeo S σ ℓ u₀ r)) t) = -1) →
      IsAffineAlongAt (chartAt E (σ u₀)) e₂ (chartAt E (σ u₀) (normalGeo S σ ℓ u₀ t₁))
        (L₁ t₁) (L₂ t₁) →
      ContinuousOn ν (Icc 0 b) → (∀ t ∈ pieceSet τ t₁ b, DifferentiableAt ℝ ν t) →
      ν 0 = 0 → ν b = 0 →
      (∃ δ > 0, ∀ s ∈ Ioo (-δ) δ,
        corrSurfFam S σ ℓ u₀ w V₁ V₂ τ t₁ e₂ ν L₁ L₂ s 0 = σ (u₀ + s • w) ∧
        corrSurfFam S σ ℓ u₀ w V₁ V₂ τ t₁ e₂ ν L₁ L₂ s b = normalGeo S σ ℓ u₀ b ∧
        ContinuousOn (corrSurfFam S σ ℓ u₀ w V₁ V₂ τ t₁ e₂ ν L₁ L₂ s) (Icc 0 b)) ∧
      (∀ t ∈ Icc 0 b, corrSurfFam S σ ℓ u₀ w V₁ V₂ τ t₁ e₂ ν L₁ L₂ 0 t = normalGeo S σ ℓ u₀ t) ∧
      (∀ t ∈ Icc 0 t₁, varField (E := E) (corrSurfFam S σ ℓ u₀ w V₁ V₂ τ t₁ e₂ ν L₁ L₂) t = V₁ t) ∧
      (∀ t ∈ Icc t₁ b, varField (E := E) (corrSurfFam S σ ℓ u₀ w V₁ V₂ τ t₁ e₂ ν L₁ L₂) t = V₂ t) ∧
      (∀ t ∈ pieceSet τ t₁ b, IsChartCorrectionAt S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁)
        (corrSurfFam S σ ℓ u₀ w V₁ V₂ τ t₁ e₂ ν L₁ L₂) t ν) ∧
      (∀ t ∈ pieceSet τ t₁ b,
        famSecond S (corrSurfFam S σ ℓ u₀ w V₁ V₂ τ t₁ e₂ ν L₁ L₂) t =
          famSecond S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) t - 4 * deriv ν t)

/-- **G36b: the G35(a) correction clause instantiated** by the corrected actual family. -/
def CorrectionClauseInstance (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ) (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ →
    ∀ (V₁ V₂ : ℝ → E) (τ t₁ b : ℝ),
      C1Along (normalGeo S σ ℓ u₀) V₁ (normalDom S σ ℓ u₀) →
      C1Along (normalGeo S σ ℓ u₀) V₂ (normalDom S σ ℓ u₀) →
      0 < τ → τ < t₁ → t₁ < b → b ∈ normalDom S σ ℓ u₀ →
      V₁ 0 = surfTan σ u₀ w → V₁ t₁ = V₂ t₁ → V₂ b = 0 →
      ∀ (e₂ : OpenPartialHomeomorph X E) (he₂ : e₂ ∈ atlas E X) (L₁ L₂ : ℝ → E),
      (∀ t ∈ Icc 0 t₁, normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source) →
      (∀ t ∈ Icc t₁ b, normalGeo S σ ℓ u₀ t ∈ e₂.source) →
      ContDiff ℝ 1 L₁ → ContDiff ℝ 1 L₂ →
      (∀ t ∈ Icc 0 t₁, (S.met (σ u₀)).g (chartAt E (σ u₀) (normalGeo S σ ℓ u₀ t)) (L₁ t)
        (deriv (fun r => chartAt E (σ u₀) (normalGeo S σ ℓ u₀ r)) t) = -1) →
      (∀ t ∈ Icc t₁ b, (S.metric e₂ he₂).g (e₂ (normalGeo S σ ℓ u₀ t)) (L₂ t)
        (deriv (fun r => e₂ (normalGeo S σ ℓ u₀ r)) t) = -1) →
      IsAffineAlongAt (chartAt E (σ u₀)) e₂ (chartAt E (σ u₀) (normalGeo S σ ℓ u₀ t₁))
        (L₁ t₁) (L₂ t₁) →
      ∃ ν : ℝ → ℝ, ν 0 = 0 ∧ ν b = 0 ∧ ContinuousOn ν (Icc 0 b) ∧
        (∀ t ∈ pieceSet τ t₁ b, HasDerivAt ν
          ((famSecond S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) t -
            2 * surfaceIndex S σ ℓ u₀ w V₁ V₂ t₁ b / b) / 4) t) ∧
        (∀ t ∈ pieceSet τ t₁ b, IsChartCorrectionAt S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁)
          (corrSurfFam S σ ℓ u₀ w V₁ V₂ τ t₁ e₂ ν L₁ L₂) t ν) ∧
        ∀ t ∈ pieceSet τ t₁ b, famSecond S (corrSurfFam S σ ℓ u₀ w V₁ V₂ τ t₁ e₂ ν L₁ L₂) t =
          2 * surfaceIndex S σ ℓ u₀ w V₁ V₂ t₁ b / b

/-- **G37: weak-regularity uniform criterion for a chart correction of an actual family over an
actual geodesic** (uniform expansion of the corrected density; uniform `δ`; actual `C¹` future
timelike pieces).  Premises: continuity of the readings and of the `t`-velocity reading on a box,
`s`-derivatives `D₁`, `D₂` of the **uncorrected** density with `D₂` jointly continuous. -/
def CorrectedPieceCriterion (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (F : ℝ → ℝ → X) (γ : ℝ → X) (I : Set ℝ) (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X)
    (ν ν' : ℝ → ℝ) (L L' : ℝ → E) (D₁ D₂ : ℝ → ℝ → ℝ) (a b η l r : ℝ),
    S.IsSpacetimeGeodesic γ I → Ioo l r ⊆ I → l < a → a < b → b < r → 0 < η →
    (∀ t ∈ Ioo l r, F 0 t = γ t) →
    (∀ s ∈ Ioo (-η) η, ∀ t ∈ Ioo l r, F s t ∈ e.source ∧
      HasDerivAt (fun r' => e (F s r')) (famVelRead e F (s, t)) t ∧
      HasDerivAt (fun σ' => famDensity S F σ' t) (D₁ s t) s ∧
      HasDerivAt (fun σ' => D₁ σ' t) (D₂ s t) s) →
    ContinuousOn (famRead e F) (Ioo (-η) η ×ˢ Ioo l r) →
    ContinuousOn (famVelRead e F) (Ioo (-η) η ×ˢ Ioo l r) →
    ContinuousOn (fun p : ℝ × ℝ => D₂ p.1 p.2) (Ioo (-η) η ×ˢ Ioo l r) →
    (∀ t ∈ Ioo l r, HasDerivAt ν (ν' t) t ∧ HasDerivAt L (L' t) t) →
    ContinuousOn ν' (Ioo l r) → ContinuousOn L' (Ioo l r) →
    (∀ t ∈ Icc a b, (S.metric e he).g (e (γ t)) (L t) (deriv (fun r' => e (γ r')) t) = -1) →
    (∀ t ∈ Icc a b, famDensity S F 0 t = 0) → (∀ t ∈ Icc a b, D₁ 0 t = 0) →
    (∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, |s| < δ → ∀ t ∈ Icc a b,
        |famDensity S (chartCorr e F ν L) s t - s ^ 2 / 2 * (D₂ 0 t - 4 * ν' t)| ≤ ε * s ^ 2) ∧
    ((∀ t ∈ Icc a b, D₂ 0 t - 4 * ν' t < 0) → S.IsFutureVecC2 (γ a) (vel γ a) →
      ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ → S.TLPiece (chartCorr e F ν L s) a b)

/-- **G38: Q2 for the actual corrected SG-35 family** — screen fields, future `ℓ(u₀)`, the chart
data of G36 and a negative surface index give a G35(a) profile whose correction clause holds and a
uniform `δ` of actual piecewise `C¹` future timelike slices from `σ(u₀ + s w)` to `γ(b)`. -/
def SurfaceFamilyConnection (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ) (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ → S.IsFutureVecC2 (σ u₀) (ℓ u₀) →
    ∀ (V₁ V₂ : ℝ → E) (τ t₁ b : ℝ),
      C1Along (normalGeo S σ ℓ u₀) V₁ (normalDom S σ ℓ u₀) →
      C1Along (normalGeo S σ ℓ u₀) V₂ (normalDom S σ ℓ u₀) →
      0 < τ → τ < t₁ → t₁ < b → b ∈ normalDom S σ ℓ u₀ →
      V₁ 0 = surfTan σ u₀ w → V₁ t₁ = V₂ t₁ → V₂ b = 0 →
      (∀ t ∈ normalDom S σ ℓ u₀,
        S.gA (normalGeo S σ ℓ u₀) V₁ (vel (normalGeo S σ ℓ u₀)) t = 0) →
      (∀ t ∈ normalDom S σ ℓ u₀,
        S.gA (normalGeo S σ ℓ u₀) V₂ (vel (normalGeo S σ ℓ u₀)) t = 0) →
      ∀ (e₂ : OpenPartialHomeomorph X E) (he₂ : e₂ ∈ atlas E X) (L₁ L₂ : ℝ → E),
      (∀ t ∈ Icc 0 t₁, normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source) →
      (∀ t ∈ Icc t₁ b, normalGeo S σ ℓ u₀ t ∈ e₂.source) →
      ContDiff ℝ 1 L₁ → ContDiff ℝ 1 L₂ →
      (∀ t ∈ Icc 0 t₁, (S.met (σ u₀)).g (chartAt E (σ u₀) (normalGeo S σ ℓ u₀ t)) (L₁ t)
        (deriv (fun r => chartAt E (σ u₀) (normalGeo S σ ℓ u₀ r)) t) = -1) →
      (∀ t ∈ Icc t₁ b, (S.metric e₂ he₂).g (e₂ (normalGeo S σ ℓ u₀ t)) (L₂ t)
        (deriv (fun r => e₂ (normalGeo S σ ℓ u₀ r)) t) = -1) →
      IsAffineAlongAt (chartAt E (σ u₀)) e₂ (chartAt E (σ u₀) (normalGeo S σ ℓ u₀ t₁))
        (L₁ t₁) (L₂ t₁) →
      surfaceIndex S σ ℓ u₀ w V₁ V₂ t₁ b < 0 →
      ∃ ν : ℝ → ℝ, ν 0 = 0 ∧ ν b = 0 ∧ ContinuousOn ν (Icc 0 b) ∧
        (∀ t ∈ pieceSet τ t₁ b, HasDerivAt ν
          ((famSecond S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) t -
            2 * surfaceIndex S σ ℓ u₀ w V₁ V₂ t₁ b / b) / 4) t) ∧
        (∀ t ∈ pieceSet τ t₁ b, IsChartCorrectionAt S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁)
          (corrSurfFam S σ ℓ u₀ w V₁ V₂ τ t₁ e₂ ν L₁ L₂) t ν) ∧
        ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
          corrSurfFam S σ ℓ u₀ w V₁ V₂ τ t₁ e₂ ν L₁ L₂ s 0 = σ (u₀ + s • w) ∧
          corrSurfFam S σ ℓ u₀ w V₁ V₂ τ t₁ e₂ ν L₁ L₂ s b = normalGeo S σ ℓ u₀ b ∧
          S.IsPWFutureTimelikeC2 (corrSurfFam S σ ℓ u₀ w V₁ V₂ τ t₁ e₂ ν L₁ L₂ s) 0 b

/-- **SG-40 main root**: G36a ∧ G36 ∧ G36b ∧ G37 ∧ G38. -/
def SG40MainRoot (S : LorentzSpacetimeC2 E X) : Prop :=
  SurfFamChartRegular S ∧ CorrectedSurfaceFamily S ∧ CorrectionClauseInstance S ∧
    CorrectedPieceCriterion S ∧ SurfaceFamilyConnection S

end General

/-! ### Controls in the strict `C²` two-chart space-time `TwoChart.S` (registered before any proof) -/

section Control

/-- (Input) the correction direction `lB = (0,0,−1,0)` (zero time component). -/
noncomputable def lB : StrictC2.E4 := ![0, 0, -1, 0]

/-- (Input) the corrected actual SG-35 mixed family in `TwoChart.S` (`τ = 1`, `t₁ = 2`,
`e₂ = ePlus`, `L₁ = L₂ = lB`). -/
noncomputable def corrB (ν : ℝ → ℝ) : ℝ → ℝ → TwoChart.Carrier :=
  corrSurfFam TwoChart.S sigTC ellTC 0 wB VB VB 1 2 TwoChart.ePlus ν (fun _ => lB) (fun _ => lB)

/-- (Input) the uncorrected actual SG-35 mixed family in `TwoChart.S`. -/
noncomputable def surfB : ℝ → ℝ → TwoChart.Carrier := surfFam TwoChart.S sigTC ellTC 0 wB VB VB 1 2

/-- (Input) the profile of the no-uniform-remainder family:
`A(s,t) = s² t/4 − 2 s⁴ t³/(s² + t²)²`. -/
noncomputable def aNU (s t : ℝ) : ℝ := s ^ 2 * t / 4 - 2 * s ^ 4 * t ^ 3 / (s ^ 2 + t ^ 2) ^ 2

/-- (Input) the no-uniform-remainder actual family `H⁻¹(−5/4 + t + A, 0, −5/4 + t − A, 0)`. -/
noncomputable def famNU (s t : ℝ) : TwoChart.Carrier :=
  TwoChart.H.symm ![-5 / 4 + t + aNU s t, 0, -5 / 4 + t - aNU s t, 0]

/-- **Ctl-1 (direct): correction data in both charts, affine transition, endpoints.** -/
def TCCorrectionData : Prop :=
  (∀ t : ℝ, (TwoChart.S.metric TwoChart.eMinus TwoChart.eMinus_mem).g
      (TwoChart.eMinus (gamTC t)) lB (deriv (fun r => TwoChart.eMinus (gamTC r)) t) = -1) ∧
  (∀ t : ℝ, (TwoChart.S.metric TwoChart.ePlus TwoChart.ePlus_mem).g
      (TwoChart.ePlus (gamTC t)) lB (deriv (fun r => TwoChart.ePlus (gamTC r)) t) = -1) ∧
  IsAffineAlongAt TwoChart.eMinus TwoChart.ePlus (TwoChart.eMinus (gamTC 2)) lB lB ∧
  (TwoChart.S.metric TwoChart.eMinus TwoChart.eMinus_mem).g (TwoChart.eMinus (gamTC 2)) lB lB = 1 ∧
  chartAt StrictC2.E4 (sigTC 0) = TwoChart.eMinus ∧
  (∀ t ∈ Icc (0 : ℝ) 2, gamTC t ∈ TwoChart.eMinus.source) ∧
  (∀ t ∈ Icc (2 : ℝ) (5 / 2), gamTC t ∈ TwoChart.ePlus.source) ∧
  ∀ (ν : ℝ → ℝ) (s : ℝ), ν 0 = 0 → ν (5 / 2) = 0 →
    corrB ν s 0 = sigTC (0 + s • wB) ∧ corrB ν s (5 / 2) = gamTC (5 / 2)

/-- **N-splice (direct): a direction with nonzero time component is not affine for the transition,
and the two chart corrections of the base family differ at the switch.** -/
def TCNaiveSplice : Prop :=
  (∀ v : StrictC2.E4, ¬ IsAffineAlongAt TwoChart.eMinus TwoChart.ePlus
    (TwoChart.eMinus (gamTC 2)) lVec v) ∧
  ∀ (ν : ℝ → ℝ) (s : ℝ), s ≠ 0 → ν 2 ≠ 0 →
    chartCorr TwoChart.eMinus (fun _ => gamTC) ν (fun _ => lVec) s 2 ≠
      chartCorr TwoChart.ePlus (fun _ => gamTC) ν
        (fun _ => TwoChart.DP (TwoChart.H (gamTC 2)) lVec) s 2

/-- **N-unif (direct): fixed-`t` negative coefficients everywhere do not give a uniform `δ`.** -/
def TCNoUniformRemainder : Prop :=
  (∀ t : ℝ, famNU 0 t = gamTC t) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, HasFamCoeffs TwoChart.S famNU t 0 (-2)) ∧
  ∀ δ > (0 : ℝ), ∃ s : ℝ, s ≠ 0 ∧ |s| < δ ∧ ∃ t ∈ Icc (0 : ℝ) 1,
    0 < famDensity TwoChart.S famNU s t

/-- **N-rev (direct): reversed time orientation.** -/
def TCReversedPast : Prop :=
  TwoChart.S.IsFutureVecC2 (gamTC 0) (vel gamTC 0) ∧
  ¬ (revC2 TwoChart.S).IsFutureVecC2 (gamTC 0) (vel gamTC 0) ∧
  ∀ (x : TwoChart.Carrier) (v : StrictC2.E4), TwoChart.S.IsFutureVecC2 x v →
    ¬ (revC2 TwoChart.S).IsFutureVecC2 x v

/-- **N-null (direct): the slice `s = 0` is the null base.** -/
def TCZeroSliceNull : Prop :=
  ∀ (ν : ℝ → ℝ), ∀ t ∈ Icc (0 : ℝ) (5 / 2),
    corrB ν 0 t = gamTC t ∧ famDensity TwoChart.S (corrB ν) 0 t = 0

/-- **N-energy (direct): negative energy but locally spacelike (uncorrected family).** -/
def TCNegEnergySpacelike : Prop :=
  surfaceIndex TwoChart.S sigTC ellTC 0 wB VB VB 2 (5 / 2) < 0 ∧
  (∃ s₀ > (0 : ℝ), ∀ s : ℝ, s ≠ 0 → |s| < s₀ →
    surfStartEnergy TwoChart.S sigTC ellTC 0 wB VB VB 1 2 (5 / 2) s < 0) ∧
  ∃ t₀ ∈ Ioo (2 : ℝ) (5 / 2), 0 < famSecond TwoChart.S surfB t₀ ∧
    ∃ s₀ > (0 : ℝ), ∀ s : ℝ, s ≠ 0 → |s| < s₀ → 0 < famDensity TwoChart.S surfB s t₀

/-- All SG-40 direct controls. -/
def SG40Controls : Prop :=
  TCCorrectionData ∧ TCNaiveSplice ∧ TCNoUniformRemainder ∧ TCReversedPast ∧ TCZeroSliceNull ∧
    TCNegEnergySpacelike

/-- **Consumer A (G36a/G36/G36b): the G35(a) clause instantiated in `TwoChart.S`**, coefficient
`≡ avgB`, the correction holding in both atlas charts on the overlap pieces. -/
def TCCorrectedInstance : Prop :=
  ∃ ν : ℝ → ℝ, ν 0 = 0 ∧ ν (5 / 2) = 0 ∧
    (∀ t ∈ pieceSet 1 2 (5 / 2), HasDerivAt ν ((famSecond TwoChart.S surfB t - avgB) / 4) t) ∧
    (∀ t ∈ pieceSet 1 2 (5 / 2), IsChartCorrectionAt TwoChart.S surfB (corrB ν) t ν) ∧
    (∀ t ∈ pieceSet 1 2 (5 / 2), famSecond TwoChart.S (corrB ν) t = avgB) ∧
    (∀ t ∈ pieceSet 1 2 (5 / 2), 1 / 4 < t → t < 9 / 4 →
      IsChartCorrectionIn TwoChart.S TwoChart.eMinus surfB (corrB ν) t ν ∧
      IsChartCorrectionIn TwoChart.S TwoChart.ePlus surfB (corrB ν) t ν) ∧
    avgB < 0

/-- **Consumer B (G38): actual piecewise `C¹` future timelike corrected slices** from `σ(s w_B)` to
`γ(5/2)` across both charts; the same slices are not future for the reversed orientation. -/
def TCCorrectedConnection : Prop :=
  ∃ ν : ℝ → ℝ, ν 0 = 0 ∧ ν (5 / 2) = 0 ∧
    (∀ t ∈ pieceSet 1 2 (5 / 2), IsChartCorrectionAt TwoChart.S surfB (corrB ν) t ν) ∧
    ∃ δ > (0 : ℝ), ∀ s : ℝ, s ≠ 0 → |s| < δ →
      corrB ν s 0 = sigTC (0 + s • wB) ∧ corrB ν s (5 / 2) = gamTC (5 / 2) ∧
      TwoChart.S.IsPWFutureTimelikeC2 (corrB ν s) 0 (5 / 2) ∧
      ¬ (revC2 TwoChart.S).IsPWFutureTimelikeC2 (corrB ν s) 0 (5 / 2)

/-- All SG-40 consumers. -/
def SG40Consumers : Prop := TCCorrectedInstance ∧ TCCorrectedConnection

end Control

end SG40Spec

end SingularityLab.Geometry
