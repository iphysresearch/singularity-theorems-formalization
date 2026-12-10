import SingularityLab.Geometry.SG34Spec

/-!
# SG-35 C1 (P-03 main line Q2a, bounded): the actual surface-start variation and its energy

Written and type-checked **before** any SG-35 proof (C1 commit).  P-03 main line, first half of
Q2 ("Q2a"): connect the SG-34 surface-boundary index

  `surfaceIndex w V₁ V₂ t₁ b = I(V₁; 0, t₁) + I(V₂; t₁, b) + χ(w, w)`

to the **second derivative of the energy of an actual piecewise variation of curves in the same
actual `C²` space-time `S`**, whose slices start **on the surface** `σ` (`σ(u₀ + s w)`), end at the
**fixed** point `γ(b)`, whose central slice is the null normal geodesic `γ = normalGeo S σ ℓ u₀`, and
whose variation field is the given broken field `(V₁ on [0,t₁], V₂ on [t₁,b])` — in particular the
SG-34 admissible negative broken field `(Y_s + εW, εW)` (G10/G11).

Why a new construction (the regularity point): with a `C²` metric the exponential map is only
`C¹`, so the frozen `C³` device `surfVar` (SG-04, smooth layer) and any `log`-based start
correction do not give a second energy derivative.  Here the slices near the surface are an
explicit **chart-polynomial** family in the chart `c = chartAt E (σ u₀)` (polynomial/affine in the
parameters, hence its energy is `C²` in `s` because `g` is `C²`), joined exactly to the frozen SG-23
radial pieces `exp_{γ(t)}(s V(t))` (whose energy second variation is the frozen SG-23 result):

* `startCorr σ u₀ w s = c σ(u₀ + s w) − c σ(u₀) − s ∂_wσ` (start correction, `O(s²)`);
* `joinCorr S σ ℓ u₀ V τ s = c(radialVar γ V s τ) − c(γ τ) − s V_c(τ)` (junction correction);
* `headRead … s t = c(γ t) + s V_c(t) + (1 − t/τ) startCorr s + (t/τ) joinCorr s` and
  `headVar = c⁻¹ ∘ headRead` (the head piece on `[0, τ]`; `V_c = rep c γ V`);
* `surfStartVar … τ t₁ s t` = `headVar` for `t ≤ τ`, `radialVar γ V₁ s t` for `τ < t ≤ t₁`,
  `radialVar γ V₂ s t` for `t > t₁` (one glued curve per `s`);
* `surfStartEnergy … b s = curveEnergyC2 (surfStartVar … s) 0 b` (normalized energy
  `½ ∫ g(ẋ, ẋ)` of the glued slice — the same object).

Expected second variation (normalization `½`): `E''(0) = Σ I(V_i) + g(A, γ′)|_{t=b} − g(A, γ′)|_{t=0}`
with `A = D_s∂_sF(0,·)`; `A(b) = 0` (fixed end), junction terms cancel (the junction `s`-curves are
the same curves; at `τ` it is the radial geodesic, `A(τ) = 0`), and at the start `A(0)` is the
covariant acceleration of `s ↦ σ(u₀ + s w)`, so `−g(A(0), ℓ) = −II_ℓ(w,w) = χ(w,w)` (frozen SG-32 G1:
`χ(v,w) = −II_ℓ(w,v)`).  Hence `E''(0) = surfaceIndex`.

Targets: `HeadSecondVariation` (G12: the head piece — start on `σ`, exact junction with the radial
piece, central slice `γ`, variation field `V`, `C¹` slices, `E₀′(0) = g(V,γ′)|₀^τ`,
`E₀″(0) = I(V; 0, τ) − II_ℓ(w,w)`), `SurfaceStartBridge` (G13: the glued variation for every broken
pair with `V₁(0) = ∂_wσ`, `V₁(t₁) = V₂(t₁)`, `V₂(b) = 0`: `E(0) = 0`, `E′(0) = 0`,
`E″(0) = surfaceIndex`), `FocalSurfaceVariation` (G14: the SG-34 G10 broken field itself is realised;
`E″(0) = −2εα + ε²β′ < 0` and actual slices from `σ` to `γ(b)` with negative energy for small
`s ≠ 0`), `TrappedSurfaceVariationPackage` (G15: frozen G5/G11 dichotomy with the realised
variation in the focal branch for every `b ∈ D` beyond `t₁`), `SG35MainRoot`.

Controls (actual `C²` Minkowski `Smink`, unit sphere, `d = 2`, `w = uStd 0`): direct closed forms
of the energy of the actual glued family (normalization check), focal zero, outgoing anti-control,
boundary-sign discrimination, naive-endpoint and junction negative controls; consumers through G15
and G13.

**Not claimed** (remaining gaps, P-03 OPEN): negative energy is not pointwise timelike — the
longitudinal correction to actual piecewise `C¹` timelike curves and any future-direction statement
(Q2b; the future premise will be stated relative to `timeField` and proved preserved, no time
orientation is used here); Q3 global causality, Q4 compactness, Q5 Cauchy-surface contradiction,
real (global) incompleteness, the complete `C²` Hawking–Penrose theorem; the inward pre-focal
all-field sharpness (`b ≤ t₁`) stays OPEN.  P-07+ stays OPEN_WITH_CONTROLS; no weakening or novelty
is claimed.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG35Spec

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec SG32Spec SG33Spec SG34Spec
open Minkowski (E4 ev)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-! ### Constructions -/

/-- (Construction) start correction `K₀(s) = c σ(u₀ + s w) − c σ(u₀) − s ∂_wσ`
(`c = chartAt E (σ u₀)`). -/
noncomputable def startCorr {d : ℕ} (σ : (Fin d → ℝ) → X) (u₀ w : Fin d → ℝ) (s : ℝ) : E :=
  surfRead σ u₀ (u₀ + s • w) - surfRead σ u₀ u₀ - s • surfTan σ u₀ w

/-- (Construction) junction correction `K₁(s) = c(radialVar γ V s τ) − c(γ τ) − s V_c(τ)`. -/
noncomputable def joinCorr (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) (V : ℝ → E) (τ s : ℝ) : E :=
  chartAt E (σ u₀) (S.radialVar (normalGeo S σ ℓ u₀) V s τ) -
    chartAt E (σ u₀) (normalGeo S σ ℓ u₀ τ) - s • rep (chartAt E (σ u₀)) (normalGeo S σ ℓ u₀) V τ

/-- (Construction) chart-`c` reading of the head piece on `[0, τ]`:
`c(γ t) + s V_c(t) + (1 − t/τ) K₀(s) + (t/τ) K₁(s)`. -/
noncomputable def headRead (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (V : ℝ → E) (τ s t : ℝ) : E :=
  chartAt E (σ u₀) (normalGeo S σ ℓ u₀ t) + s • rep (chartAt E (σ u₀)) (normalGeo S σ ℓ u₀) V t +
    (1 - t / τ) • startCorr σ u₀ w s + (t / τ) • joinCorr S σ ℓ u₀ V τ s

/-- (Construction) the head piece `c⁻¹ ∘ headRead`. -/
noncomputable def headVar (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (V : ℝ → E) (τ s t : ℝ) : X :=
  (chartAt E (σ u₀)).symm (headRead S σ ℓ u₀ w V τ s t)

/-- (Construction) **the glued surface-start variation**: head piece on `t ≤ τ`, radial piece of
`V₁` on `τ < t ≤ t₁`, radial piece of `V₂` on `t > t₁`. -/
noncomputable def surfStartVar (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (V₁ V₂ : ℝ → E) (τ t₁ s t : ℝ) : X :=
  if t ≤ τ then headVar S σ ℓ u₀ w V₁ τ s t
  else if t ≤ t₁ then S.radialVar (normalGeo S σ ℓ u₀) V₁ s t
  else S.radialVar (normalGeo S σ ℓ u₀) V₂ s t

/-- (Construction) the normalized energy `½ ∫₀^b g(ẋ, ẋ)` of the glued slice `s`. -/
noncomputable def surfStartEnergy (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (V₁ V₂ : ℝ → E) (τ t₁ b s : ℝ) : ℝ :=
  S.curveEnergyC2 (surfStartVar S σ ℓ u₀ w V₁ V₂ τ t₁ s) 0 b

/-- (Construction) SG-34 broken field, first piece `Y_s + εW` (`W = conjCorrector P 0 t₁ b`). -/
noncomputable def focalBroken₁ (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) (J : Fin d → ℝ → E) (c : Fin d → ℝ) (β t₁ : ℝ)
    (P : ℝ → E) (b ε : ℝ) : ℝ → E :=
  fun t => screenFocal S σ ℓ u₀ J c β t₁ t + ε • conjCorrector P 0 t₁ b t

/-- (Construction) SG-34 broken field, second piece `εW`. -/
noncomputable def focalBroken₂ (P : ℝ → E) (t₁ b ε : ℝ) : ℝ → E :=
  fun t => ε • conjCorrector P 0 t₁ b t

/-- (Construction) `α = g(D_tY_s, D_tY_s)(t₁)`. -/
noncomputable def focalAlpha (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) (J : Fin d → ℝ → E) (c : Fin d → ℝ) (β t₁ : ℝ) : ℝ :=
  S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁))
    (S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁)) t₁

/-- (Construction) `β′ = I(W; 0, t₁) + I(W; t₁, b)`. -/
noncomputable def focalBetaP (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) (P : ℝ → E) (t₁ b : ℝ) : ℝ :=
  S.indexForm (normalGeo S σ ℓ u₀) (conjCorrector P 0 t₁ b) 0 t₁ +
    S.indexForm (normalGeo S σ ℓ u₀) (conjCorrector P 0 t₁ b) t₁ b

/-! ### Conclusion predicates (transparent; used only in conclusions) -/

/-- An actual curve is continuous at `t` and its preferred-chart reading is `C¹` near `t`. -/
def C1CurveAt (γ : ℝ → X) (t : ℝ) : Prop :=
  ContinuousAt γ t ∧ ContDiffAt ℝ 1 (fun r => chartAt E (γ t) (γ r)) t

/-- **The actual surface-start piecewise variation** `surfStartVar … τ t₁` on `(-δ, δ)`:
start on `σ`, fixed end `γ(b)`, exact junctions, continuous glued slices that are `C¹` on each
closed piece, central slice `γ`, variation field `(V₁, V₂)`, energy `E(0) = 0`, `E′(0) = 0` and
second derivative `Q` at `0`. -/
def IsSurfaceStartVariation (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (V₁ V₂ : ℝ → E) (τ t₁ b δ Q : ℝ) : Prop :=
  0 < τ ∧ τ < t₁ ∧ t₁ < b ∧ 0 < δ ∧
  (∀ s ∈ Ioo (-δ) δ,
    surfStartVar S σ ℓ u₀ w V₁ V₂ τ t₁ s 0 = σ (u₀ + s • w) ∧
    surfStartVar S σ ℓ u₀ w V₁ V₂ τ t₁ s b = normalGeo S σ ℓ u₀ b ∧
    headVar S σ ℓ u₀ w V₁ τ s τ = S.radialVar (normalGeo S σ ℓ u₀) V₁ s τ ∧
    S.radialVar (normalGeo S σ ℓ u₀) V₁ s t₁ = S.radialVar (normalGeo S σ ℓ u₀) V₂ s t₁ ∧
    ContinuousOn (surfStartVar S σ ℓ u₀ w V₁ V₂ τ t₁ s) (Icc 0 b) ∧
    EqOn (surfStartVar S σ ℓ u₀ w V₁ V₂ τ t₁ s) (headVar S σ ℓ u₀ w V₁ τ s) (Icc 0 τ) ∧
    EqOn (surfStartVar S σ ℓ u₀ w V₁ V₂ τ t₁ s)
      (S.radialSlice (normalGeo S σ ℓ u₀) V₁ s) (Icc τ t₁) ∧
    EqOn (surfStartVar S σ ℓ u₀ w V₁ V₂ τ t₁ s)
      (S.radialSlice (normalGeo S σ ℓ u₀) V₂ s) (Icc t₁ b) ∧
    (∀ t ∈ Icc 0 τ, C1CurveAt (E := E) (headVar S σ ℓ u₀ w V₁ τ s) t) ∧
    (∀ t ∈ Icc τ t₁, C1CurveAt (E := E) (S.radialSlice (normalGeo S σ ℓ u₀) V₁ s) t) ∧
    (∀ t ∈ Icc t₁ b, C1CurveAt (E := E) (S.radialSlice (normalGeo S σ ℓ u₀) V₂ s) t)) ∧
  (∀ t ∈ Icc 0 b, surfStartVar S σ ℓ u₀ w V₁ V₂ τ t₁ 0 t = normalGeo S σ ℓ u₀ t) ∧
  (∀ t ∈ Icc 0 t₁, varField (E := E) (surfStartVar S σ ℓ u₀ w V₁ V₂ τ t₁) t = V₁ t) ∧
  (∀ t ∈ Icc t₁ b, varField (E := E) (surfStartVar S σ ℓ u₀ w V₁ V₂ τ t₁) t = V₂ t) ∧
  surfStartEnergy S σ ℓ u₀ w V₁ V₂ τ t₁ b 0 = 0 ∧
  ∃ E₁ : ℝ → ℝ,
    (∀ s ∈ Ioo (-δ) δ, HasDerivAt (surfStartEnergy S σ ℓ u₀ w V₁ V₂ τ t₁ b) (E₁ s) s) ∧
    E₁ 0 = 0 ∧ HasDerivAt E₁ Q 0

/-! ### Targets -/

/-- **G12: the head piece** (chart-polynomial piece on `[0, τ]` inside `c = chartAt E (σ u₀)`):
start on the surface, exact junction with the radial piece at `τ`, central slice `γ`, variation
field `V`, `C¹` slices, first variation `g(V,γ′)|₀^τ` and second variation `I(V; 0, τ) − II_ℓ(w,w)`. -/
def HeadSecondVariation (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ) (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ →
    ∀ (V : ℝ → E) (τ : ℝ), C1Along (normalGeo S σ ℓ u₀) V (normalDom S σ ℓ u₀) →
      V 0 = surfTan σ u₀ w → 0 < τ → τ ∈ normalDom S σ ℓ u₀ →
      (∀ t ∈ Icc 0 τ, normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source) →
      ∃ δ : ℝ, 0 < δ ∧
        (∀ s ∈ Ioo (-δ) δ,
          headVar S σ ℓ u₀ w V τ s 0 = σ (u₀ + s • w) ∧
          headVar S σ ℓ u₀ w V τ s τ = S.radialVar (normalGeo S σ ℓ u₀) V s τ ∧
          ∀ t ∈ Icc 0 τ, C1CurveAt (E := E) (headVar S σ ℓ u₀ w V τ s) t) ∧
        (∀ t ∈ Icc 0 τ, headVar S σ ℓ u₀ w V τ 0 t = normalGeo S σ ℓ u₀ t ∧
          varField (E := E) (headVar S σ ℓ u₀ w V τ) t = V t) ∧
        ∃ E₁ : ℝ → ℝ,
          (∀ s ∈ Ioo (-δ) δ,
            HasDerivAt (fun r => S.curveEnergyC2 (headVar S σ ℓ u₀ w V τ r) 0 τ) (E₁ s) s) ∧
          E₁ 0 = S.gA (normalGeo S σ ℓ u₀) V (vel (normalGeo S σ ℓ u₀)) τ -
            S.gA (normalGeo S σ ℓ u₀) V (vel (normalGeo S σ ℓ u₀)) 0 ∧
          HasDerivAt E₁ (S.indexForm (normalGeo S σ ℓ u₀) V 0 τ - nullSecondFF S σ ℓ u₀ w w) 0

/-- **G13: the surface-start bridge** — for every broken pair with `V₁(0) = ∂_wσ`,
`V₁(t₁) = V₂(t₁)`, `V₂(b) = 0`, small `τ` exist, and for every such `τ` the glued variation is an
actual surface-start variation with `E″(0) = surfaceIndex w V₁ V₂ t₁ b`. -/
def SurfaceStartBridge (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ) (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ →
    ∀ (V₁ V₂ : ℝ → E) (t₁ b : ℝ),
      C1Along (normalGeo S σ ℓ u₀) V₁ (normalDom S σ ℓ u₀) →
      C1Along (normalGeo S σ ℓ u₀) V₂ (normalDom S σ ℓ u₀) →
      0 < t₁ → t₁ < b → b ∈ normalDom S σ ℓ u₀ →
      V₁ 0 = surfTan σ u₀ w → V₁ t₁ = V₂ t₁ → V₂ b = 0 →
      (∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Ioo 0 τ₀, ∀ t ∈ Icc 0 τ,
        normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source) ∧
      ∀ τ : ℝ, 0 < τ → τ < t₁ → (∀ t ∈ Icc 0 τ, normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source) →
        ∃ δ : ℝ, IsSurfaceStartVariation S σ ℓ u₀ w V₁ V₂ τ t₁ b δ
          (surfaceIndex S σ ℓ u₀ w V₁ V₂ t₁ b)

/-- **G14: the SG-34 negative broken field is realised** by an actual surface-start variation:
the parallel `P` of SG-34 G10, `W = conjCorrector P 0 t₁ b`, `ε = conjEps α β′`,
`E″(0) = surfaceIndex = −2εα + ε²β′ < 0`, and the actual slices from `σ(u₀ + s w)` to `γ(b)` have
negative energy for all small `s ≠ 0`. -/
def FocalSurfaceVariation (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 →
  ∀ (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) (u : Fin d → Fin d → ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ → IsOrthonormalTangent S σ u₀ u →
    ∀ J : Fin d → ℝ → E, IsSurfaceJacobi S σ ℓ u₀ u J →
    ∀ (c : Fin d → ℝ) (t₁ β b : ℝ), c ≠ 0 → t₁ ∈ normalDom S σ ℓ u₀ → 0 < t₁ →
      focalComb J c t₁ = β • vel (normalGeo S σ ℓ u₀) t₁ → b ∈ normalDom S σ ℓ u₀ → t₁ < b →
      ∃ P : ℝ → E, S.IsParallelAlong (normalGeo S σ ℓ u₀) P (normalDom S σ ℓ u₀) ∧
        P t₁ = -S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁) t₁ ∧
        surfaceIndex S σ ℓ u₀ (∑ a, c a • u a)
            (focalBroken₁ S σ ℓ u₀ J c β t₁ P b
              (conjEps (focalAlpha S σ ℓ u₀ J c β t₁) (focalBetaP S σ ℓ u₀ P t₁ b)))
            (focalBroken₂ P t₁ b
              (conjEps (focalAlpha S σ ℓ u₀ J c β t₁) (focalBetaP S σ ℓ u₀ P t₁ b))) t₁ b =
          -2 * conjEps (focalAlpha S σ ℓ u₀ J c β t₁) (focalBetaP S σ ℓ u₀ P t₁ b) *
              focalAlpha S σ ℓ u₀ J c β t₁ +
            conjEps (focalAlpha S σ ℓ u₀ J c β t₁) (focalBetaP S σ ℓ u₀ P t₁ b) ^ 2 *
              focalBetaP S σ ℓ u₀ P t₁ b ∧
        -2 * conjEps (focalAlpha S σ ℓ u₀ J c β t₁) (focalBetaP S σ ℓ u₀ P t₁ b) *
              focalAlpha S σ ℓ u₀ J c β t₁ +
            conjEps (focalAlpha S σ ℓ u₀ J c β t₁) (focalBetaP S σ ℓ u₀ P t₁ b) ^ 2 *
              focalBetaP S σ ℓ u₀ P t₁ b < 0 ∧
        ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Ioo 0 τ₀, ∃ δ : ℝ,
          IsSurfaceStartVariation S σ ℓ u₀ (∑ a, c a • u a)
            (focalBroken₁ S σ ℓ u₀ J c β t₁ P b
              (conjEps (focalAlpha S σ ℓ u₀ J c β t₁) (focalBetaP S σ ℓ u₀ P t₁ b)))
            (focalBroken₂ P t₁ b
              (conjEps (focalAlpha S σ ℓ u₀ J c β t₁) (focalBetaP S σ ℓ u₀ P t₁ b))) τ t₁ b δ
            (-2 * conjEps (focalAlpha S σ ℓ u₀ J c β t₁) (focalBetaP S σ ℓ u₀ P t₁ b) *
                focalAlpha S σ ℓ u₀ J c β t₁ +
              conjEps (focalAlpha S σ ℓ u₀ J c β t₁) (focalBetaP S σ ℓ u₀ P t₁ b) ^ 2 *
                focalBetaP S σ ℓ u₀ P t₁ b) ∧
          ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s ≠ 0 → |s| < s₀ →
            surfStartEnergy S σ ℓ u₀ (∑ a, c a • u a)
              (focalBroken₁ S σ ℓ u₀ J c β t₁ P b
                (conjEps (focalAlpha S σ ℓ u₀ J c β t₁) (focalBetaP S σ ℓ u₀ P t₁ b)))
              (focalBroken₂ P t₁ b
                (conjEps (focalAlpha S σ ℓ u₀ J c β t₁) (focalBetaP S σ ℓ u₀ P t₁ b)))
              τ t₁ b s < 0

/-- **G15: package** — the frozen SG-32 G5 / SG-34 G11 dichotomy (same frame and maximal domain)
with, in the focal branch, for every `b ∈ D` beyond `t₁` an admissible broken field realised by an
actual surface-start variation with `E″(0) = surfaceIndex < 0` and negative-energy slices. -/
def TrappedSurfaceVariationPackage (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 → 0 < d →
  ∀ (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) (u : Fin d → Fin d → ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ → IsOrthonormalTangent S σ u₀ u →
    nullExpansion S σ ℓ u₀ u < 0 →
    (∀ t ∈ normalDom S σ ℓ u₀, 0 ≤ t → 0 ≤ S.ricA (normalGeo S σ ℓ u₀) t) →
    ∀ J : Fin d → ℝ → E, IsSurfaceJacobi S σ ℓ u₀ u J →
    ∃ (n : ℝ → E) (e : Fin d → ℝ → E),
      S.IsNullFrameAlong (normalGeo S σ ℓ u₀) n e (normalDom S σ ℓ u₀) ∧
      (∀ a, e a 0 = surfTan σ u₀ (u a)) ∧
      ((∃ t₁ ∈ normalDom S σ ℓ u₀, 0 < t₁ ∧ t₁ ≤ (d : ℝ) / -nullExpansion S σ ℓ u₀ u ∧
          Icc 0 t₁ ⊆ normalDom S σ ℓ u₀ ∧
          IsNullFocalForData S (normalGeo S σ ℓ u₀) (normalDom S σ ℓ u₀) e
            (chiMat S σ ℓ u₀ u) 0 t₁ ∧
          ∃ c : Fin d → ℝ, c ≠ 0 ∧ ∃ β : ℝ,
            focalComb J c t₁ = β • vel (normalGeo S σ ℓ u₀) t₁ ∧
            (∃ b ∈ normalDom S σ ℓ u₀, t₁ < b) ∧
            ∀ b ∈ normalDom S σ ℓ u₀, t₁ < b →
              ∃ (V₁ V₂ : ℝ → E) (Q : ℝ),
                C1Along (normalGeo S σ ℓ u₀) V₁ (normalDom S σ ℓ u₀) ∧
                C1Along (normalGeo S σ ℓ u₀) V₂ (normalDom S σ ℓ u₀) ∧
                (∀ t ∈ normalDom S σ ℓ u₀,
                  S.gA (normalGeo S σ ℓ u₀) V₁ (vel (normalGeo S σ ℓ u₀)) t = 0 ∧
                  S.gA (normalGeo S σ ℓ u₀) V₂ (vel (normalGeo S σ ℓ u₀)) t = 0) ∧
                V₁ 0 = surfTan σ u₀ (∑ a, c a • u a) ∧ V₁ t₁ = V₂ t₁ ∧ V₂ b = 0 ∧
                Q = surfaceIndex S σ ℓ u₀ (∑ a, c a • u a) V₁ V₂ t₁ b ∧ Q < 0 ∧
                ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Ioo 0 τ₀, ∃ δ : ℝ,
                  IsSurfaceStartVariation S σ ℓ u₀ (∑ a, c a • u a) V₁ V₂ τ t₁ b δ Q ∧
                  ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s ≠ 0 → |s| < s₀ →
                    surfStartEnergy S σ ℓ u₀ (∑ a, c a • u a) V₁ V₂ τ t₁ b s < 0) ∨
        ∀ t ∈ normalDom S σ ℓ u₀, t < (d : ℝ) / -nullExpansion S σ ℓ u₀ u)

/-- **SG-35 main root.** -/
def SG35MainRoot (S : LorentzSpacetimeC2 E X) : Prop :=
  HeadSecondVariation S ∧ SurfaceStartBridge S ∧ FocalSurfaceVariation S ∧
    TrappedSurfaceVariationPackage S

end General

/-! ### Controls (`Smink`, unit sphere, `d = 2`, `w = uStd 0`) -/

section Control

/-- (Input) the SG-34 `b = 2` broken field, first piece `(1 − t)∂σ + (3/11) t(2 − t)∂σ`. -/
noncomputable def ctlV₁ (t : ℝ) : E4 :=
  (1 - t) • surfTan (E := E4) sphS 0 (uStd 0) +
    (3 / 11 : ℝ) • conjCorrector (fun _ => surfTan (E := E4) sphS 0 (uStd 0)) 0 1 2 t

/-- (Input) the SG-34 `b = 2` broken field, second piece `(3/11) t(2 − t)∂σ`. -/
noncomputable def ctlV₂ (t : ℝ) : E4 :=
  (3 / 11 : ℝ) • conjCorrector (fun _ => surfTan (E := E4) sphS 0 (uStd 0)) 0 1 2 t

/-- (Input) the focal field `(1 − t)∂σ`. -/
noncomputable def ctlY (t : ℝ) : E4 := (1 - t) • surfTan (E := E4) sphS 0 (uStd 0)

/-- **Ctl-16** (normalization, direct): the actual glued surface-start family of the SG-34 `b = 2`
field on the ingoing sphere (`τ = 1/2`, `t₁ = 1`): starts on the sphere, ends at `γ(2)`, has
energy `E(s) = (79/242) s² + k(s) + k(s)²` with `k(s) = √(1 − s²) − 1`, and `E″(0) = −42/121`
(computed directly, not through G12–G15). -/
def CtlSurfaceStartNumbers : Prop :=
  (∀ s ∈ Ioo (-1 : ℝ) 1,
    surfStartVar Smink sphS ellIn 0 (uStd 0) ctlV₁ ctlV₂ (1 / 2) 1 s 0 = sphS (0 + s • uStd 0) ∧
    surfStartVar Smink sphS ellIn 0 (uStd 0) ctlV₁ ctlV₂ (1 / 2) 1 s 2 =
      normalGeo Smink sphS ellIn 0 2 ∧
    surfStartEnergy Smink sphS ellIn 0 (uStd 0) ctlV₁ ctlV₂ (1 / 2) 1 2 s =
      79 / 242 * s ^ 2 + (Real.sqrt (1 - s ^ 2) - 1) + (Real.sqrt (1 - s ^ 2) - 1) ^ 2) ∧
  HasDerivAt (deriv (surfStartEnergy Smink sphS ellIn 0 (uStd 0) ctlV₁ ctlV₂ (1 / 2) 1 2))
    (-42 / 121) 0

/-- **Ctl-17** (focal zero, direct): the focal field `(1 − t)∂σ` to the focal point `γ(1)`
(`τ = 1/4`, split `t₁ = 1/2`): start on the sphere, end at `γ(1)`, `E(s) = s²/2 + k(s) + 2 k(s)²`,
`E″(0) = 0`. -/
def CtlFocalZeroEnergy : Prop :=
  (∀ s ∈ Ioo (-1 : ℝ) 1,
    surfStartVar Smink sphS ellIn 0 (uStd 0) ctlY ctlY (1 / 4) (1 / 2) s 0 = sphS (0 + s • uStd 0) ∧
    surfStartVar Smink sphS ellIn 0 (uStd 0) ctlY ctlY (1 / 4) (1 / 2) s 1 =
      normalGeo Smink sphS ellIn 0 1 ∧
    surfStartEnergy Smink sphS ellIn 0 (uStd 0) ctlY ctlY (1 / 4) (1 / 2) 1 s =
      s ^ 2 / 2 + (Real.sqrt (1 - s ^ 2) - 1) + 2 * (Real.sqrt (1 - s ^ 2) - 1) ^ 2) ∧
  HasDerivAt (deriv (surfStartEnergy Smink sphS ellIn 0 (uStd 0) ctlY ctlY (1 / 4) (1 / 2) 1)) 0 0

/-- **Ctl-18** (outgoing anti-control, direct): the same field on the outgoing sphere has
`E(s) = s²/2 − k(s) + 2 k(s)²`, `E″(0) = 2 > 0` (`= I + χ_out = 1 + 1`). -/
def CtlOutgoingEnergy : Prop :=
  (∀ s ∈ Ioo (-1 : ℝ) 1,
    surfStartVar Smink sphS ellOut 0 (uStd 0) ctlY ctlY (1 / 4) (1 / 2) s 0 = sphS (0 + s • uStd 0) ∧
    surfStartVar Smink sphS ellOut 0 (uStd 0) ctlY ctlY (1 / 4) (1 / 2) s 1 =
      normalGeo Smink sphS ellOut 0 1 ∧
    surfStartEnergy Smink sphS ellOut 0 (uStd 0) ctlY ctlY (1 / 4) (1 / 2) 1 s =
      s ^ 2 / 2 - (Real.sqrt (1 - s ^ 2) - 1) + 2 * (Real.sqrt (1 - s ^ 2) - 1) ^ 2) ∧
  HasDerivAt (deriv (surfStartEnergy Smink sphS ellOut 0 (uStd 0) ctlY ctlY (1 / 4) (1 / 2) 1)) 2 0

/-- **Ctl-19** (boundary sign and normalization discrimination, direct): ingoing `χ(w,w) = −1`,
`II_ℓ(w,w) = 1`, `I(V₁;0,1) + I(V₂;1,2) = 79/121`; the Ctl-16 value `−42/121` equals `I + χ` and
differs from `I − χ`, `I`, `2(I + χ)` and `(I + χ)/2`. -/
def CtlBoundarySign : Prop :=
  chiForm Smink sphS ellIn 0 (uStd 0) (uStd 0) = -1 ∧
  nullSecondFF Smink sphS ellIn 0 (uStd 0) (uStd 0) = 1 ∧
  Smink.indexForm (normalGeo Smink sphS ellIn 0) ctlV₁ 0 1 +
    Smink.indexForm (normalGeo Smink sphS ellIn 0) ctlV₂ 1 2 = 79 / 121 ∧
  surfaceIndex Smink sphS ellIn 0 (uStd 0) ctlV₁ ctlV₂ 1 2 = -42 / 121 ∧
  (-42 / 121 : ℝ) = 79 / 121 + -1 ∧ (-42 / 121 : ℝ) ≠ 79 / 121 - -1 ∧ (-42 / 121 : ℝ) ≠ 79 / 121 ∧
  (-42 / 121 : ℝ) ≠ 2 * (79 / 121 + -1) ∧ (-42 / 121 : ℝ) ≠ (79 / 121 + -1) / 2

/-- **Ctl-20** (naive endpoint negative controls, direct): the frozen SG-23 radial family of the
same field starts on the tangent line, off the sphere, for `s ≠ 0`; the frozen SG-33 normal family
does not keep the end point `γ(2)` for `0 < |s| < 1`. -/
def CtlNaiveEndpoints : Prop :=
  (∀ s : ℝ, s ≠ 0 → ∀ v : Fin 2 → ℝ,
    Smink.radialVar (normalGeo Smink sphS ellIn 0) ctlV₁ s 0 ≠ sphS v) ∧
  ∀ s : ℝ, s ≠ 0 → |s| < 1 →
    normalVar Smink sphS ellIn 0 (uStd 0) s 2 ≠ normalGeo Smink sphS ellIn 0 2

/-- **Ctl-21** (junction negative control, direct): mismatched junction values give different
junction points for every `s ≠ 0` (the glued slice would jump). -/
def CtlJunctionMismatch : Prop :=
  ∀ (V₁ V₂ : ℝ → E4) (t₁ s : ℝ), V₁ t₁ ≠ V₂ t₁ → s ≠ 0 →
    Smink.radialVar (normalGeo Smink sphS ellIn 0) V₁ s t₁ ≠
      Smink.radialVar (normalGeo Smink sphS ellIn 0) V₂ s t₁

/-- **Ctl-22** (consumer; must go through `TrappedSurfaceVariationPackage`): on the ingoing sphere,
for every surface Jacobi family, the focal branch holds at `t₁ = 1` and for `b = 2` there is an
actual surface-start variation with `E″(0) < 0` and negative-energy slices. -/
def CtlSurfaceVariationConsumer : Prop :=
  ∀ J : Fin 2 → ℝ → E4, IsSurfaceJacobi Smink sphS ellIn 0 uStd J →
    ∃ c : Fin 2 → ℝ, c ≠ 0 ∧ ∃ β : ℝ,
      focalComb J c 1 = β • vel (E := E4) (normalGeo Smink sphS ellIn 0) 1 ∧
      ∃ (V₁ V₂ : ℝ → E4) (Q τ δ : ℝ), Q < 0 ∧
        IsSurfaceStartVariation Smink sphS ellIn 0 (∑ a, c a • uStd a) V₁ V₂ τ 1 2 δ Q ∧
        ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s ≠ 0 → |s| < s₀ →
          surfStartEnergy Smink sphS ellIn 0 (∑ a, c a • uStd a) V₁ V₂ τ 1 2 s < 0

/-- **Ctl-23** (outgoing anti-control through G13 and the frozen SG-34 `ctlOutgoingNoNegIndex`):
on the outgoing sphere, every actual surface-start variation of an admissible broken pair has
`E″(0) ≥ 0`. -/
def CtlOutgoingNoNegEnergy : Prop :=
  ∀ (w : Fin 2 → ℝ) (V₁ V₂ : ℝ → E4) (τ t₁ b δ Q : ℝ),
    C1Along (normalGeo Smink sphS ellOut 0) V₁ (normalDom Smink sphS ellOut 0) →
    C1Along (normalGeo Smink sphS ellOut 0) V₂ (normalDom Smink sphS ellOut 0) →
    (∀ t ∈ normalDom Smink sphS ellOut 0,
      Smink.gA (normalGeo Smink sphS ellOut 0) V₁ (vel (normalGeo Smink sphS ellOut 0)) t = 0 ∧
      Smink.gA (normalGeo Smink sphS ellOut 0) V₂ (vel (normalGeo Smink sphS ellOut 0)) t = 0) →
    V₁ 0 = surfTan (E := E4) sphS 0 w → V₁ t₁ = V₂ t₁ → V₂ b = 0 →
    IsSurfaceStartVariation Smink sphS ellOut 0 w V₁ V₂ τ t₁ b δ Q → 0 ≤ Q

/-- All SG-35 controls. -/
def SG35Controls : Prop :=
  CtlSurfaceStartNumbers ∧ CtlFocalZeroEnergy ∧ CtlOutgoingEnergy ∧ CtlBoundarySign ∧
    CtlNaiveEndpoints ∧ CtlJunctionMismatch ∧ CtlSurfaceVariationConsumer ∧ CtlOutgoingNoNegEnergy

end Control

end SG35Spec

end SingularityLab.Geometry
