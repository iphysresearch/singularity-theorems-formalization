import SingularityLab.Geometry.SG38Spec
import SingularityLab.Geometry.C2TwoChartFieldDefs

/-!
# SG-39 C1 (P-03 main line, Q2 geometric bridge, bounded): the SG-38 density coefficient of the
actual surface-start family, the surface index `I(V) + χ`, and actual longitudinal corrections

Written and type-checked **before** any SG-39 proof ("C1" = per-round prior registration, not `C¹`
regularity).  SG-38 is accepted only at the **criterion** level: its G28/G30 take the actual family
and the sign of its second-order density coefficient as hypotheses, and its controls move in a flat
sector along a physically straight base.  SG-39 connects, in one general actual `C²` space-time `S`:

* the SG-35 **actual surface-start family** `surfFam = surfStartVar` (head piece in the chart of
  `σ u₀` starting on `σ(u₀ + s w)`, SG-23 radial pieces `exp_{γ(t)}(s V(t))` following `γ` across
  charts, fixed end `γ(b)`),
* the SG-38 **actual density** `famDensity S c s t = g(∂ₜc, ∂ₜc)` and its coefficients
  `famFirst`/`famSecond` (first/second `s`-derivative at `s = 0`),
* the SG-34 **surface index** `surfaceIndex = I(V₁;0,t₁) + I(V₂;t₁,b) + χ(w,w)`,
* the **actual longitudinal (transverse null) correction** `e(c′) = e(c) + s² N`, `N(0,·) = ν L`,
  `g(L, γ′) = −1`, in a chart that may depend on `t`.

## Targets (general `S`)

* G32 `RadialDensityCoeff`: along an actual geodesic, the radial family has density coefficients
  `(2 g(D_tV, γ′), 2 q_V)`, `q_V = g(D_tV, D_tV) − g(R(V,γ′)γ′, V)` — curvature enters pointwise.
* G33 `CorrectionCoefficient` (general, chart-local, cross-chart): for an actual family `c` (fixed-`t`
  `C²` regularity in `s` of its reading and `t`-velocity reading — **not** the SG-38 joint `C²`) and an
  actual family `c′` with `e(c′) = e(c) + s² N` near `(0,t)`, `N(0,·) = ν L`, over an actual geodesic:
  `Q_{c′}(t) = Q_c(t) + 4 (ν λ)′(t)`, `λ = g(L, γ′)`; normalized `λ ≡ −1`: `Q − 4ν′`.  Proved from the
  geodesic equation and metric compatibility, not assumed.
* G34 `SurfaceDensityIndex`: for the SG-35 surface-start family, pointwise `Q = 2 q_{Vᵢ}` on the radial
  pieces, `Q = 2(q_{V₁} + (g(A,γ′))′)` on the head piece (`A` = chart covariant `s`-acceleration
  `headAcc`), boundary values `g(A,γ′)(0) = II_ℓ(w,w)` (start on `σ`), `g(A,γ′)(τ) = 0` (radial
  junction), piecewise continuity, and the integrated identities
  `∫₀^τ Q = 2(I(V₁;0,τ) + χ(w,w))`, `∫₀^b Q = 2·surfaceIndex`, `∫₀^b famFirst = 0` (end fixed,
  `V₂(b) = 0`; normal `g(∂_wσ, ℓ) = 0`).
* G35 `SurfaceCorrectionDichotomy`: (a) a continuous, piecewise `C¹` profile `ν`, `ν(0) = ν(b) = 0`,
  with `Q − 4ν′ ≡ 2·surfaceIndex/b` on the open pieces, and every actual chart-local normalized
  correction of the surface family with this profile has second coefficient `≡ 2·surfaceIndex/b`;
  (b) if `surfaceIndex ≥ 0`, every admissible profile leaves `Q − 4ν′ ≥ 0` somewhere.
* Root `SG39MainRoot S = G32 ∧ G33 ∧ G34 ∧ G35`.

## Controls (same actual object `TwoChart.S`, strict `C²`, two charts; base `γ = gamTC`, surface
`σ = sigTC`, `ℓ = ellTC`, `b = 5/2` as frozen in SG-38)

* Ctl-1 `TCXIndexData`: along `γ` the `x`-screen field `V = f e₁` (`f = 1 − 2t/5`) has actual
  `q_V = (a f′ + a′ f)² + a a″ f²` (actual `riemA`: `R(V,γ′)γ′ = −(a″/a) f e₁`, `a″ = 6|τ|` not
  differentiable at `0`); `χ(∂_p,∂_p) = c₀ = a a′(−5/4) = −14175/1024`.
* Ctl-2 `TCTwoFamilies`: two actual `x`-families from `σ(s e_p)` to `γ(5/2)` with the same `V`:
  `famXA` (second-order term chosen so that `A = c₀ f² e₀`: `Q = 2 q_V + (8/5) c₀ f`, curvature
  `a a″ f²` visible pointwise) and SG-38's `famXTC` (`Q = (8/25) a²`); pointwise different, equal
  integrals `= 2(I(V) + χ(∂_p,∂_p))`.
* N1 `TCXNoCorrection`: in the `x` direction `I + χ > 0` although `χ(∂_p,∂_p) < 0`: no admissible
  profile makes either `x`-family's corrected coefficient negative everywhere.
* N2 `TCRegularityObstruction`: averaging-corrected `famXA` has constant coefficient but its profile
  derivative inherits `a″ = 6|τ|`: the SG-38 joint-`C²` premise `IsChartC2FamilyAt` fails at the chart
  switch time `t = 5/4` (precise obstruction; minimal valid hypothesis = G33's fixed-`t` form).
* Ctl-4 `TCMixedConnection` (positive): mixed direction `w_B = ∂_p + 3∂_q`; the correction identity
  holds in closed form for every profile; `I(V_B) + χ(w_B,w_B) = (5/4) avgB < 0`; the averaging
  profile `nuB` gives coefficient `≡ avgB < 0` and an actual future timelike family surface
  connection across both charts (via the frozen SG-38 G30).
* Consumers (through SG-39 general theorems): `TCCorrectionViaG33` (G33 in both atlas charts on
  `famXTC → famXA`, curvature-bearing profile `nuX`), `TCSurfaceFamilyViaG34` (G34/G35 on the
  actual SG-35 family in `TwoChart.S`).

**Not claimed / OPEN**: a general cross-chart construction of the corrected surface-start family and
the fixed-`t` reading regularity of its radial pieces (non-vacuity of G35(a)'s correction clause for
the SG-35 family in general); a piecewise uniform timelike criterion under the minimal hypothesis
(SG-38 G28 needs joint `C²`, which N2 shows fails); Q3–Q5; complete `C²` HP; P-07+ (separate track,
`OPEN_WITH_CONTROLS`, no Lean target this round).  No weakening or novelty is claimed.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG39Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory
open SG32Spec SG34Spec SG35Spec SG36Spec SG38Spec

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-! ### Constructions (transparent) -/

/-- (Construction) first `s`-coefficient of the actual density at `t`. -/
noncomputable def famFirst (S : LorentzSpacetimeC2 E X) (c : ℝ → ℝ → X) (t : ℝ) : ℝ :=
  deriv (fun s => famDensity S c s t) 0

/-- (Construction) second `s`-coefficient `Q(t)` of the actual density at `t`. -/
noncomputable def famSecond (S : LorentzSpacetimeC2 E X) (c : ℝ → ℝ → X) (t : ℝ) : ℝ :=
  deriv (deriv (fun s => famDensity S c s t)) 0

/-- (Construction) the SG-23 radial family `(s,t) ↦ radialVar γ V s t`. -/
noncomputable def radialFam (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (V : ℝ → E) :
    ℝ → ℝ → X :=
  fun s t => S.radialVar γ V s t

/-- (Construction) the SG-35 glued surface-start family `(s,t) ↦ surfStartVar … s t`. -/
noncomputable def surfFam (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (V₁ V₂ : ℝ → E) (τ t₁ : ℝ) : ℝ → ℝ → X :=
  fun s t => surfStartVar S σ ℓ u₀ w V₁ V₂ τ t₁ s t

/-- (Construction) chart-`c` covariant `s`-acceleration of the head piece at `s = 0`
(`c = chartAt E (σ u₀)`): `A(t) = (1 − t/τ) K₀″(0) + (t/τ) K₁″(0) + Γ_c(V_c, V_c)`. -/
noncomputable def headAcc (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (V : ℝ → E) (τ t : ℝ) : E :=
  (1 - t / τ) • deriv (deriv (startCorr (E := E) σ u₀ w)) 0 +
    (t / τ) • deriv (deriv (joinCorr S σ ℓ u₀ V τ)) 0 +
    (S.met (σ u₀)).Γ (chartAt E (σ u₀) (normalGeo S σ ℓ u₀ t))
      (rep (chartAt E (σ u₀)) (normalGeo S σ ℓ u₀) V t)
      (rep (chartAt E (σ u₀)) (normalGeo S σ ℓ u₀) V t)

/-- (Construction) `g_c(A(t), γ′(t))` in the chart `c = chartAt E (σ u₀)`. -/
noncomputable def headPair (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (V : ℝ → E) (τ t : ℝ) : ℝ :=
  (S.met (σ u₀)).g (chartAt E (σ u₀) (normalGeo S σ ℓ u₀ t)) (headAcc S σ ℓ u₀ w V τ t)
    (deriv (fun r => chartAt E (σ u₀) (normalGeo S σ ℓ u₀ r)) t)

/-- (Construction) the open pieces `(0,τ) ∪ (τ,t₁) ∪ (t₁,b)` of the glued family. -/
def pieceSet (τ t₁ b : ℝ) : Set ℝ := Ioo 0 τ ∪ Ioo τ t₁ ∪ Ioo t₁ b

/-! ### Predicates -/

/-- **Coefficients of the actual density at `t`**: near `s = 0` the density `s ↦ famDensity S c s t`
is differentiable with derivative `D₁`, `D₁(0) = Q₁`, and `D₁` has derivative `Q₂` at `0`. -/
def HasFamCoeffs (S : LorentzSpacetimeC2 E X) (c : ℝ → ℝ → X) (t Q₁ Q₂ : ℝ) : Prop :=
  ∃ D₁ : ℝ → ℝ, (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun r => famDensity S c r t) (D₁ s) s) ∧
    D₁ 0 = Q₁ ∧ HasDerivAt D₁ Q₂ 0

/-- **Chart-local normalized transverse (longitudinal) correction** of the actual family `c` into the
actual family `c′` at `t` with scalar profile `ν`: in **some** atlas chart `e` (it may depend on `t`)
both families stay in the source near `(0,t)` and `e(c′) = e(c) + s² N`; the slices of `c` and of `N`
are differentiable in `t`; the reading of `c` and its `t`-velocity reading are `C²` in `s` at fixed `t`
(not jointly), so are `N` and its `t`-derivative; `N(0,·) = ν L` near `t` with `ν`, `L`
differentiable at `t`, and `L` is normalized against the base velocity: `g(L, γ′) = −1` near `t`. -/
def IsChartCorrectionAt (S : LorentzSpacetimeC2 E X) (c c' : ℝ → ℝ → X) (t : ℝ) (ν : ℝ → ℝ) :
    Prop :=
  ∃ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (N : ℝ → ℝ → E) (L : ℝ → E),
    (∀ᶠ p in 𝓝 ((0 : ℝ), t), c p.1 p.2 ∈ e.source ∧ c' p.1 p.2 ∈ e.source ∧
      e (c' p.1 p.2) = e (c p.1 p.2) + p.1 ^ 2 • N p.1 p.2) ∧
    (∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun r => e (c s r)) t ∧
      DifferentiableAt ℝ (fun r => N s r) t) ∧
    ContDiffAt ℝ 2 (fun s => e (c s t)) 0 ∧ ContDiffAt ℝ 2 (fun s => famVelRead e c (s, t)) 0 ∧
    ContDiffAt ℝ 2 (fun s => N s t) 0 ∧ ContDiffAt ℝ 2 (fun s => deriv (fun r => N s r) t) 0 ∧
    (∀ᶠ r in 𝓝 t, N 0 r = ν r • L r) ∧ DifferentiableAt ℝ ν t ∧ DifferentiableAt ℝ L t ∧
    (∀ᶠ r in 𝓝 t, (S.metric e he).g (e (c 0 r)) (L r) (deriv (fun r' => e (c 0 r')) r) = -1)

/-! ### Targets -/

/-- **G32: the radial family's density coefficients** — curvature enters the second coefficient
pointwise: `(2 g(D_tV, γ′), 2 q_V)`, `q_V = indexDensity`. -/
def RadialDensityCoeff (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (γ : ℝ → X) (I : Set ℝ) (V : ℝ → E), S.IsSpacetimeGeodesic γ I → C1Along γ V I →
    ∀ t ∈ I, famDensity S (radialFam S γ V) 0 t = S.gA γ (vel γ) (vel γ) t ∧
      HasFamCoeffs S (radialFam S γ V) t (2 * S.gA γ (S.covDA γ V) (vel γ) t)
        (2 * S.indexDensity γ V t)

/-- **G33: the coefficient of an actual longitudinal correction** (general `λ = g(L,γ′)`, and the
normalized `λ ≡ −1` form `Q − 4ν′`); chart-local, the chart may depend on `t`. -/
def CorrectionCoefficient (S : LorentzSpacetimeC2 E X) : Prop :=
  (∀ (c c' : ℝ → ℝ → X) (γ : ℝ → X) (I : Set ℝ) (t : ℝ) (e : OpenPartialHomeomorph X E)
      (he : e ∈ atlas E X) (N : ℝ → ℝ → E) (ν : ℝ → ℝ) (L : ℝ → E) (μ : ℝ),
    S.IsSpacetimeGeodesic γ I → t ∈ I → (∀ᶠ r in 𝓝 t, c 0 r = γ r) →
    (∀ᶠ p in 𝓝 ((0 : ℝ), t), c p.1 p.2 ∈ e.source ∧ c' p.1 p.2 ∈ e.source ∧
      e (c' p.1 p.2) = e (c p.1 p.2) + p.1 ^ 2 • N p.1 p.2) →
    (∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun r => e (c s r)) t ∧
      DifferentiableAt ℝ (fun r => N s r) t) →
    ContDiffAt ℝ 2 (fun s => e (c s t)) 0 → ContDiffAt ℝ 2 (fun s => famVelRead e c (s, t)) 0 →
    ContDiffAt ℝ 2 (fun s => N s t) 0 → ContDiffAt ℝ 2 (fun s => deriv (fun r => N s r) t) 0 →
    (∀ᶠ r in 𝓝 t, N 0 r = ν r • L r) → DifferentiableAt ℝ ν t → DifferentiableAt ℝ L t →
    HasDerivAt (fun r => ν r *
      (S.metric e he).g (e (c 0 r)) (L r) (deriv (fun r' => e (c 0 r')) r)) μ t →
    ∃ Q₁ Q₂ : ℝ, HasFamCoeffs S c t Q₁ Q₂ ∧ HasFamCoeffs S c' t Q₁ (Q₂ + 4 * μ)) ∧
  (∀ (c c' : ℝ → ℝ → X) (γ : ℝ → X) (I : Set ℝ) (t : ℝ) (ν : ℝ → ℝ),
    S.IsSpacetimeGeodesic γ I → t ∈ I → (∀ᶠ r in 𝓝 t, c 0 r = γ r) →
    IsChartCorrectionAt S c c' t ν →
    ∃ Q₁ Q₂ : ℝ, HasFamCoeffs S c t Q₁ Q₂ ∧ HasFamCoeffs S c' t Q₁ (Q₂ - 4 * deriv ν t) ∧
      famSecond S c' t = famSecond S c t - 4 * deriv ν t)

/-- **G34: the SG-38 density coefficients of the actual SG-35 surface-start family and the surface
index** (pointwise on the pieces, boundary values, piecewise continuity, integrated identities). -/
def SurfaceDensityIndex (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ) (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ →
    ∀ (V₁ V₂ : ℝ → E) (τ t₁ b : ℝ),
      C1Along (normalGeo S σ ℓ u₀) V₁ (normalDom S σ ℓ u₀) →
      C1Along (normalGeo S σ ℓ u₀) V₂ (normalDom S σ ℓ u₀) →
      0 < τ → τ < t₁ → t₁ < b → b ∈ normalDom S σ ℓ u₀ →
      V₁ 0 = surfTan σ u₀ w → V₁ t₁ = V₂ t₁ → V₂ b = 0 →
      (∀ t ∈ Icc 0 τ, normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source) →
      (∀ t ∈ Ioo 0 τ,
        HasDerivAt (headPair S σ ℓ u₀ w V₁ τ) (deriv (headPair S σ ℓ u₀ w V₁ τ) t) t ∧
        HasFamCoeffs S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) t
          (2 * S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) V₁)
            (vel (normalGeo S σ ℓ u₀)) t)
          (2 * (S.indexDensity (normalGeo S σ ℓ u₀) V₁ t +
            deriv (headPair S σ ℓ u₀ w V₁ τ) t))) ∧
      (∀ t ∈ Ioo τ t₁, HasFamCoeffs S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) t
          (2 * S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) V₁)
            (vel (normalGeo S σ ℓ u₀)) t)
          (2 * S.indexDensity (normalGeo S σ ℓ u₀) V₁ t)) ∧
      (∀ t ∈ Ioo t₁ b, HasFamCoeffs S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) t
          (2 * S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) V₂)
            (vel (normalGeo S σ ℓ u₀)) t)
          (2 * S.indexDensity (normalGeo S σ ℓ u₀) V₂ t)) ∧
      headPair S σ ℓ u₀ w V₁ τ 0 = nullSecondFF S σ ℓ u₀ w w ∧
      headPair S σ ℓ u₀ w V₁ τ τ = 0 ∧
      ContinuousOn (famSecond S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁)) (Ioo 0 τ) ∧
      ContinuousOn (famSecond S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁)) (Ioo τ t₁) ∧
      ContinuousOn (famSecond S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁)) (Ioo t₁ b) ∧
      IntervalIntegrable (famSecond S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁)) volume 0 b ∧
      (∫ t in (0 : ℝ)..τ, famSecond S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) t) =
        2 * (S.indexForm (normalGeo S σ ℓ u₀) V₁ 0 τ + chiForm S σ ℓ u₀ w w) ∧
      (∫ t in (0 : ℝ)..b, famSecond S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) t) =
        2 * surfaceIndex S σ ℓ u₀ w V₁ V₂ t₁ b ∧
      (∫ t in (0 : ℝ)..b, famFirst S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) t) = 0

/-- **G35: the surface-index dichotomy for longitudinal corrections of the actual surface family.** -/
def SurfaceCorrectionDichotomy (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ) (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ →
    ∀ (V₁ V₂ : ℝ → E) (τ t₁ b : ℝ),
      C1Along (normalGeo S σ ℓ u₀) V₁ (normalDom S σ ℓ u₀) →
      C1Along (normalGeo S σ ℓ u₀) V₂ (normalDom S σ ℓ u₀) →
      0 < τ → τ < t₁ → t₁ < b → b ∈ normalDom S σ ℓ u₀ →
      V₁ 0 = surfTan σ u₀ w → V₁ t₁ = V₂ t₁ → V₂ b = 0 →
      (∀ t ∈ Icc 0 τ, normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source) →
      (∃ ν : ℝ → ℝ, ν 0 = 0 ∧ ν b = 0 ∧ ContinuousOn ν (Icc 0 b) ∧
        (∀ t ∈ pieceSet τ t₁ b, HasDerivAt ν
          ((famSecond S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) t -
            2 * surfaceIndex S σ ℓ u₀ w V₁ V₂ t₁ b / b) / 4) t) ∧
        ∀ c' : ℝ → ℝ → X,
          (∀ t ∈ pieceSet τ t₁ b, IsChartCorrectionAt S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) c' t ν) →
          ∀ t ∈ pieceSet τ t₁ b, famSecond S c' t = 2 * surfaceIndex S σ ℓ u₀ w V₁ V₂ t₁ b / b) ∧
      (0 ≤ surfaceIndex S σ ℓ u₀ w V₁ V₂ t₁ b →
        ∀ ν ν' : ℝ → ℝ, ContinuousOn ν (Icc 0 b) → ν 0 = 0 → ν b = 0 →
          (∀ t ∈ pieceSet τ t₁ b, HasDerivAt ν (ν' t) t) → IntervalIntegrable ν' volume 0 b →
          ∃ t ∈ pieceSet τ t₁ b,
            0 ≤ famSecond S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁) t - 4 * ν' t)

/-- **SG-39 main root**: G32 ∧ G33 ∧ G34 ∧ G35. -/
def SG39MainRoot (S : LorentzSpacetimeC2 E X) : Prop :=
  RadialDensityCoeff S ∧ CorrectionCoefficient S ∧ SurfaceDensityIndex S ∧
    SurfaceCorrectionDichotomy S

end General

/-! ### Controls in the strict `C²` two-chart space-time `TwoChart.S` (registered before any proof) -/

section Control

/-- (Input) the profile `f(t) = 1 − 2t/5` (`f(0) = 1`, `f(5/2) = 0`). -/
noncomputable def fX (t : ℝ) : ℝ := 1 - 2 * t / 5

/-- (Input) `c₀ = a(−5/4) a′(−5/4)` (registered value `−14175/1024 = χ(∂_p, ∂_p)`). -/
noncomputable def cZero : ℝ := StrictC2.a (-5 / 4) * StrictC2.da (-5 / 4)

/-- (Input) the `x`-screen field `V = f e₁` along `γ = gamTC` (physical components). -/
noncomputable def VX : ℝ → StrictC2.E4 :=
  TwoChart.physField gamTC (fun r => fX r • (StrictC2.ev 1 : StrictC2.E4))

/-- (Input) `k(t) = (f²(a a′ − c₀))′` at `τ = −5/4 + t` (explicit). -/
noncomputable def kA (t : ℝ) : ℝ :=
  2 * fX t * (-(2 / 5)) * (StrictC2.a (-5 / 4 + t) * StrictC2.da (-5 / 4 + t) - cZero) +
    fX t ^ 2 * (StrictC2.da (-5 / 4 + t) ^ 2 + StrictC2.a (-5 / 4 + t) * StrictC2.dda (-5 / 4 + t))

/-- (Input) the curvature-visible `x`-family in physical coordinates
`(τ − (s²/2) f²(a a′ − c₀), s f, τ, 0)`, `τ = −5/4 + t`. -/
noncomputable def famXAPhys (s t : ℝ) : StrictC2.E4 :=
  ![-5 / 4 + t - s ^ 2 / 2 *
      (fX t ^ 2 * (StrictC2.a (-5 / 4 + t) * StrictC2.da (-5 / 4 + t) - cZero)),
    s * fX t, -5 / 4 + t, 0]

/-- (Input) the actual family `H⁻¹ ∘ famXAPhys`. -/
noncomputable def famXA (s t : ℝ) : TwoChart.Carrier := TwoChart.H.symm (famXAPhys s t)

/-- (Input) `L = (1/2, 0, −1/2, 0)` (`g(L, γ′) = −1`). -/
noncomputable def lVec : StrictC2.E4 := ![1 / 2, 0, -1 / 2, 0]

/-- (Input) the corrected curvature-visible family `H⁻¹(famXAPhys + s² ν L)`. -/
noncomputable def famXAc (ν : ℝ → ℝ) (s t : ℝ) : TwoChart.Carrier :=
  TwoChart.H.symm (famXAPhys s t + (s ^ 2 * ν t) • lVec)

/-- (Input) the second coefficient of `famXA`: `2k + (8/25) a²`. -/
noncomputable def qA (t : ℝ) : ℝ := 2 * kA t + 8 / 25 * StrictC2.a (-5 / 4 + t) ^ 2

/-- (Input) `avg qA = (2/5) ∫₀^{5/2} qA`. -/
noncomputable def avgA : ℝ := 2 / 5 * ∫ r in (0 : ℝ)..(5 / 2), qA r

/-- (Input) the averaging profile for `famXA`: `ν(t) = (1/4) ∫₀^t (qA − avgA)`. -/
noncomputable def nuA (t : ℝ) : ℝ := 1 / 4 * ∫ r in (0 : ℝ)..t, (qA r - avgA)

/-- (Input) the profile `ν_X = −f²(a a′ − c₀)/2` relating `famXTC` and `famXA` (`L = e₀`). -/
noncomputable def nuX (t : ℝ) : ℝ :=
  -(fX t ^ 2 * (StrictC2.a (-5 / 4 + t) * StrictC2.da (-5 / 4 + t) - cZero)) / 2

/-- (Input) the mixed surface direction `w_B = ∂_p + 3 ∂_q`. -/
noncomputable def wB : Fin 2 → ℝ := uStd 0 + (3 : ℝ) • uStd 1

/-- (Input) the mixed field `V_B = f (e₁ + 3 e₃)` along `γ`. -/
noncomputable def VB : ℝ → StrictC2.E4 :=
  TwoChart.physField gamTC
    (fun r => fX r • ((StrictC2.ev 1 : StrictC2.E4) + (3 : ℝ) • (StrictC2.ev 3 : StrictC2.E4)))

/-- (Input) the mixed family in physical coordinates
`γ(t) + s f e₁ + (σ(0, 3 s f) − σ(0,0)) + s² ν L`. -/
noncomputable def famBPhys (ν : ℝ → ℝ) (s t : ℝ) : StrictC2.E4 :=
  ![-5 / 4 + t - s ^ 2 * (3 * fX t) ^ 2 / 4 + s ^ 2 * ν t / 2, s * fX t,
    -5 / 4 + t + s ^ 2 * (3 * fX t) ^ 2 / 4 - s ^ 2 * ν t / 2, s * (3 * fX t)]

/-- (Input) the actual mixed family `H⁻¹ ∘ famBPhys ν`. -/
noncomputable def famB (ν : ℝ → ℝ) (s t : ℝ) : TwoChart.Carrier :=
  TwoChart.H.symm (famBPhys ν s t)

/-- (Input) the uncorrected second coefficient of the mixed family:
`−(72/5) f + (8/25) a² + 72/25`. -/
noncomputable def qB (t : ℝ) : ℝ := -(72 / 5) * fX t + 8 / 25 * StrictC2.a (-5 / 4 + t) ^ 2 + 72 / 25

/-- (Input) `avg qB = (2/5) ∫₀^{5/2} qB`. -/
noncomputable def avgB : ℝ := 2 / 5 * ∫ r in (0 : ℝ)..(5 / 2), qB r

/-- (Input) the averaging profile `ν(t) = (1/4) ∫₀^t (qB − avgB)`. -/
noncomputable def nuB (t : ℝ) : ℝ := 1 / 4 * ∫ r in (0 : ℝ)..t, (qB r - avgB)

/-- **Ctl-1: curvature and the strict `C²` coefficient enter the actual index density** along the
same base; `χ(∂_p, ∂_p) = c₀ < 0`; the field data. -/
def TCXIndexData : Prop :=
  (∀ t : ℝ, TwoChart.S.riemA gamTC VX (vel gamTC) (vel gamTC) t =
    TwoChart.physField gamTC (fun _ => (fX t * (-(StrictC2.dda (-5 / 4 + t) /
      StrictC2.a (-5 / 4 + t)))) • (StrictC2.ev 1 : StrictC2.E4)) t) ∧
  (∀ t : ℝ, TwoChart.S.indexDensity gamTC VX t =
    (StrictC2.a (-5 / 4 + t) * (-(2 / 5)) + StrictC2.da (-5 / 4 + t) * fX t) ^ 2 +
      StrictC2.a (-5 / 4 + t) * StrictC2.dda (-5 / 4 + t) * fX t ^ 2) ∧
  chiForm TwoChart.S sigTC ellTC 0 (uStd 0) (uStd 0) = cZero ∧ cZero = -(14175 / 1024) ∧
  surfTan (E := StrictC2.E4) sigTC 0 (uStd 0) = StrictC2.ev 1 ∧
  VX 0 = StrictC2.ev 1 ∧ VX (5 / 2) = 0 ∧ C1Along gamTC VX univ ∧
  0 < StrictC2.a (-5 / 4) * StrictC2.dda (-5 / 4) * fX 0 ^ 2 ∧
  ¬ DifferentiableAt ℝ StrictC2.dda 0

/-- **Ctl-2: two actual `x`-families with the same field** from `σ(s e_p)` to `γ(5/2)`: closed-form
coefficients, the pointwise identity `Q = 2 q_V + 2 (g(A,γ′))′` for each (curvature `a a″ f²`
visible in `qA`), pointwise difference, equal integrals `= 2(I(V) + χ(∂_p,∂_p))`. -/
def TCTwoFamilies : Prop :=
  (∀ s : ℝ, famXA s 0 = sigTC (0 + s • uStd 0) ∧ famXA s (5 / 2) = gamTC (5 / 2)) ∧
  (∀ t : ℝ, famXA 0 t = gamTC t) ∧
  (∀ t : ℝ, HasFamCoeffs TwoChart.S famXA t 0 (qA t)) ∧
  (∀ t : ℝ, HasFamCoeffs TwoChart.S famXTC t 0 (8 / 25 * StrictC2.a (-5 / 4 + t) ^ 2)) ∧
  (∀ t : ℝ, qA t = 2 * TwoChart.S.indexDensity gamTC VX t + 8 / 5 * cZero * fX t) ∧
  (∀ t : ℝ, 8 / 25 * StrictC2.a (-5 / 4 + t) ^ 2 = 2 * TwoChart.S.indexDensity gamTC VX t -
    2 * (2 * fX t * (-(2 / 5)) * (StrictC2.a (-5 / 4 + t) * StrictC2.da (-5 / 4 + t)) +
      fX t ^ 2 * (StrictC2.da (-5 / 4 + t) ^ 2 +
        StrictC2.a (-5 / 4 + t) * StrictC2.dda (-5 / 4 + t)))) ∧
  qA 0 ≠ 8 / 25 * StrictC2.a (-5 / 4) ^ 2 ∧
  (∫ t in (0 : ℝ)..(5 / 2), qA t) = ∫ t in (0 : ℝ)..(5 / 2), 8 / 25 * StrictC2.a (-5 / 4 + t) ^ 2 ∧
  (∫ t in (0 : ℝ)..(5 / 2), 8 / 25 * StrictC2.a (-5 / 4 + t) ^ 2) =
    2 * (TwoChart.S.indexForm gamTC VX 0 (5 / 2) +
      chiForm TwoChart.S sigTC ellTC 0 (uStd 0) (uStd 0))

/-- **N1: the `x` direction admits no correction** — `χ(∂_p,∂_p) < 0` but `I(V) + χ > 0`; for every
`C¹` profile vanishing at both ends, both actual `x`-families keep `Q − 4ν′ ≥ 0` somewhere. -/
def TCXNoCorrection : Prop :=
  cZero < 0 ∧
  0 < TwoChart.S.indexForm gamTC VX 0 (5 / 2) +
    chiForm TwoChart.S sigTC ellTC 0 (uStd 0) (uStd 0) ∧
  ∀ ν ν' : ℝ → ℝ, ContinuousOn ν' (Icc 0 (5 / 2)) →
    (∀ t ∈ Icc (0 : ℝ) (5 / 2), HasDerivAt ν (ν' t) t) → ν 0 = 0 → ν (5 / 2) = 0 →
    (∃ t ∈ Icc (0 : ℝ) (5 / 2), 0 ≤ famSecond TwoChart.S famXTC t - 4 * ν' t) ∧
    (∃ t ∈ Icc (0 : ℝ) (5 / 2), 0 ≤ famSecond TwoChart.S famXA t - 4 * ν' t)

/-- **N2: precise regularity obstruction.**  The averaging-corrected curvature-visible family has a
constant coefficient, keeps its endpoints, but its profile derivative is not differentiable at the
chart-switch time `t = 5/4` (`a″ = 6|τ|`), and the SG-38 joint-`C²` premise fails there. -/
def TCRegularityObstruction : Prop :=
  (∀ t : ℝ, HasDerivAt nuA ((qA t - avgA) / 4) t) ∧ nuA 0 = 0 ∧ nuA (5 / 2) = 0 ∧
  (∀ s : ℝ, famXAc nuA s 0 = sigTC (0 + s • uStd 0) ∧ famXAc nuA s (5 / 2) = gamTC (5 / 2)) ∧
  (∀ t : ℝ, HasFamCoeffs TwoChart.S (famXAc nuA) t 0 avgA) ∧ 0 < avgA ∧
  ¬ DifferentiableAt ℝ (fun r => (qA r - avgA) / 4) (5 / 4) ∧
  ¬ IsChartC2FamilyAt (E := StrictC2.E4) (famXAc nuA) (5 / 4)

/-- **Ctl-4 (positive): mixed direction, curvature in the index, actual cross-chart connection.** -/
def TCMixedConnection : Prop :=
  (∀ ν ν' : ℝ → ℝ, (∀ r, HasDerivAt ν (ν' r) r) → ∀ t : ℝ,
    HasFamCoeffs TwoChart.S (famB ν) t 0 (qB t - 4 * ν' t)) ∧
  (∀ (ν : ℝ → ℝ) (s : ℝ), ν 0 = 0 → famB ν s 0 = sigTC (0 + s • wB)) ∧
  (∀ (ν : ℝ → ℝ) (s : ℝ), ν (5 / 2) = 0 → famB ν s (5 / 2) = gamTC (5 / 2)) ∧
  (∀ (ν : ℝ → ℝ) (t : ℝ), famB ν 0 t = gamTC t) ∧
  TwoChart.S.indexForm gamTC VB 0 (5 / 2) + chiForm TwoChart.S sigTC ellTC 0 wB wB =
    5 / 4 * avgB ∧
  avgB < 0 ∧
  (∀ t : ℝ, HasDerivAt nuB ((qB t - avgB) / 4) t) ∧ nuB 0 = 0 ∧ nuB (5 / 2) = 0 ∧
  (∀ t : ℝ, HasFamCoeffs TwoChart.S (famB nuB) t 0 avgB) ∧
  ∃ δ : ℝ, IsFamilySurfaceConnection TwoChart.S sigTC ellTC 0 wB (famB nuB) (5 / 2) δ

/-- All SG-39 direct controls (positive and negative). -/
def SG39Controls : Prop :=
  TCXIndexData ∧ TCTwoFamilies ∧ TCXNoCorrection ∧ TCRegularityObstruction ∧ TCMixedConnection

/-- **Consumer A (through G33, both atlas charts)**: `famXTC → famXA` is a normalized chart-local
correction with the curvature-bearing profile `nuX` at every `t ∈ [0, 5/2]`, and G33 gives the
coefficient relation. -/
def TCCorrectionViaG33 : Prop :=
  ∀ t ∈ Icc (0 : ℝ) (5 / 2), IsChartCorrectionAt TwoChart.S famXTC famXA t nuX ∧
    famSecond TwoChart.S famXA t = famSecond TwoChart.S famXTC t - 4 * deriv nuX t

/-- **Consumer B (through G34/G35)**: the actual SG-35 surface-start family in `TwoChart.S`
(`τ = 1`, `t₁ = 2`, `b = 5/2`): `x` direction `∫ Q = (8/25) ∫ a² > 0` and no admissible profile;
mixed direction `∫ Q = (5/2) avgB < 0` and the averaging profile exists. -/
def TCSurfaceFamilyViaG34 : Prop :=
  (∫ t in (0 : ℝ)..(5 / 2),
      famSecond TwoChart.S (surfFam TwoChart.S sigTC ellTC 0 (uStd 0) VX VX 1 2) t) =
    ∫ t in (0 : ℝ)..(5 / 2), 8 / 25 * StrictC2.a (-5 / 4 + t) ^ 2 ∧
  (∀ ν ν' : ℝ → ℝ, ContinuousOn ν (Icc 0 (5 / 2)) → ν 0 = 0 → ν (5 / 2) = 0 →
    (∀ t ∈ pieceSet 1 2 (5 / 2), HasDerivAt ν (ν' t) t) →
    IntervalIntegrable ν' volume 0 (5 / 2) →
    ∃ t ∈ pieceSet 1 2 (5 / 2), 0 ≤
      famSecond TwoChart.S (surfFam TwoChart.S sigTC ellTC 0 (uStd 0) VX VX 1 2) t - 4 * ν' t) ∧
  (∫ t in (0 : ℝ)..(5 / 2),
      famSecond TwoChart.S (surfFam TwoChart.S sigTC ellTC 0 wB VB VB 1 2) t) = 5 / 2 * avgB ∧
  ∃ ν : ℝ → ℝ, ν 0 = 0 ∧ ν (5 / 2) = 0 ∧ ∀ t ∈ pieceSet 1 2 (5 / 2),
    HasDerivAt ν
      ((famSecond TwoChart.S (surfFam TwoChart.S sigTC ellTC 0 wB VB VB 1 2) t - avgB) / 4) t

end Control

end SG39Spec

end SingularityLab.Geometry
