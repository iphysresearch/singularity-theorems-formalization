import SingularityLab.Geometry.SG33Spec
import SingularityLab.Geometry.C2ConjDefs

/-!
# SG-34 C1 (P-03 main line, bounded): surface focal index — the second-variation core

Written and type-checked **before** any SG-34 proof (C1 commit).  P-03 main line, bounded step
"local focusing → global causality": along the SG-32/33 maximal null normal geodesic
`γ = normalGeo S σ ℓ u₀` (maximal domain `D = normalDom`), a **focal combination**
`Y = Σ c_a J_a` of the actual surface Jacobi fields (`c ≠ 0`, `Y(t₁) = β γ′(t₁)`, `0 < t₁ ∈ D`)
is turned into a negative direction of the **surface-boundary index form**

  `surfaceIndex w V₁ V₂ t₁ b = I(V₁; 0, t₁) + I(V₂; t₁, b) + χ(w, w)`,

`w = Σ c_a u_a`, `I(V; a, b) = ∫_a^b (g(D_tV, D_tV) − g(R(V,γ′)γ′, V))` (frozen `indexForm`),
boundary term `χ(w,w) = −II_ℓ(w,w)` (SG-32 G1), on broken screen fields `V₁` on `[0,t₁]`, `V₂` on
`[t₁,b]` with `V₁(0) = ∂_wσ` (tangent to the surface), `V₁(t₁) = V₂(t₁)`, `V₂(b) = 0`, for every
`b ∈ D` beyond `t₁`.  This is the index-form statement behind "beyond a focal point the null
normal geodesic is no longer extremal among curves from the surface" (Penrose 1965; Hawking–Ellis
1973 §4.5; O'Neill 1983 Ch. 10).

Constructions (transparent):

* `focalComb J c = Σ c_a J_a`;
* `screenFocal S σ ℓ u₀ J c β t₁ = Σ c_a J_a + ((−β/t₁) t) γ′` — the focal combination minus the
  tangential Jacobi field `(β/t₁) t γ′`, so that it vanishes at `t₁`;
* `surfaceIndex` as above.

Targets: `SurfaceFocalScreen` (G9: `screenFocal` is an actual Jacobi field on `D` orthogonal to
`γ′` with `D_t` orthogonal to `γ′`, value `∂_wσ` at `0`, zero at `t₁`; `D_t screenFocal (t₁)` is not
tangential and has positive norm; **zero surface index** `I(screenFocal; 0, t₁) + χ(w,w) = 0`),
`SurfaceFocalIndex` (G10: for `b ∈ D`, `t₁ < b`, an actual parallel `P` with `P(t₁) = −D_tY_s(t₁)`,
`W = conjCorrector P 0 t₁ b`, `ε = conjEps α β'` gives the broken field `(Y_s + εW, εW)` with surface
index `−2εα + ε²β' < 0`; and `Σ c_a J_a` is the actual variation field of the SG-33 `normalVar … w`
on a box containing `[0,b]`), `TrappedFocalIndexPackage` (G11: under the frozen SG-32 G5 hypotheses,
either positive-affine-parameter incompleteness along `ℓ` before `d/(−θ)`, or a focal combination at
`t₁ ≤ d/(−θ)` (same frame and `D` as G5) and, for every `b ∈ D` beyond `t₁` (such `b` exist), a broken
screen field with negative surface index), `SG34MainRoot`.

Controls (actual `C²` Minkowski `Smink`, unit sphere, `d = 2`, `w = u₀`-direction `uStd 0`):
`CtlFocalZeroIndex` (ingoing: `Y = (1−t) ∂σ`, zero surface index at `t₁ = 1`, direct),
`CtlFocalIndexNumbers` (ingoing, `b = 2`: `P = ∂σ`, `W = t(2−t) ∂σ`, `β' = 8/3`, `ε = 3/11`,
surface index `−42/121`, direct), `CtlFocalIndexConsumer` (G11 fires on the ingoing sphere through
the general theorem, focal time `1`, negative surface index for `b = 2`),
`CtlOutgoingIndex` (anti-control, outgoing: for `c ≠ 0`, `t > 0`, `I(Y; 0, t) + χ(w,w) = (1 + t)|c|² > 0`
and `Y(t) ∉ ℝ γ′(t)`).

**Not claimed** (remaining gaps, P-03 OPEN): the identification of `surfaceIndex` with the second
variation of an actual variation of curves starting on the surface; the longitudinal correction to
actual piecewise `C¹` timelike curves from the surface to `γ(b)` (SG-25-type correction with a free
initial endpoint) and any future-direction statement (no time-orientation hypothesis is used);
achronal boundaries `∂J⁺(T)`, limit curves, compactness of the congruence over a compact trapped
surface, Cauchy-surface argument, real (global) incompleteness, the complete `C²` Hawking–Penrose
theorem; basis independence of `θ`.  P-07+ stays OPEN_WITH_CONTROLS.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG34Spec

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec SG32Spec SG33Spec
open Minkowski (E4 ev)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-! ### Constructions -/

/-- (Construction) the focal combination `Σ c_a J_a`. -/
noncomputable def focalComb {d : ℕ} (J : Fin d → ℝ → E) (c : Fin d → ℝ) : ℝ → E :=
  fun t => ∑ a, c a • J a t

/-- (Construction) the screen focal field `Σ c_a J_a + ((−β/t₁) t) γ′` (vanishes at `t₁` when
`Σ c_a J_a (t₁) = β γ′(t₁)`). -/
noncomputable def screenFocal (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) (J : Fin d → ℝ → E) (c : Fin d → ℝ) (β t₁ : ℝ) :
    ℝ → E :=
  fun t => focalComb J c t + ((-β / t₁) * t) • vel (normalGeo S σ ℓ u₀) t

/-- (Construction) the surface-boundary index of a broken field:
`I(V₁; 0, t₁) + I(V₂; t₁, b) + χ(w, w)`. -/
noncomputable def surfaceIndex (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (V₁ V₂ : ℝ → E) (t₁ b : ℝ) : ℝ :=
  S.indexForm (normalGeo S σ ℓ u₀) V₁ 0 t₁ + S.indexForm (normalGeo S σ ℓ u₀) V₂ t₁ b +
    chiForm S σ ℓ u₀ w w

/-! ### Targets -/

/-- **G9: the screen focal field** — actual Jacobi field on `D`, screen, initial value `∂_wσ`,
zero at `t₁`, non-tangential positive `D_t` at `t₁`, zero surface index on `[0, t₁]`. -/
def SurfaceFocalScreen (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 →
  ∀ (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) (u : Fin d → Fin d → ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ → IsOrthonormalTangent S σ u₀ u →
    ∀ J : Fin d → ℝ → E, IsSurfaceJacobi S σ ℓ u₀ u J →
    ∀ (c : Fin d → ℝ) (t₁ β : ℝ), c ≠ 0 → t₁ ∈ normalDom S σ ℓ u₀ → 0 < t₁ →
      focalComb J c t₁ = β • vel (normalGeo S σ ℓ u₀) t₁ →
      S.IsJacobiAlong (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁) (normalDom S σ ℓ u₀) ∧
      screenFocal S σ ℓ u₀ J c β t₁ 0 = surfTan σ u₀ (∑ a, c a • u a) ∧
      screenFocal S σ ℓ u₀ J c β t₁ t₁ = 0 ∧
      (∀ t ∈ normalDom S σ ℓ u₀,
        S.gA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁) (vel (normalGeo S σ ℓ u₀)) t = 0 ∧
        S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁))
          (vel (normalGeo S σ ℓ u₀)) t = 0) ∧
      (∀ μ : ℝ, S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁) t₁ ≠
        μ • vel (normalGeo S σ ℓ u₀) t₁) ∧
      0 < S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁))
        (S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁)) t₁ ∧
      S.indexForm (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁) 0 t₁ +
        chiForm S σ ℓ u₀ (∑ a, c a • u a) (∑ a, c a • u a) = 0

/-- **G10: negative surface index beyond a focal point** (explicit broken construction) and the
SG-33 actual variation carrying the focal combination on a box containing `[0, b]`. -/
def SurfaceFocalIndex (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 →
  ∀ (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) (u : Fin d → Fin d → ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ → IsOrthonormalTangent S σ u₀ u →
    ∀ J : Fin d → ℝ → E, IsSurfaceJacobi S σ ℓ u₀ u J →
    ∀ (c : Fin d → ℝ) (t₁ β b : ℝ), c ≠ 0 → t₁ ∈ normalDom S σ ℓ u₀ → 0 < t₁ →
      focalComb J c t₁ = β • vel (normalGeo S σ ℓ u₀) t₁ → b ∈ normalDom S σ ℓ u₀ → t₁ < b →
      ∃ P : ℝ → E, S.IsParallelAlong (normalGeo S σ ℓ u₀) P (normalDom S σ ℓ u₀) ∧
        P t₁ = -S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁) t₁ ∧
        C1Along (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁) (normalDom S σ ℓ u₀) ∧
        C1Along (normalGeo S σ ℓ u₀) (conjCorrector P 0 t₁ b) (normalDom S σ ℓ u₀) ∧
        (∀ t ∈ normalDom S σ ℓ u₀,
          S.gA (normalGeo S σ ℓ u₀) (conjCorrector P 0 t₁ b) (vel (normalGeo S σ ℓ u₀)) t = 0) ∧
        conjCorrector P 0 t₁ b 0 = 0 ∧ conjCorrector P 0 t₁ b b = 0 ∧
        conjCorrector P 0 t₁ b t₁ = P t₁ ∧
        0 < conjEps
          (S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁))
            (S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁)) t₁)
          (S.indexForm (normalGeo S σ ℓ u₀) (conjCorrector P 0 t₁ b) 0 t₁ +
            S.indexForm (normalGeo S σ ℓ u₀) (conjCorrector P 0 t₁ b) t₁ b) ∧
        ∀ ε : ℝ,
          (fun t => screenFocal S σ ℓ u₀ J c β t₁ t + ε • conjCorrector P 0 t₁ b t) 0 =
            surfTan σ u₀ (∑ a, c a • u a) ∧
          (fun t => screenFocal S σ ℓ u₀ J c β t₁ t + ε • conjCorrector P 0 t₁ b t) t₁ =
            (fun t => ε • conjCorrector P 0 t₁ b t) t₁ ∧
          surfaceIndex S σ ℓ u₀ (∑ a, c a • u a)
              (fun t => screenFocal S σ ℓ u₀ J c β t₁ t + ε • conjCorrector P 0 t₁ b t)
              (fun t => ε • conjCorrector P 0 t₁ b t) t₁ b =
            -2 * ε * S.gA (normalGeo S σ ℓ u₀)
                (S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁))
                (S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁)) t₁ +
              ε ^ 2 * (S.indexForm (normalGeo S σ ℓ u₀) (conjCorrector P 0 t₁ b) 0 t₁ +
                S.indexForm (normalGeo S σ ℓ u₀) (conjCorrector P 0 t₁ b) t₁ b) ∧
          (ε = conjEps
              (S.gA (normalGeo S σ ℓ u₀)
                (S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁))
                (S.covDA (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁)) t₁)
              (S.indexForm (normalGeo S σ ℓ u₀) (conjCorrector P 0 t₁ b) 0 t₁ +
                S.indexForm (normalGeo S σ ℓ u₀) (conjCorrector P 0 t₁ b) t₁ b) →
            surfaceIndex S σ ℓ u₀ (∑ a, c a • u a)
              (fun t => screenFocal S σ ℓ u₀ J c β t₁ t + ε • conjCorrector P 0 t₁ b t)
              (fun t => ε • conjCorrector P 0 t₁ b t) t₁ b < 0) ∧
        ∃ L R δ : ℝ, b < R ∧ NormalVarBox S σ ℓ u₀ (∑ a, c a • u a) L R δ ∧
          ∀ t ∈ Ioo L R,
            varField (E := E) (normalVar S σ ℓ u₀ (∑ a, c a • u a)) t = focalComb J c t

/-- **G11: package** — the frozen SG-32 G5 dichotomy (same frame and maximal domain) with, in the
focal branch, a negative surface-index direction beyond the focal point for every `b ∈ D`. -/
def TrappedFocalIndexPackage (S : LorentzSpacetimeC2 E X) : Prop :=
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
            S.indexForm (normalGeo S σ ℓ u₀) (screenFocal S σ ℓ u₀ J c β t₁) 0 t₁ +
              chiForm S σ ℓ u₀ (∑ a, c a • u a) (∑ a, c a • u a) = 0 ∧
            (∃ b ∈ normalDom S σ ℓ u₀, t₁ < b) ∧
            ∀ b ∈ normalDom S σ ℓ u₀, t₁ < b →
              ∃ V₁ V₂ : ℝ → E,
                C1Along (normalGeo S σ ℓ u₀) V₁ (normalDom S σ ℓ u₀) ∧
                C1Along (normalGeo S σ ℓ u₀) V₂ (normalDom S σ ℓ u₀) ∧
                (∀ t ∈ normalDom S σ ℓ u₀,
                  S.gA (normalGeo S σ ℓ u₀) V₁ (vel (normalGeo S σ ℓ u₀)) t = 0 ∧
                  S.gA (normalGeo S σ ℓ u₀) V₂ (vel (normalGeo S σ ℓ u₀)) t = 0) ∧
                V₁ 0 = surfTan σ u₀ (∑ a, c a • u a) ∧ V₁ t₁ = V₂ t₁ ∧ V₂ b = 0 ∧
                surfaceIndex S σ ℓ u₀ (∑ a, c a • u a) V₁ V₂ t₁ b < 0) ∨
        ∀ t ∈ normalDom S σ ℓ u₀, t < (d : ℝ) / -nullExpansion S σ ℓ u₀ u)

/-- **SG-34 main root.** -/
def SG34MainRoot (S : LorentzSpacetimeC2 E X) : Prop :=
  SurfaceFocalScreen S ∧ SurfaceFocalIndex S ∧ TrappedFocalIndexPackage S

end General

/-! ### Controls (`Smink`, unit sphere, `d = 2`) -/

section Control

/-- **Ctl-12** ingoing sphere, direction `uStd 0` (`c = Pi.single 0 1`): for every surface Jacobi
family the focal combination is `(1 − t) ∂σ`, vanishes at `t₁ = 1` (`β = 0`), the screen focal field
equals it, `D_t = −∂σ` at `1`, and the surface index on `[0,1]` is exactly `0` (direct computation). -/
def CtlFocalZeroIndex : Prop :=
  ∀ J : Fin 2 → ℝ → E4, IsSurfaceJacobi Smink sphS ellIn 0 uStd J →
    (∀ t, focalComb J (Pi.single 0 1) t = (1 - t) • surfTan (E := E4) sphS 0 (uStd 0)) ∧
    focalComb J (Pi.single 0 1) 1 = (0 : ℝ) • vel (E := E4) (normalGeo Smink sphS ellIn 0) 1 ∧
    (∀ t, screenFocal Smink sphS ellIn 0 J (Pi.single 0 1) 0 1 t =
      (1 - t) • surfTan (E := E4) sphS 0 (uStd 0)) ∧
    Smink.covDA (normalGeo Smink sphS ellIn 0) (screenFocal Smink sphS ellIn 0 J (Pi.single 0 1) 0 1) 1 =
      -surfTan (E := E4) sphS 0 (uStd 0) ∧
    Smink.indexForm (normalGeo Smink sphS ellIn 0)
        (screenFocal Smink sphS ellIn 0 J (Pi.single 0 1) 0 1) 0 1 = 1 ∧
    chiForm Smink sphS ellIn 0 (∑ a, (Pi.single 0 1 : Fin 2 → ℝ) a • uStd a)
      (∑ a, (Pi.single 0 1 : Fin 2 → ℝ) a • uStd a) = -1

/-- **Ctl-13** explicit numbers, ingoing sphere, `b = 2`: with the constant (parallel) field
`P = ∂σ`, `W = conjCorrector P 0 1 2 = t(2−t) ∂σ`: `I(W;0,1) + I(W;1,2) = 8/3`, `α = 1`,
`ε = conjEps 1 (8/3) = 3/11`, surface index of `((1−t)∂σ + εW, εW)` on `[0,1] ∪ [1,2]` is
`−42/121` (direct computation). -/
def CtlFocalIndexNumbers : Prop :=
  Smink.indexForm (normalGeo Smink sphS ellIn 0)
      (conjCorrector (fun _ => surfTan (E := E4) sphS 0 (uStd 0)) 0 1 2) 0 1 +
    Smink.indexForm (normalGeo Smink sphS ellIn 0)
      (conjCorrector (fun _ => surfTan (E := E4) sphS 0 (uStd 0)) 0 1 2) 1 2 = 8 / 3 ∧
  conjEps 1 (8 / 3) = 3 / 11 ∧
  surfaceIndex Smink sphS ellIn 0 (uStd 0)
    (fun t => (1 - t) • surfTan (E := E4) sphS 0 (uStd 0) +
      (3 / 11 : ℝ) • conjCorrector (fun _ => surfTan (E := E4) sphS 0 (uStd 0)) 0 1 2 t)
    (fun t => (3 / 11 : ℝ) • conjCorrector (fun _ => surfTan (E := E4) sphS 0 (uStd 0)) 0 1 2 t)
    1 2 = -42 / 121

/-- **Ctl-14** the general package fires on the ingoing sphere (must go through
`TrappedFocalIndexPackage`): for every surface Jacobi family the focal branch holds with `t₁ = 1`,
and for `b = 2` there is an admissible (`C¹` along `γ`, orthogonal to `γ′`) broken screen field
starting at `∂_wσ` with negative surface index. -/
def CtlFocalIndexConsumer : Prop :=
  ∀ J : Fin 2 → ℝ → E4, IsSurfaceJacobi Smink sphS ellIn 0 uStd J →
    ∃ c : Fin 2 → ℝ, c ≠ 0 ∧ ∃ β : ℝ,
      focalComb J c 1 = β • vel (E := E4) (normalGeo Smink sphS ellIn 0) 1 ∧
      ∃ V₁ V₂ : ℝ → E4,
        C1Along (normalGeo Smink sphS ellIn 0) V₁ (normalDom Smink sphS ellIn 0) ∧
        C1Along (normalGeo Smink sphS ellIn 0) V₂ (normalDom Smink sphS ellIn 0) ∧
        (∀ t ∈ normalDom Smink sphS ellIn 0,
          Smink.gA (normalGeo Smink sphS ellIn 0) V₁ (vel (normalGeo Smink sphS ellIn 0)) t = 0 ∧
          Smink.gA (normalGeo Smink sphS ellIn 0) V₂ (vel (normalGeo Smink sphS ellIn 0)) t = 0) ∧
        V₁ 0 = surfTan (E := E4) sphS 0 (∑ a, c a • uStd a) ∧ V₁ 1 = V₂ 1 ∧ V₂ 2 = 0 ∧
        surfaceIndex Smink sphS ellIn 0 (∑ a, c a • uStd a) V₁ V₂ 1 2 < 0

/-- **Ctl-15** outgoing anti-control: for every surface Jacobi family, `c ≠ 0` and `t > 0`, the
focal combination is never tangential at `t` and the (unbroken) surface index
`I(Σ c_a J_a; 0, t) + χ(w,w) = (1 + t)(c₀² + c₁²) > 0` (no focal zero-index). -/
def CtlOutgoingIndex : Prop :=
  ∀ J : Fin 2 → ℝ → E4, IsSurfaceJacobi Smink sphS ellOut 0 uStd J →
    ∀ c : Fin 2 → ℝ, c ≠ 0 → ∀ t : ℝ, 0 < t →
      (∀ β : ℝ, focalComb J c t ≠ β • vel (E := E4) (normalGeo Smink sphS ellOut 0) t) ∧
      Smink.indexForm (normalGeo Smink sphS ellOut 0) (focalComb J c) 0 t +
          chiForm Smink sphS ellOut 0 (∑ a, c a • uStd a) (∑ a, c a • uStd a) =
        (1 + t) * (c 0 ^ 2 + c 1 ^ 2) ∧
      0 < (1 + t) * (c 0 ^ 2 + c 1 ^ 2)

/-- All SG-34 controls. -/
def SG34Controls : Prop :=
  CtlFocalZeroIndex ∧ CtlFocalIndexNumbers ∧ CtlFocalIndexConsumer ∧ CtlOutgoingIndex

end Control

end SG34Spec

end SingularityLab.Geometry
