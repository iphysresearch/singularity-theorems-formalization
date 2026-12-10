import SingularityLab.Geometry.SG31CtlSpec
import SingularityLab.Geometry.C2CompactBase

/-!
# SG-32 C1 (main line): the initial optical data identification bridge `B₀ = χ`

Written and type-checked **before** any SG-32 main-line proof (C1 commit).  For an arbitrary actual
`C²` space-time `S : LorentzSpacetimeC2 E X` with `finrank E = d + 2` and a **local** spacelike
codimension-two surface with a null normal field, everything is read in the single atlas chart
`c = chartAt E (σ u₀)` (the preferred chart of the base point `p = σ u₀`, which is also the
preferred chart at parameter `0` of the null normal geodesic, so `gA`/`covDA` at `0` use it).

Conventions (frozen SG-19/20 vocabulary): signature `(−,+,…,+)`; `D_tV = V′ + Γ(γ′,V)`;
null frames `(k = γ′, l, e)` with `g(k,l) = −1`; Jacobi equation `D_t²J + R(J,γ′)γ′ = 0`.

Constructions (transparent; no conclusion is stored in them):

* `surfRead σ u₀ = c ∘ σ` (parameter space `Fin d → ℝ`), `gBase = g_c(c p)`,
  `surfTan σ u₀ w = Dσ_c(u₀) w` (tangent vector `∂_wσ`);
* `nullWeingarten = Dℓ(u₀) w + Γ_c(c p)(∂_wσ, ℓ(u₀))` — the null Weingarten vector `∇_wℓ`
  (`ℓ` is the chart-`c` reading of the null normal; `∇_wℓ` may have a component along `ℓ`);
* `nullSecondFF v w = g(ℓ, D²σ_c(u₀)(v,w) + Γ(∂_vσ, ∂_wσ))` — the `ℓ`-component `II_ℓ` of the
  second fundamental form (SG-02 convention);
* `chiForm v w = g(∂_vσ, ∇_wℓ)` — the **null second fundamental form** `χ` (Weingarten form);
  `chiMat σ ℓ u₀ u` its matrix `χ_ab = χ(u_a, u_b)` in a parameter basis `u`, and
  `nullExpansion = tr χ` (for an orthonormal tangent basis this is the null expansion `θ` of the
  surface along `ℓ`; the SG-02/SG-04 convention `θ = −Σ II_ℓ(u_a,u_a)`);
* `normalGeo`, `normalDom`: the frozen SG-22 maximal space-time geodesic `maxGeo (σ u₀) (ℓ u₀) 0`
  (initial point `p`, preferred-chart initial velocity `ℓ(u₀)` at affine parameter `0`) and its
  maximal affine domain.

Premise predicates: `IsNullNormalSurfaceAt` (σ stays in `c.source` near `u₀`; `c ∘ σ` is `C²` at
`u₀`; `ℓ` is `C¹` at `u₀`; spacelike immersion at `u₀`; `ℓ` null and normal on a neighbourhood of
`u₀`; `ℓ(u₀) ≠ 0`), `IsOrthonormalTangent` (an orthonormal basis of the induced metric at `u₀`),
`IsSurfaceJacobi` (Jacobi fields along the maximal null normal geodesic on its whole maximal
domain with surface data `J_a(0) = ∂_{u_a}σ`, `D_tJ_a(0) = ∇_{u_a}ℓ`).

Targets (transparent `Prop`s over an arbitrary actual `S`):

* `WeingartenBridge`: Weingarten relation `χ(v,w) = −II_ℓ(w,v)`, symmetry of `II_ℓ` and of `χ`,
  and `g(ℓ, ∇_wℓ) = 0`.
* `AdaptedNullFrame`: the maximal null normal geodesic starts at `p` with velocity `ℓ(u₀)` and is
  null on its maximal domain; an orthonormal tangent basis exists; every orthonormal tangent basis
  is the screen at `0` of an actual parallel null frame on the **whole maximal domain** whose
  partner `l(0)` is normal to the surface; surface Jacobi fields exist.
* `NullNormalVariation`: on every compact segment `[0,T]` of the maximal domain and for every
  direction `w`, the actual family of null normal geodesics from `σ(u₀ + s w)` with chart-`c`
  initial velocity `ℓ(u₀ + s w)` (each a restriction of its maximal geodesic) has actual variation
  field a Jacobi field along the central geodesic with `J(0) = ∂_wσ`, `D_tJ(0) = ∇_wℓ`; any Jacobi
  field with these data agrees with it there.
* `B0EqChi`: in an adapted parallel null frame, the surface Jacobi fields have
  `A(0) = 1`, `P(0) = χ` (**`B₀ = χ`**), `χᵀ = χ`, optical expansion `θ(A(0),P(0)) = tr χ`,
  `J_a ⊥ γ′` and `D_tJ_a ⊥ γ′` on the whole domain, and `D_tJ_a(0) = Σ_b χ_ba e_b(0) + ω_a γ′(0)`.
* `TrappedNormalDichotomy`: if `tr χ < 0` and `Ric(γ′,γ′) ≥ 0` on `D ∩ [0,∞)`, then either a focal
  point of the frozen SG-31 `IsNullFocalForData` type with `B₀ = χ` (and of the actual surface
  Jacobi fields) at some `t₁ ∈ (0, d/(−θ)]` with `[0,t₁] ⊆ D`, or `D ⊆ (−∞, d/(−θ))` (future
  affine incompleteness of the maximal null normal geodesic).  Consumes the frozen
  `SurfaceDataFocalNull`.
* `SG32MainRoot`: the conjunction.

Controls (actual `C²` Minkowski space-time `Smink` on `E4`, global chart, `d = 2`):
`CtlSphereIn` (ingoing unit round sphere at the north pole: premises, `χ = −1`, `θ = −2`, complete
null normal geodesic `t ↦ (t,0,0,1−t)`, `Ric = 0`), `CtlSphereSharp` (surface Jacobi fields are
`(1−t)∂_aσ`: focal exactly at `t = 1 = d/(−θ)`, none in `(0,1)`), `CtlSphereConsumer` (the general
dichotomy fires on the ingoing sphere and its focal time is forced to be `1`), `CtlSphereOut`
(outgoing sphere: `χ = 1`, `θ = 2`, no focal point for `t > 0`, dichotomy conclusion false),
`CtlNonNormal` (a plane with `ℓ` null-normal only at `u₀`: all pointwise data hold but the
neighbourhood premise fails and `χ` is not symmetric).

Nothing here proves the global causal theory, limit curves, closed trapped surfaces as compact
embedded submanifolds, the three HP triggers to actual incompleteness or the complete `C²`
Hawking–Penrose statement.  Global embeddedness of the surface is not used (the bridge is local in
the surface parameter).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG32Spec

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec
open Minkowski (E4 ev)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-! ### Constructions -/

/-- (Construction) chart reading `c ∘ σ` of the surface in the preferred chart `c` of `σ u₀`. -/
noncomputable def surfRead {d : ℕ} (σ : (Fin d → ℝ) → X) (u₀ : Fin d → ℝ) :
    (Fin d → ℝ) → E :=
  fun u => chartAt E (σ u₀) (σ u)

/-- (Construction) the actual chart metric of `c` at the base point `c(σ u₀)`. -/
noncomputable def gBase (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (u₀ : Fin d → ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  (S.met (σ u₀)).g (chartAt E (σ u₀) (σ u₀))

/-- (Construction) tangent vector `∂_wσ = D(c ∘ σ)(u₀) w`. -/
noncomputable def surfTan {d : ℕ} (σ : (Fin d → ℝ) → X) (u₀ w : Fin d → ℝ) : E :=
  fderiv ℝ (surfRead (E := E) σ u₀) u₀ w

/-- (Construction) **null Weingarten vector** `∇_wℓ = Dℓ(u₀) w + Γ_c(c p)(∂_wσ, ℓ(u₀))`. -/
noncomputable def nullWeingarten (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) : E :=
  fderiv ℝ ℓ u₀ w + (S.met (σ u₀)).Γ (chartAt E (σ u₀) (σ u₀)) (surfTan σ u₀ w) (ℓ u₀)

/-- (Construction) `ℓ`-component of the second fundamental form
`II_ℓ(v,w) = g(ℓ, D²(c∘σ)(u₀)(v,w) + Γ(∂_vσ, ∂_wσ))`. -/
noncomputable def nullSecondFF (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ v w : Fin d → ℝ) : ℝ :=
  gBase S σ u₀ (ℓ u₀) (fderiv ℝ (fderiv ℝ (surfRead (E := E) σ u₀)) u₀ v w +
    (S.met (σ u₀)).Γ (chartAt E (σ u₀) (σ u₀)) (surfTan σ u₀ v) (surfTan σ u₀ w))

/-- (Construction) **null second fundamental form** `χ(v,w) = g(∂_vσ, ∇_wℓ)`. -/
noncomputable def chiForm (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ v w : Fin d → ℝ) : ℝ :=
  gBase S σ u₀ (surfTan σ u₀ v) (nullWeingarten S σ ℓ u₀ w)

/-- (Construction) the matrix `χ_ab = χ(u_a, u_b)` in a parameter basis `u`. -/
noncomputable def chiMat (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) (u : Fin d → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun a b => chiForm S σ ℓ u₀ (u a) (u b)

/-- (Construction) null expansion `θ = tr χ` (in the basis `u`). -/
noncomputable def nullExpansion (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) (u : Fin d → Fin d → ℝ) : ℝ :=
  (chiMat S σ ℓ u₀ u).trace

/-- (Construction) the maximal null normal geodesic: frozen `maxGeo (σ u₀) (ℓ u₀) 0`. -/
noncomputable def normalGeo (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) : ℝ → X :=
  S.maxGeo (σ u₀) (ℓ u₀) 0

/-- (Construction) its maximal affine domain: frozen `maxDom (σ u₀) (ℓ u₀) 0`. -/
noncomputable def normalDom (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) : Set ℝ :=
  S.maxDom (σ u₀) (ℓ u₀) 0

/-! ### Premise predicates -/

/-- **Local spacelike codimension-two surface with a null normal** at `u₀` (all read in the chart
`c = chartAt E (σ u₀)`): `σ` stays in `c.source` near `u₀`; `c ∘ σ` is `C²` at `u₀`; `ℓ` is `C¹`
at `u₀`; spacelike immersion at `u₀`; `ℓ` null and normal to the surface on a neighbourhood of
`u₀`; `ℓ(u₀) ≠ 0`. -/
def IsNullNormalSurfaceAt (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) : Prop :=
  (∀ᶠ u in 𝓝 u₀, σ u ∈ (chartAt E (σ u₀)).source) ∧
  ContDiffAt ℝ 2 (surfRead (E := E) σ u₀) u₀ ∧ ContDiffAt ℝ 1 ℓ u₀ ∧
  (∀ w : Fin d → ℝ, w ≠ 0 → 0 < gBase S σ u₀ (surfTan σ u₀ w) (surfTan σ u₀ w)) ∧
  (∀ᶠ u in 𝓝 u₀, (S.met (σ u₀)).g (surfRead σ u₀ u) (ℓ u) (ℓ u) = 0 ∧
    ∀ w : Fin d → ℝ,
      (S.met (σ u₀)).g (surfRead σ u₀ u) (ℓ u) (fderiv ℝ (surfRead (E := E) σ u₀) u w) = 0) ∧
  ℓ u₀ ≠ 0

/-- `u` is an orthonormal basis of the induced metric at `u₀`. -/
def IsOrthonormalTangent (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (u₀ : Fin d → ℝ) (u : Fin d → Fin d → ℝ) : Prop :=
  ∀ a b, gBase S σ u₀ (surfTan σ u₀ (u a)) (surfTan σ u₀ (u b)) = if a = b then 1 else 0

/-- **Surface Jacobi fields** along the maximal null normal geodesic on its whole maximal domain:
`J_a(0) = ∂_{u_a}σ`, `D_tJ_a(0) = ∇_{u_a}ℓ`. -/
def IsSurfaceJacobi (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) (u : Fin d → Fin d → ℝ) (J : Fin d → ℝ → E) :
    Prop :=
  (∀ a, S.IsJacobiAlong (normalGeo S σ ℓ u₀) (J a) (normalDom S σ ℓ u₀)) ∧
  (∀ a, J a 0 = surfTan σ u₀ (u a)) ∧
  ∀ a, S.covDA (normalGeo S σ ℓ u₀) (J a) 0 = nullWeingarten S σ ℓ u₀ (u a)

/-! ### Targets -/

/-- **G1: Weingarten relation and symmetry** of the null second fundamental form. -/
def WeingartenBridge (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ) (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ →
    (∀ v w, chiForm S σ ℓ u₀ v w = -nullSecondFF S σ ℓ u₀ w v) ∧
    (∀ v w, nullSecondFF S σ ℓ u₀ v w = nullSecondFF S σ ℓ u₀ w v) ∧
    (∀ v w, chiForm S σ ℓ u₀ v w = chiForm S σ ℓ u₀ w v) ∧
    ∀ w, gBase S σ u₀ (ℓ u₀) (nullWeingarten S σ ℓ u₀ w) = 0

/-- **G2: the maximal null normal geodesic and an adapted parallel null frame on its whole
maximal domain.** -/
def AdaptedNullFrame (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 →
  ∀ (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ →
    (0 : ℝ) ∈ normalDom S σ ℓ u₀ ∧ normalGeo S σ ℓ u₀ 0 = σ u₀ ∧
    vel (E := E) (normalGeo S σ ℓ u₀) 0 = ℓ u₀ ∧
    S.IsMaximalSpacetimeGeodesic (normalGeo S σ ℓ u₀) (normalDom S σ ℓ u₀) ∧
    (∀ t ∈ normalDom S σ ℓ u₀,
      S.gA (normalGeo S σ ℓ u₀) (vel (normalGeo S σ ℓ u₀)) (vel (normalGeo S σ ℓ u₀)) t = 0) ∧
    (∃ u, IsOrthonormalTangent S σ u₀ u) ∧
    ∀ u, IsOrthonormalTangent S σ u₀ u →
      (∃ (n : ℝ → E) (e : Fin d → ℝ → E),
        S.IsNullFrameAlong (normalGeo S σ ℓ u₀) n e (normalDom S σ ℓ u₀) ∧
        (∀ a, e a 0 = surfTan σ u₀ (u a)) ∧ ∀ w, gBase S σ u₀ (n 0) (surfTan σ u₀ w) = 0) ∧
      ∃ J, IsSurfaceJacobi S σ ℓ u₀ u J

/-- **G3: the surface Jacobi data are the actual deviation data of the null normal congruence** on
every compact segment `[0,T]` of the maximal domain. -/
def NullNormalVariation (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ) (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ → ∀ T : ℝ, 0 ≤ T → Icc 0 T ⊆ normalDom S σ ℓ u₀ →
    ∀ w : Fin d → ℝ, ∃ (L R δ : ℝ) (F : ℝ → ℝ → X),
      L < 0 ∧ T < R ∧ Ioo L R ⊆ normalDom S σ ℓ u₀ ∧ 0 < δ ∧
      (∀ s ∈ Ioo (-δ) δ, S.IsSpacetimeGeodesic (F s) (Ioo L R) ∧ F s 0 = σ (u₀ + s • w) ∧
        deriv (fun t => chartAt E (σ u₀) (F s t)) 0 = ℓ (u₀ + s • w) ∧
        Ioo L R ⊆ S.maxDom (σ (u₀ + s • w)) (vel (F s) 0) 0 ∧
        EqOn (F s) (S.maxGeo (σ (u₀ + s • w)) (vel (F s) 0) 0) (Ioo L R)) ∧
      (∀ t ∈ Ioo L R, F 0 t = normalGeo S σ ℓ u₀ t) ∧
      S.IsJacobiAlong (normalGeo S σ ℓ u₀) (varField F) (Ioo L R) ∧
      varField (E := E) F 0 = surfTan σ u₀ w ∧
      S.covDA (normalGeo S σ ℓ u₀) (varField F) 0 = nullWeingarten S σ ℓ u₀ w ∧
      ∀ J : ℝ → E, S.IsJacobiAlong (normalGeo S σ ℓ u₀) J (normalDom S σ ℓ u₀) →
        J 0 = surfTan σ u₀ w → S.covDA (normalGeo S σ ℓ u₀) J 0 = nullWeingarten S σ ℓ u₀ w →
        EqOn J (varField F) (Ioo L R)

/-- **G4: `B₀ = χ`** — the initial optical data of the null normal congruence in an adapted
parallel null frame. -/
def B0EqChi (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 →
  ∀ (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) (u : Fin d → Fin d → ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ → IsOrthonormalTangent S σ u₀ u →
    ∀ (n : ℝ → E) (e : Fin d → ℝ → E),
      S.IsNullFrameAlong (normalGeo S σ ℓ u₀) n e (normalDom S σ ℓ u₀) →
      (∀ a, e a 0 = surfTan σ u₀ (u a)) →
    ∀ J : Fin d → ℝ → E, IsSurfaceJacobi S σ ℓ u₀ u J →
      S.jacobiMatA (normalGeo S σ ℓ u₀) e J 0 = 1 ∧
      S.jacobiMatA' (normalGeo S σ ℓ u₀) e J 0 = chiMat S σ ℓ u₀ u ∧
      (chiMat S σ ℓ u₀ u)ᵀ = chiMat S σ ℓ u₀ u ∧
      theta (S.jacobiMatA (normalGeo S σ ℓ u₀) e J 0)
        (S.jacobiMatA' (normalGeo S σ ℓ u₀) e J 0) = nullExpansion S σ ℓ u₀ u ∧
      (∀ a, ∀ t ∈ normalDom S σ ℓ u₀,
        S.gA (normalGeo S σ ℓ u₀) (vel (normalGeo S σ ℓ u₀)) (J a) t = 0 ∧
        S.gA (normalGeo S σ ℓ u₀) (vel (normalGeo S σ ℓ u₀))
          (S.covDA (normalGeo S σ ℓ u₀) (J a)) t = 0) ∧
      ∀ a, S.covDA (normalGeo S σ ℓ u₀) (J a) 0 =
        (∑ b, chiMat S σ ℓ u₀ u b a • e b 0) +
          (-gBase S σ u₀ (n 0) (nullWeingarten S σ ℓ u₀ (u a))) • vel (normalGeo S σ ℓ u₀) 0

/-- **G5: trapped-type dichotomy along the maximal null normal geodesic** (consumes the frozen
SG-31 `SurfaceDataFocalNull` with `B₀ = χ`). -/
def TrappedNormalDichotomy (S : LorentzSpacetimeC2 E X) : Prop :=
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
            ∑ a, c a • J a t₁ = β • vel (normalGeo S σ ℓ u₀) t₁) ∨
        ∀ t ∈ normalDom S σ ℓ u₀, t < (d : ℝ) / -nullExpansion S σ ℓ u₀ u)

/-- **SG-32 main root.** -/
def SG32MainRoot (S : LorentzSpacetimeC2 E X) : Prop :=
  WeingartenBridge S ∧ AdaptedNullFrame S ∧ NullNormalVariation S ∧ B0EqChi S ∧
    TrappedNormalDichotomy S

end General

/-! ### Controls: the actual `C²` Minkowski space-time and round spheres -/

section Control

/-- (Input) the actual `C²` Minkowski space-time on `E4` (single global chart, metric `η`, time
orientation `∂_t`). -/
noncomputable def Smink : LorentzSpacetimeC2 E4 E4 :=
  (LorentzMetric.globalSpacetime Minkowski.minkowski rfl (fun _ => ev 0) continuous_const
    (fun _ => by
      show Minkowski.eta (ev 0) (ev 0) < 0
      rw [Minkowski.eta_ev]
      simp [Minkowski.sgn])).toC2

/-- (Input) unit round sphere `{t = 0, |x| = 1}` near the north pole (graph parametrization). -/
noncomputable def sphS (u : Fin 2 → ℝ) : E4 :=
  ![0, u 0, u 1, Real.sqrt (1 - u 0 ^ 2 - u 1 ^ 2)]

/-- (Input) ingoing null normal `ℓ = ∂_t − x/|x|`. -/
noncomputable def ellIn (u : Fin 2 → ℝ) : E4 :=
  ![1, -u 0, -u 1, -Real.sqrt (1 - u 0 ^ 2 - u 1 ^ 2)]

/-- (Input) outgoing null normal `ℓ = ∂_t + x/|x|`. -/
noncomputable def ellOut (u : Fin 2 → ℝ) : E4 :=
  ![1, u 0, u 1, Real.sqrt (1 - u 0 ^ 2 - u 1 ^ 2)]

/-- (Input) the coordinate plane `{t = 0, z = 0}`. -/
def planeP (u : Fin 2 → ℝ) : E4 := ![0, u 0, u 1, 0]

/-- (Input) a field that is null and normal to `planeP` only at `u = 0`. -/
def ellP (u : Fin 2 → ℝ) : E4 := ![1, 0, u 0, 1]

/-- (Input) the standard parameter basis. -/
def uStd : Fin 2 → Fin 2 → ℝ := fun a => Pi.single a 1

/-- **Ctl-1** ingoing unit sphere: premises, `χ = −1`, `θ = −2`, complete null normal geodesic
`t ↦ (t,0,0,1−t)`, `Ric(γ′,γ′) = 0`. -/
def CtlSphereIn : Prop :=
  IsNullNormalSurfaceAt Smink sphS ellIn 0 ∧ IsOrthonormalTangent Smink sphS 0 uStd ∧
  chiMat Smink sphS ellIn 0 uStd = -1 ∧ nullExpansion Smink sphS ellIn 0 uStd = -2 ∧
  normalDom Smink sphS ellIn 0 = univ ∧
  (∀ t : ℝ, normalGeo Smink sphS ellIn 0 t = ![t, 0, 0, 1 - t]) ∧
  ∀ t : ℝ, Smink.ricA (normalGeo Smink sphS ellIn 0) t = 0

/-- **Ctl-2** sharpness: the surface Jacobi fields are `(1−t) ∂_aσ`; focal exactly at
`t = 1 = d/(−θ)`, no focal point in `(0,1)`. -/
def CtlSphereSharp : Prop :=
  ∀ J : Fin 2 → ℝ → E4, IsSurfaceJacobi Smink sphS ellIn 0 uStd J →
    (∀ a t, J a t = (1 - t) • surfTan sphS 0 (uStd a)) ∧ (∀ a, J a 1 = 0) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ c : Fin 2 → ℝ, c ≠ 0 → ∀ β : ℝ,
      ∑ a, c a • J a t ≠ β • vel (E := E4) (normalGeo Smink sphS ellIn 0) t

/-- **Ctl-3** the general dichotomy applies to the ingoing sphere: all premises hold, the
incompleteness alternative is false, every focal time in `(0, d/(−θ)]` equals `1`, and the frozen
focal notion holds at `t₁ = 1` in an adapted frame. -/
def CtlSphereConsumer : Prop :=
  Module.finrank ℝ E4 = 2 + 1 + 1 ∧ IsNullNormalSurfaceAt Smink sphS ellIn 0 ∧
  IsOrthonormalTangent Smink sphS 0 uStd ∧ nullExpansion Smink sphS ellIn 0 uStd < 0 ∧
  (∀ t ∈ normalDom Smink sphS ellIn 0, 0 ≤ t → 0 ≤ Smink.ricA (normalGeo Smink sphS ellIn 0) t) ∧
  (∃ J, IsSurfaceJacobi Smink sphS ellIn 0 uStd J) ∧
  (2 : ℝ) / -nullExpansion Smink sphS ellIn 0 uStd = 1 ∧
  ¬ (∀ t ∈ normalDom Smink sphS ellIn 0, t < (2 : ℝ) / -nullExpansion Smink sphS ellIn 0 uStd) ∧
  ∀ J : Fin 2 → ℝ → E4, IsSurfaceJacobi Smink sphS ellIn 0 uStd J →
    (∀ t₁ : ℝ, 0 < t₁ → t₁ ≤ (2 : ℝ) / -nullExpansion Smink sphS ellIn 0 uStd →
      (∃ c : Fin 2 → ℝ, c ≠ 0 ∧ ∃ β : ℝ,
        ∑ a, c a • J a t₁ = β • vel (E := E4) (normalGeo Smink sphS ellIn 0) t₁) → t₁ = 1) ∧
    ∃ (n : ℝ → E4) (e : Fin 2 → ℝ → E4),
      Smink.IsNullFrameAlong (normalGeo Smink sphS ellIn 0) n e (normalDom Smink sphS ellIn 0) ∧
      (∀ a, e a 0 = surfTan sphS 0 (uStd a)) ∧
      IsNullFocalForData Smink (normalGeo Smink sphS ellIn 0) (normalDom Smink sphS ellIn 0) e
        (chiMat Smink sphS ellIn 0 uStd) 0 1

/-- **Ctl-4** anti-control, outgoing sphere: `χ = 1`, `θ = 2`, no focal point at any `t > 0`, and
the conclusion of the dichotomy is false (so `θ < 0` cannot be dropped). -/
def CtlSphereOut : Prop :=
  IsNullNormalSurfaceAt Smink sphS ellOut 0 ∧ IsOrthonormalTangent Smink sphS 0 uStd ∧
  chiMat Smink sphS ellOut 0 uStd = 1 ∧ nullExpansion Smink sphS ellOut 0 uStd = 2 ∧
  normalDom Smink sphS ellOut 0 = univ ∧
  (∀ J : Fin 2 → ℝ → E4, IsSurfaceJacobi Smink sphS ellOut 0 uStd J →
    ∀ t : ℝ, 0 < t → ∀ c : Fin 2 → ℝ, c ≠ 0 → ∀ β : ℝ,
      ∑ a, c a • J a t ≠ β • vel (E := E4) (normalGeo Smink sphS ellOut 0) t) ∧
  ∀ J : Fin 2 → ℝ → E4, IsSurfaceJacobi Smink sphS ellOut 0 uStd J →
    ¬ ((∃ t₁ ∈ normalDom Smink sphS ellOut 0, 0 < t₁ ∧
          t₁ ≤ (2 : ℝ) / -nullExpansion Smink sphS ellOut 0 uStd ∧
          ∃ c : Fin 2 → ℝ, c ≠ 0 ∧ ∃ β : ℝ,
            ∑ a, c a • J a t₁ = β • vel (E := E4) (normalGeo Smink sphS ellOut 0) t₁) ∨
        ∀ t ∈ normalDom Smink sphS ellOut 0,
          t < (2 : ℝ) / -nullExpansion Smink sphS ellOut 0 uStd)

/-- **Ctl-5** necessity of the neighbourhood premise: `ellP` is null and normal to the plane at
`u = 0` (all pointwise data of the premise hold there), the neighbourhood premise fails, and `χ` is
not symmetric. -/
def CtlNonNormal : Prop :=
  (∀ᶠ u in 𝓝 (0 : Fin 2 → ℝ), planeP u ∈ (chartAt E4 (planeP 0)).source) ∧
  ContDiffAt ℝ 2 (surfRead (E := E4) planeP 0) 0 ∧ ContDiffAt ℝ 1 ellP 0 ∧
  (∀ w : Fin 2 → ℝ, w ≠ 0 → 0 < gBase Smink planeP 0 (surfTan planeP 0 w) (surfTan planeP 0 w)) ∧
  gBase Smink planeP 0 (ellP 0) (ellP 0) = 0 ∧
  (∀ w : Fin 2 → ℝ, gBase Smink planeP 0 (ellP 0) (surfTan planeP 0 w) = 0) ∧ ellP 0 ≠ 0 ∧
  ¬ IsNullNormalSurfaceAt Smink planeP ellP 0 ∧
  (chiMat Smink planeP ellP 0 uStd)ᵀ ≠ chiMat Smink planeP ellP 0 uStd

/-- All SG-32 main-line controls. -/
def SG32Controls : Prop :=
  CtlSphereIn ∧ CtlSphereSharp ∧ CtlSphereConsumer ∧ CtlSphereOut ∧ CtlNonNormal

end Control

end SG32Spec

end SingularityLab.Geometry
