import SingularityLab.Geometry.SG32Spec

/-!
# SG-33 C1: the actual null normal geodesic variation — joint `C¹` export and focal package

Written and type-checked **before** any SG-33 proof (C1 commit).  SG-33 closes only the two
export gaps recorded by the SG-32 semantic review (L1: the joint `C¹` regularity and nullness of
the actual normal-geodesic variation were not exported; L2: that variation was not packaged with
the focal / incompleteness dichotomy).  Everything is about the **same** objects as SG-32: the
surface `σ`, the null normal `ℓ`, the chart `c = chartAt E (σ u₀)`, the frozen SG-22 maximal
geodesic `normalGeo = maxGeo (σ u₀) (ℓ u₀) 0` with maximal domain `normalDom`, and the frozen
SG-32 predicates `IsNullNormalSurfaceAt`, `IsOrthonormalTangent`, `IsSurfaceJacobi`.

Constructions (transparent; no conclusion is stored in them):

* `normalVel σ ℓ u₀ w s = trD c (chartAt E (σ(u₀+sw))) (σ(u₀+sw)) (ℓ(u₀+sw))` — the
  preferred-chart initial velocity whose chart-`c` reading is `ℓ(u₀ + s w)` (actual transition
  derivative);
* `normalVar S σ ℓ u₀ w s = maxGeo (σ(u₀+sw)) (normalVel … s) 0` — **the** actual null normal
  geodesic variation in direction `w`: slice `s` is the frozen maximal geodesic from `σ(u₀ + s w)`
  with chart-`c` initial velocity `ℓ(u₀ + s w)` at affine parameter `0`;
* `normalVarDom S σ ℓ u₀ w s = maxDom (σ(u₀+sw)) (normalVel … s) 0` — its maximal domain.

`NormalVarBox S σ ℓ u₀ w L R δ` (transparent conjunction, used only in conclusions): on the box
`(-δ,δ) × (L,R)` with `L < 0 < R`, `(L,R) ⊆ normalDom`: each slice is maximal on its own maximal
domain, which contains `(L,R)`; starts at `σ(u₀+sw) ∈ c.source` with chart-`c` velocity
`ℓ(u₀+sw)`; is null on its whole maximal domain; in every atlas chart the actual phase reading
`(s,t) ↦ phaseRead e (normalVar …) s t` is jointly `C¹` at every box point mapped into the chart;
the actual variation field `varField (normalVar …)` is a Jacobi field along `normalGeo` on `(L,R)`
with data `J(0) = ∂_wσ`, `D_tJ(0) = ∇_wℓ`, and every Jacobi field on `normalDom` with these data
equals it on `(L,R)`.

Targets (transparent `Prop`s over an arbitrary actual `S : LorentzSpacetimeC2 E X`):

* `NormalVarIdentity` (G6, same object): `normalVel … 0 = ℓ u₀`, the central slice **is**
  `normalGeo` and its maximal domain **is** `normalDom` (literal equalities, every `w`); every
  family with the SG-32 G3 slice data (actual geodesics on `(L,R) ∋ 0` from `σ(u₀+sw) ∈ c.source`
  with chart-`c` velocity `ℓ(u₀+sw)`) coincides with `normalVar` on `(L,R)` and has the same actual
  variation field there; in particular (`IsG3Witness`, literally the body of the frozen SG-32
  `NullNormalVariation`) every frozen G3 witness coincides with `normalVar` for small `|s|`.
* `NormalVarRegular` (G7, closes L1): for every compact `[0,T] ⊆ normalDom` and every direction
  `w` there is a box with `T < R` on which `NormalVarBox` holds.
* `FocalVariationPackage` (G8, closes L2): under the hypotheses of the frozen SG-32
  `TrappedNormalDichotomy` (`tr χ < 0` in an orthonormal basis `u`, `Ric(γ′,γ′) ≥ 0` on
  `normalDom ∩ [0,∞)`), there is an adapted parallel null frame on the whole `normalDom` such that
  either the SG-32 focal branch holds at some `t₁ ∈ (0, d/(−θ)]` with `[0,t₁] ⊆ normalDom`, the
  frozen `IsNullFocalForData` for that frame and `B₀ = χ`, a combination `c ≠ 0` with
  `Σ c_a J_a(t₁) = β γ′(t₁)`, **and** the very variation `normalVar … (Σ c_a u_a)` (direction with
  `∂_wσ ≠ 0`) satisfies `NormalVarBox` on a box with `t₁ < R`, its variation field equals
  `Σ c_a J_a` on `(L,R)` and equals `β γ′(t₁)` at `t₁`; or `normalDom ⊆ (−∞, d/(−θ))`
  (incompleteness in the **positive affine parameter along `ℓ`**; no time orientation is used)
  and the central slice of every `normalVar … w` is `normalGeo` on `normalDom`.
* `SG33MainRoot`: the conjunction.

Controls (actual `C²` Minkowski `Smink`, unit sphere `sphS`, `d = 2`): `CtlVarSphereIn` (explicit
ingoing variation `σ(sw) + t ℓ(sw)`, maximal domains `univ`, all slices meet at `(1,0,0,0)` at
`t = 1`, central slice = `normalGeo`, joint `C¹` of the chart phase reading computed directly),
`CtlVarFieldIn` (variation field `(1−t) ∂_wσ`), `CtlPackageConsumer` (the general package fires on
the ingoing sphere through `FocalVariationPackage`: focal time `1`, packaged variation field `0` at
`t₁ = 1`), `CtlMismatchVar` (anti-control: a fresh geodesic variation `transVar` with the same
central null geodesic and the same initial points but non-normal initial velocities has
`D_tJ(0) = 0 ≠ ∇_wℓ`, variation field `∂_wσ`, is not focal at `t = 1` and differs from
`normalVar` there), `CtlEndpointIn` (endpoint/domain: tangency of the actual variation field
happens exactly at `t = 1 = d/(−θ)`, the closed right end, and `1 ∈ normalDom`),
`CtlVarSphereOut` (outgoing anti-control: `(1+t) ∂_wσ`, never tangential for `t ≥ 0`).

Not claimed here: any time orientation of `ℓ` (no "future" statement), closed trapped surfaces as
compact embedded submanifolds, independence of `θ` from the orthonormal basis, global causal
theory, limit curves, the three HP triggers or the complete `C²` Hawking–Penrose theorem
(P-03 OPEN; P-07+ OPEN_WITH_CONTROLS).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG33Spec

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec SG32Spec
open Minkowski (E4 ev)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-! ### Constructions -/

/-- (Construction) the preferred-chart initial velocity at `σ(u₀ + s w)` whose chart-`c` reading
(`c = chartAt E (σ u₀)`) is `ℓ(u₀ + s w)`: the actual transition derivative. -/
noncomputable def normalVel {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ w : Fin d → ℝ) (s : ℝ) : E :=
  trD (chartAt E (σ u₀)) (chartAt E (σ (u₀ + s • w))) (σ (u₀ + s • w)) (ℓ (u₀ + s • w))

/-- (Construction) **the actual null normal geodesic variation** in direction `w`: slice `s` is
the frozen maximal geodesic `maxGeo (σ(u₀ + s w)) (normalVel … s) 0`. -/
noncomputable def normalVar (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) : ℝ → ℝ → X :=
  fun s => S.maxGeo (σ (u₀ + s • w)) (normalVel σ ℓ u₀ w s) 0

/-- (Construction) the maximal domain of slice `s`: `maxDom (σ(u₀ + s w)) (normalVel … s) 0`. -/
noncomputable def normalVarDom (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (s : ℝ) : Set ℝ :=
  S.maxDom (σ (u₀ + s • w)) (normalVel σ ℓ u₀ w s) 0

/-! ### Conclusion predicates (transparent; used only in conclusions) -/

/-- **The actual variation on the box** `(-δ,δ) × (L,R)`. -/
def NormalVarBox (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (L R δ : ℝ) : Prop :=
  L < 0 ∧ 0 < R ∧ Ioo L R ⊆ normalDom S σ ℓ u₀ ∧ 0 < δ ∧
  (∀ s ∈ Ioo (-δ) δ,
    Ioo L R ⊆ normalVarDom S σ ℓ u₀ w s ∧
    S.IsMaximalSpacetimeGeodesic (normalVar S σ ℓ u₀ w s) (normalVarDom S σ ℓ u₀ w s) ∧
    normalVar S σ ℓ u₀ w s 0 = σ (u₀ + s • w) ∧
    σ (u₀ + s • w) ∈ (chartAt E (σ u₀)).source ∧
    deriv (fun t => chartAt E (σ u₀) (normalVar S σ ℓ u₀ w s t)) 0 = ℓ (u₀ + s • w) ∧
    ∀ t ∈ normalVarDom S σ ℓ u₀ w s,
      S.gA (normalVar S σ ℓ u₀ w s) (vel (normalVar S σ ℓ u₀ w s))
        (vel (normalVar S σ ℓ u₀ w s)) t = 0) ∧
  (∀ (e : OpenPartialHomeomorph X E), e ∈ atlas E X →
    ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Ioo L R, normalVar S σ ℓ u₀ w s t ∈ e.source →
      ContDiffAt ℝ 1 (fun q : ℝ × ℝ => phaseRead e (normalVar S σ ℓ u₀ w) q.1 q.2) (s, t)) ∧
  S.IsJacobiAlong (normalGeo S σ ℓ u₀) (varField (normalVar S σ ℓ u₀ w)) (Ioo L R) ∧
  varField (E := E) (normalVar S σ ℓ u₀ w) 0 = surfTan σ u₀ w ∧
  S.covDA (normalGeo S σ ℓ u₀) (varField (normalVar S σ ℓ u₀ w)) 0 =
    nullWeingarten S σ ℓ u₀ w ∧
  ∀ J : ℝ → E, S.IsJacobiAlong (normalGeo S σ ℓ u₀) J (normalDom S σ ℓ u₀) →
    J 0 = surfTan σ u₀ w → S.covDA (normalGeo S σ ℓ u₀) J 0 = nullWeingarten S σ ℓ u₀ w →
    EqOn J (varField (normalVar S σ ℓ u₀ w)) (Ioo L R)

/-- The body of the frozen SG-32 `NullNormalVariation` (G3) for one witness `(L,R,δ,F)`
(literal copy; the binding file checks `NullNormalVariation S ↔ … ∃ L R δ F, IsG3Witness …` by
`Iff.rfl`). -/
def IsG3Witness (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) (T : ℝ) (w : Fin d → ℝ) (L R δ : ℝ)
    (F : ℝ → ℝ → X) : Prop :=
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

/-! ### Targets -/

/-- **G6: same-object identity** of the actual variation: central slice and maximal domain are
literally `normalGeo`/`normalDom`; any family with the G3 slice data coincides with `normalVar`;
every frozen SG-32 G3 witness coincides with `normalVar` for small `|s|`. -/
def NormalVarIdentity (S : LorentzSpacetimeC2 E X) : Prop :=
  (∀ (d : ℕ) (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ),
    normalVel σ ℓ u₀ w 0 = ℓ u₀ ∧ normalVar S σ ℓ u₀ w 0 = normalGeo S σ ℓ u₀ ∧
      normalVarDom S σ ℓ u₀ w 0 = normalDom S σ ℓ u₀) ∧
  (∀ (d : ℕ) (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (L R δ : ℝ)
      (F : ℝ → ℝ → X), (0 : ℝ) ∈ Ioo L R → 0 < δ →
    (∀ s ∈ Ioo (-δ) δ, σ (u₀ + s • w) ∈ (chartAt E (σ u₀)).source ∧
      S.IsSpacetimeGeodesic (F s) (Ioo L R) ∧ F s 0 = σ (u₀ + s • w) ∧
      deriv (fun t => chartAt E (σ u₀) (F s t)) 0 = ℓ (u₀ + s • w)) →
    (∀ s ∈ Ioo (-δ) δ, Ioo L R ⊆ normalVarDom S σ ℓ u₀ w s ∧
      EqOn (F s) (normalVar S σ ℓ u₀ w s) (Ioo L R)) ∧
    ∀ t ∈ Ioo L R, varField (E := E) F t = varField (normalVar S σ ℓ u₀ w) t) ∧
  ∀ (d : ℕ) (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ →
    ∀ (T : ℝ) (w : Fin d → ℝ) (L R δ : ℝ) (F : ℝ → ℝ → X), 0 ≤ T →
      IsG3Witness S σ ℓ u₀ T w L R δ F →
      ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧
        (∀ s ∈ Ioo (-δ') δ', Ioo L R ⊆ normalVarDom S σ ℓ u₀ w s ∧
          EqOn (F s) (normalVar S σ ℓ u₀ w s) (Ioo L R)) ∧
        ∀ t ∈ Ioo L R, varField (E := E) F t = varField (normalVar S σ ℓ u₀ w) t

/-- **G7 (closes SG-32 L1): joint `C¹` regularity, nullness and Jacobi data of the actual
variation** on a box over every compact segment `[0,T]` of the maximal domain. -/
def NormalVarRegular (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ) (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ → ∀ T : ℝ, 0 ≤ T → Icc 0 T ⊆ normalDom S σ ℓ u₀ →
    ∀ w : Fin d → ℝ, ∃ L R δ : ℝ, T < R ∧ NormalVarBox S σ ℓ u₀ w L R δ

/-- **G8 (closes SG-32 L2): the focal / positive-affine-parameter incompleteness dichotomy packaged
with the very variation** `normalVar … (Σ c_a u_a)`. -/
def FocalVariationPackage (S : LorentzSpacetimeC2 E X) : Prop :=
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
            ∑ a, c a • J a t₁ = β • vel (normalGeo S σ ℓ u₀) t₁ ∧
            surfTan (E := E) σ u₀ (∑ a, c a • u a) ≠ 0 ∧
            ∃ L R δ : ℝ, t₁ < R ∧ NormalVarBox S σ ℓ u₀ (∑ a, c a • u a) L R δ ∧
              (∀ t ∈ Ioo L R,
                varField (E := E) (normalVar S σ ℓ u₀ (∑ a, c a • u a)) t = ∑ a, c a • J a t) ∧
              varField (E := E) (normalVar S σ ℓ u₀ (∑ a, c a • u a)) t₁ =
                β • vel (normalGeo S σ ℓ u₀) t₁) ∨
        ((∀ t ∈ normalDom S σ ℓ u₀, t < (d : ℝ) / -nullExpansion S σ ℓ u₀ u) ∧
          ∀ w : Fin d → ℝ, normalVar S σ ℓ u₀ w 0 = normalGeo S σ ℓ u₀ ∧
            normalVarDom S σ ℓ u₀ w 0 = normalDom S σ ℓ u₀))

/-- **SG-33 main root.** -/
def SG33MainRoot (S : LorentzSpacetimeC2 E X) : Prop :=
  NormalVarIdentity S ∧ NormalVarRegular S ∧ FocalVariationPackage S

end General

/-! ### Controls: the actual `C²` Minkowski space-time and the unit sphere (`d = 2`) -/

section Control

/-- (Input) anti-control family: a **fresh** geodesic variation with the same initial points
`σ(sw)` and the same central null geodesic, but the constant (non-normal for `s ≠ 0`) initial
velocity `ℓ(0)`. -/
noncomputable def transVar (w : Fin 2 → ℝ) (s t : ℝ) : E4 := sphS (s • w) + t • ellIn 0

/-- **Ctl-6** the ingoing variation explicitly: straight lines `σ(sw) + t ℓ(sw)`, maximal domains
`univ`, all slices meet at `(1,0,0,0)` at `t = 1`, the central slice is `normalGeo`, and the chart
phase reading is jointly `C¹` near `(0,t)` (direct computation). -/
def CtlVarSphereIn : Prop :=
  (∀ (w : Fin 2 → ℝ) (s t : ℝ),
    normalVar Smink sphS ellIn 0 w s t = sphS (s • w) + t • ellIn (s • w)) ∧
  (∀ (w : Fin 2 → ℝ) (s : ℝ), normalVarDom Smink sphS ellIn 0 w s = univ) ∧
  (∀ (w : Fin 2 → ℝ) (s : ℝ), normalVar Smink sphS ellIn 0 w s 1 = ![1, 0, 0, 0]) ∧
  (∀ w : Fin 2 → ℝ, normalVar Smink sphS ellIn 0 w 0 = normalGeo Smink sphS ellIn 0) ∧
  ∀ (w : Fin 2 → ℝ) (t : ℝ), ContDiffAt ℝ 1
    (fun q : ℝ × ℝ => phaseRead (chartAt E4 (sphS 0)) (normalVar Smink sphS ellIn 0 w) q.1 q.2)
    (0, t)

/-- **Ctl-7** the actual variation field of the ingoing variation is `(1 − t) ∂_wσ`. -/
def CtlVarFieldIn : Prop :=
  ∀ (w : Fin 2 → ℝ) (t : ℝ),
    varField (E := E4) (normalVar Smink sphS ellIn 0 w) t = (1 - t) • surfTan (E := E4) sphS 0 w

/-- **Ctl-8** the general package fires on the ingoing sphere (proof must go through
`FocalVariationPackage`): premises hold; for every surface Jacobi family there are an adapted frame,
the frozen focal notion at `t₁ = 1`, a combination `c ≠ 0` and a box with `1 < R` on which the
packaged variation `normalVar … (Σ c_a u_a)` satisfies `NormalVarBox`, its variation field is
`Σ c_a J_a` on the box and vanishes at `t₁ = 1`. -/
def CtlPackageConsumer : Prop :=
  Module.finrank ℝ E4 = 2 + 1 + 1 ∧ IsNullNormalSurfaceAt Smink sphS ellIn 0 ∧
  IsOrthonormalTangent Smink sphS 0 uStd ∧ nullExpansion Smink sphS ellIn 0 uStd < 0 ∧
  (∀ t ∈ normalDom Smink sphS ellIn 0, 0 ≤ t → 0 ≤ Smink.ricA (normalGeo Smink sphS ellIn 0) t) ∧
  (∃ J, IsSurfaceJacobi Smink sphS ellIn 0 uStd J) ∧
  ∀ J : Fin 2 → ℝ → E4, IsSurfaceJacobi Smink sphS ellIn 0 uStd J →
    ∃ (n : ℝ → E4) (e : Fin 2 → ℝ → E4),
      Smink.IsNullFrameAlong (normalGeo Smink sphS ellIn 0) n e (normalDom Smink sphS ellIn 0) ∧
      (∀ a, e a 0 = surfTan sphS 0 (uStd a)) ∧
      IsNullFocalForData Smink (normalGeo Smink sphS ellIn 0) (normalDom Smink sphS ellIn 0) e
        (chiMat Smink sphS ellIn 0 uStd) 0 1 ∧
      ∃ c : Fin 2 → ℝ, c ≠ 0 ∧ ∃ L R δ : ℝ, 1 < R ∧
        NormalVarBox Smink sphS ellIn 0 (∑ a, c a • uStd a) L R δ ∧
        (∀ t ∈ Ioo L R, varField (E := E4) (normalVar Smink sphS ellIn 0 (∑ a, c a • uStd a)) t =
          ∑ a, c a • J a t) ∧
        varField (E := E4) (normalVar Smink sphS ellIn 0 (∑ a, c a • uStd a)) 1 = 0

/-- **Ctl-9** anti-control (fresh variation in place of the constructed one): `transVar w` is a
family of actual null geodesics with the same initial points and the same central slice, but
`D_tJ(0) = 0 ≠ ∇_wℓ = −∂_wσ`, its variation field is `∂_wσ` (never zero for `w ≠ 0`, in
particular not at `t = 1`, where that of `normalVar` vanishes), and it differs from `normalVar`
at `t = 1` for every `s ≠ 0`. -/
def CtlMismatchVar : Prop :=
  ∀ w : Fin 2 → ℝ,
    (∀ s : ℝ, Smink.IsSpacetimeGeodesic (transVar w s) univ ∧ transVar w s 0 = sphS (0 + s • w) ∧
      ∀ t, Smink.gA (transVar w s) (vel (transVar w s)) (vel (transVar w s)) t = 0) ∧
    transVar w 0 = normalGeo Smink sphS ellIn 0 ∧
    (∀ t, varField (E := E4) (transVar w) t = surfTan (E := E4) sphS 0 w) ∧
    Smink.covDA (normalGeo Smink sphS ellIn 0) (varField (transVar w)) 0 = 0 ∧
    nullWeingarten Smink sphS ellIn 0 w = -surfTan (E := E4) sphS 0 w ∧
    (w ≠ 0 → varField (E := E4) (transVar w) 1 ≠ 0 ∧
      varField (E := E4) (normalVar Smink sphS ellIn 0 w) 1 = 0 ∧
      ∀ s : ℝ, s ≠ 0 → transVar w s 1 ≠ normalVar Smink sphS ellIn 0 w s 1)

/-- **Ctl-10** endpoint/domain: `d/(−θ) = 1 ∈ normalDom`, and for `w ≠ 0` the actual variation
field of `normalVar … w` is tangential exactly at `t = 1` (the closed right end of `(0, d/(−θ)]`). -/
def CtlEndpointIn : Prop :=
  (2 : ℝ) / -nullExpansion Smink sphS ellIn 0 uStd = 1 ∧ (1 : ℝ) ∈ normalDom Smink sphS ellIn 0 ∧
  ∀ w : Fin 2 → ℝ, w ≠ 0 → ∀ t : ℝ,
    ((∃ β : ℝ, varField (E := E4) (normalVar Smink sphS ellIn 0 w) t =
      β • vel (E := E4) (normalGeo Smink sphS ellIn 0) t) ↔ t = 1)

/-- **Ctl-11** outgoing anti-control: explicit variation `σ(sw) + t ℓ_out(sw)`, variation field
`(1 + t) ∂_wσ`, never tangential for `t ≥ 0` and `w ≠ 0`. -/
def CtlVarSphereOut : Prop :=
  (∀ (w : Fin 2 → ℝ) (s t : ℝ),
    normalVar Smink sphS ellOut 0 w s t = sphS (s • w) + t • ellOut (s • w)) ∧
  (∀ (w : Fin 2 → ℝ) (t : ℝ),
    varField (E := E4) (normalVar Smink sphS ellOut 0 w) t = (1 + t) • surfTan (E := E4) sphS 0 w) ∧
  ∀ w : Fin 2 → ℝ, w ≠ 0 → ∀ t : ℝ, 0 ≤ t → ∀ β : ℝ,
    varField (E := E4) (normalVar Smink sphS ellOut 0 w) t ≠
      β • vel (E := E4) (normalGeo Smink sphS ellOut 0) t

/-- All SG-33 controls. -/
def SG33Controls : Prop :=
  CtlVarSphereIn ∧ CtlVarFieldIn ∧ CtlPackageConsumer ∧ CtlMismatchVar ∧ CtlEndpointIn ∧
    CtlVarSphereOut

end Control

end SG33Spec

end SingularityLab.Geometry
