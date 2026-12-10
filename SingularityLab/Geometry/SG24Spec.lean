import SingularityLab.Geometry.SG23Spec
import SingularityLab.Geometry.C2ConjDefs
import SingularityLab.Geometry.C2SpacetimeBridgeDefs
import SingularityLab.Geometry.AlongFrame

/-!
# SG-24 C1 (general part)
: complete general targets as transparent named propositions

Written and type-checked **before** any SG-24 main proof (contract §8).  Every target is a plain
`Prop` built only from actual inputs/constructions (`LorentzSpacetimeC2`, `gA`, `covDA`, `riemA`,
`vel`, `IsSpacetimeGeodesic`, `IsJacobiAlong`, `IsParallelAlong`, SG-23 `C1Along`, `radialVar`,
`radialSlice`, `indexForm`, `properTimeC2`, `IsFutureTimelikeC1On`, the SG-23 property blocks, and
the SG-24 input definitions of `C2ConjDefs`) and ordinary mathematics.

* `ConjugateBridge` (§3): smooth `LorentzSpacetime.IsConjugateAlong` ↔ the new `C²` predicate of
  the same object `S.toC2`.
* `JacobiParallelC1` (§4.1): every actual Jacobi field and every actual parallel field along an
  actual geodesic is `C1Along` on the whole `I`.
* `JacobiTangentAffine` (§4.2): `g(γ', D_tJ)` is constant and `g(γ', J)` is affine on `I`.
* `ConjugateOrthogonal` (§4.2–4.3): for a conjugate witness `J` on `(t₀, t₁)`: `J`, `D_tJ` are
  orthogonal to `γ'` on all of `I`, `D_tJ(t₁) ≠ 0`, and `α = g(D_tJ(t₁), D_tJ(t₁)) > 0` when
  `γ'(t₁)` is timelike.
* `BrokenJacobiIndex` (§4.4): the explicit broken construction `W = φ P`, `ε = α/(|β|+1)`,
  `V₁ = J + εW`, `V₂ = εW` with `I(J) = 0`, `B(J,W) = −α`, `ΣI = −2εα + ε²β < 0`.
* `TimelikeFreeVariation` (§5): one piece **without** zero endpoints: common `δ`, `C¹`
  future-timelike slices, `L(0) = b − a`, `L₁(0) = 0`, `L₁'(0) = −I(V)`.
* `TimelikeSplice` (§5): two adjacent pieces with matched junction value: common `δ`, strictly
  equal junction and fixed outer endpoints for every finite `s`, `Λ'' (0) = −(I₁ + I₂)`, and a
  negative total index gives an actually longer piecewise comparison.
* `ConjugateLonger` (§5 main root): interior conjugate pair `a ≤ t₀ < t₁ < b` on a unit future
  timelike closed segment ⇒ three actual `C¹` future-timelike radial pieces from `γ a` to `γ b`
  with strictly equal junctions and total proper time `> b − a` (piecewise `C¹` only).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG24Spec

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

section Bridge

variable [Fact (Module.finrank ℝ E = 4)]

/-- **§3 bridge**: the smooth point-point conjugacy is exactly the new `C²` predicate of the same
object `S.toC2`. -/
def ConjugateBridge : Prop :=
  ∀ (S : LorentzSpacetime E X) (γ : ℝ → X) (I : Set ℝ) (a b : ℝ),
    S.IsConjugateAlong γ I a b ↔ S.toC2.IsConjugateAlong γ I a b

end Bridge

/-- **§4.1**: actual Jacobi and parallel fields along an actual geodesic are `C1Along` on `I`. -/
def JacobiParallelC1 : Prop :=
  ∀ (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (J P : ℝ → E),
    S.IsSpacetimeGeodesic γ I →
    (S.IsJacobiAlong γ J I → C1Along γ J I) ∧ (S.IsParallelAlong γ P I → C1Along γ P I)

/-- **§4.2**: along an actual geodesic, `g(γ', D_tJ)` is constant and `g(γ', J)` is affine. -/
def JacobiTangentAffine : Prop :=
  ∀ (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (J : ℝ → E),
    S.IsSpacetimeGeodesic γ I → S.IsJacobiAlong γ J I →
    ∃ c d : ℝ, ∀ t ∈ I, S.gA γ (vel γ) (S.covDA γ J) t = c ∧ S.gA γ (vel γ) J t = c * t + d

/-- **§4.2–4.3**: a conjugate witness is orthogonal to `γ'` (with its covariant derivative) on the
whole `I`, has nonzero end covariant derivative, and `α > 0` at a timelike end velocity. -/
def ConjugateOrthogonal : Prop :=
  ∀ (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (t₀ t₁ : ℝ) (J : ℝ → E),
    S.IsSpacetimeGeodesic γ I → t₀ ∈ I → t₁ ∈ I → t₀ < t₁ →
    S.IsJacobiAlong γ J I → J t₀ = 0 → S.covDA γ J t₀ ≠ 0 → J t₁ = 0 →
    (∀ t ∈ I, S.gA γ (vel γ) J t = 0 ∧ S.gA γ (vel γ) (S.covDA γ J) t = 0) ∧
    S.covDA γ J t₁ ≠ 0 ∧
    (S.gA γ (vel γ) (vel γ) t₁ < 0 → 0 < S.gA γ (S.covDA γ J) (S.covDA γ J) t₁)

/-- **§4.4 broken-Jacobi index**: for a conjugate witness `J` on `(t₀, t₁)`, `t₁ < b`, a timelike
end velocity and the actual parallel field `P` with `P(t₁) = −D_tJ(t₁)`, the explicit corrector
`W = φ P`, `α = g(D_tJ(t₁), D_tJ(t₁))`, `β = I_[t₀,t₁](W) + I_[t₁,b](W)`, `ε = α/(|β|+1)` give
orthogonal `C1Along` pieces `V₁ = J + εW` on `[t₀,t₁]`, `V₂ = εW` on `[t₁,b]` with zero outer
values, equal junction values, `I(J) = 0`, `B(J,W) = −α` and total index `−2εα + ε²β < 0`. -/
def BrokenJacobiIndex : Prop :=
  ∀ (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (t₀ t₁ b : ℝ) (J P : ℝ → E),
    S.IsSpacetimeGeodesic γ I → t₀ ∈ I → b ∈ I → t₀ < t₁ → t₁ < b →
    S.IsJacobiAlong γ J I → J t₀ = 0 → S.covDA γ J t₀ ≠ 0 → J t₁ = 0 →
    S.gA γ (vel γ) (vel γ) t₁ < 0 →
    S.IsParallelAlong γ P I → P t₁ = -S.covDA γ J t₁ →
    0 < S.gA γ (S.covDA γ J) (S.covDA γ J) t₁ ∧
    0 < conjEps (S.gA γ (S.covDA γ J) (S.covDA γ J) t₁)
      (S.indexForm γ (conjCorrector P t₀ t₁ b) t₀ t₁ +
        S.indexForm γ (conjCorrector P t₀ t₁ b) t₁ b) ∧
    C1Along γ J I ∧ C1Along γ P I ∧ C1Along γ (conjCorrector P t₀ t₁ b) I ∧
    (∀ t ∈ I, S.gA γ J (vel γ) t = 0 ∧ S.gA γ (conjCorrector P t₀ t₁ b) (vel γ) t = 0) ∧
    conjCorrector P t₀ t₁ b t₀ = 0 ∧ conjCorrector P t₀ t₁ b b = 0 ∧
    conjCorrector P t₀ t₁ b t₁ = P t₁ ∧
    S.indexForm γ J t₀ t₁ = 0 ∧
    S.indexBilin γ J (conjCorrector P t₀ t₁ b) t₀ t₁ =
      -S.gA γ (S.covDA γ J) (S.covDA γ J) t₁ ∧
    ∀ ε : ℝ,
      S.indexForm γ (fun t => J t + ε • conjCorrector P t₀ t₁ b t) t₀ t₁ +
        S.indexForm γ (fun t => ε • conjCorrector P t₀ t₁ b t) t₁ b =
      -2 * ε * S.gA γ (S.covDA γ J) (S.covDA γ J) t₁ +
        ε ^ 2 * (S.indexForm γ (conjCorrector P t₀ t₁ b) t₀ t₁ +
          S.indexForm γ (conjCorrector P t₀ t₁ b) t₁ b) ∧
      (ε = conjEps (S.gA γ (S.covDA γ J) (S.covDA γ J) t₁)
          (S.indexForm γ (conjCorrector P t₀ t₁ b) t₀ t₁ +
            S.indexForm γ (conjCorrector P t₀ t₁ b) t₁ b) →
        -2 * ε * S.gA γ (S.covDA γ J) (S.covDA γ J) t₁ +
          ε ^ 2 * (S.indexForm γ (conjCorrector P t₀ t₁ b) t₀ t₁ +
            S.indexForm γ (conjCorrector P t₀ t₁ b) t₁ b) < 0)

/-- §5 one piece, endpoints **not** fixed: common `δ`, `C¹` future-timelike slices,
`L(0) = b − a`, `L₁(0) = 0`, `L₁'(0) = −I(V)`. -/
def ProperTimeFreeProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (V : ℝ → E) (a b η : ℝ) :
    Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < η ∧
    (∀ s ∈ Icc (-δ) δ, S.IsFutureTimelikeC1On (S.radialSlice γ V s) a b) ∧
    S.properTimeC2 (S.radialSlice γ V 0) a b = b - a ∧
    ∃ L₁ : ℝ → ℝ,
      (∀ s ∈ Ioo (-δ) δ, HasDerivAt (fun σ => S.properTimeC2 (S.radialSlice γ V σ) a b)
        (L₁ s) s) ∧
      L₁ 0 = 0 ∧ HasDerivAt L₁ (-S.indexForm γ V a b) 0

/-- **§5 single-piece target without zero endpoints**: unit future-timelike `γ` on `[a,b]`,
`V ⊥ γ'` on `[a,b]`, arbitrary end values. -/
def TimelikeFreeVariation : Prop :=
  ∀ (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (V : ℝ → E) (a b : ℝ),
    S.IsSpacetimeGeodesic γ I → a < b → Icc a b ⊆ I → C1Along γ V I →
    (∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = -1) →
    (∀ t ∈ Icc a b, S.IsFutureVecC2 (γ t) (vel γ t)) →
    (∀ t ∈ Icc a b, S.gA γ V (vel γ) t = 0) →
    ∃ η L R : ℝ, 0 < η ∧ L < a ∧ b < R ∧ Ioo L R ⊆ I ∧
      SG23Spec.RadialFamilyProps S γ V η L R ∧ SG23Spec.RadialJacobiProps S γ V η L R ∧
      SG23Spec.EnergyProps S γ V a b η L R ∧ ProperTimeFreeProps S γ V a b η

/-- §5 two adjacent radial pieces `[a,m]`, `[m,b]`: common `δ`, `C¹` future-timelike pieces,
total `Λ(0) = b − a`, `Λ₁(0) = 0`, `Λ₁'(0) = −(I₁ + I₂)`. -/
def SpliceProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (V₁ V₂ : ℝ → E) (a m b δ : ℝ) :
    Prop :=
  0 < δ ∧
  (∀ s ∈ Icc (-δ) δ, S.IsFutureTimelikeC1On (S.radialSlice γ V₁ s) a m ∧
    S.IsFutureTimelikeC1On (S.radialSlice γ V₂ s) m b) ∧
  S.properTimeC2 (S.radialSlice γ V₁ 0) a m + S.properTimeC2 (S.radialSlice γ V₂ 0) m b = b - a ∧
  ∃ Λ₁ : ℝ → ℝ,
    (∀ s ∈ Ioo (-δ) δ, HasDerivAt (fun σ => S.properTimeC2 (S.radialSlice γ V₁ σ) a m +
      S.properTimeC2 (S.radialSlice γ V₂ σ) m b) (Λ₁ s) s) ∧
    Λ₁ 0 = 0 ∧ HasDerivAt Λ₁ (-(S.indexForm γ V₁ a m + S.indexForm γ V₂ m b)) 0

/-- **§5 two-piece splice target**: orthogonal `C1Along` pieces, zero outer values, equal junction
values (no junction derivative matching): strictly fixed outer endpoints and strictly equal
junction for every finite `s`, the common second-order data, and a negative total index gives an
actually longer piecewise comparison. -/
def TimelikeSplice : Prop :=
  ∀ (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (V₁ V₂ : ℝ → E) (a m b : ℝ),
    S.IsSpacetimeGeodesic γ I → a < m → m < b → Icc a b ⊆ I →
    C1Along γ V₁ I → C1Along γ V₂ I →
    (∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = -1) →
    (∀ t ∈ Icc a b, S.IsFutureVecC2 (γ t) (vel γ t)) →
    (∀ t ∈ Icc a m, S.gA γ V₁ (vel γ) t = 0) → (∀ t ∈ Icc m b, S.gA γ V₂ (vel γ) t = 0) →
    V₁ a = 0 → V₁ m = V₂ m → V₂ b = 0 →
    (∀ s : ℝ, S.radialVar γ V₁ s a = γ a ∧ S.radialVar γ V₁ s m = S.radialVar γ V₂ s m ∧
      S.radialVar γ V₂ s b = γ b) ∧
    ∃ δ : ℝ, SpliceProps S γ V₁ V₂ a m b δ ∧
      (S.indexForm γ V₁ a m + S.indexForm γ V₂ m b < 0 → ∃ ε > (0 : ℝ), ∀ s : ℝ, s ≠ 0 →
        |s| < ε →
        S.IsFutureTimelikeC1On (S.radialSlice γ V₁ s) a m ∧
        S.IsFutureTimelikeC1On (S.radialSlice γ V₂ s) m b ∧
        b - a < S.properTimeC2 (S.radialSlice γ V₁ s) a m +
          S.properTimeC2 (S.radialSlice γ V₂ s) m b)

/-- The three-piece output block of the main root (transparent conjunction about actual radial
slices; used verbatim by the plane-wave control). -/
def PiecewiseLongerProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ)
    (a t₀ t₁ b : ℝ) : Prop :=
  ∃ V₀ V₁ V₂ : ℝ → E,
    C1Along γ V₀ I ∧ C1Along γ V₁ I ∧ C1Along γ V₂ I ∧
    (∀ t ∈ Icc a t₀, S.gA γ V₀ (vel γ) t = 0) ∧ (∀ t ∈ Icc t₀ t₁, S.gA γ V₁ (vel γ) t = 0) ∧
    (∀ t ∈ Icc t₁ b, S.gA γ V₂ (vel γ) t = 0) ∧
    V₀ a = 0 ∧ V₀ t₀ = V₁ t₀ ∧ V₁ t₁ = V₂ t₁ ∧ V₂ b = 0 ∧
    S.indexForm γ V₀ a t₀ + S.indexForm γ V₁ t₀ t₁ + S.indexForm γ V₂ t₁ b < 0 ∧
    (∀ s : ℝ, S.radialVar γ V₀ s a = γ a ∧ S.radialVar γ V₀ s t₀ = S.radialVar γ V₁ s t₀ ∧
      S.radialVar γ V₁ s t₁ = S.radialVar γ V₂ s t₁ ∧ S.radialVar γ V₂ s b = γ b) ∧
    (∃ δ > (0 : ℝ), ∃ Λ₁ : ℝ → ℝ,
      (∀ s ∈ Ioo (-δ) δ, HasDerivAt (fun σ => S.properTimeC2 (S.radialSlice γ V₀ σ) a t₀ +
        S.properTimeC2 (S.radialSlice γ V₁ σ) t₀ t₁ + S.properTimeC2 (S.radialSlice γ V₂ σ) t₁ b)
        (Λ₁ s) s) ∧
      S.properTimeC2 (S.radialSlice γ V₀ 0) a t₀ + S.properTimeC2 (S.radialSlice γ V₁ 0) t₀ t₁ +
        S.properTimeC2 (S.radialSlice γ V₂ 0) t₁ b = b - a ∧
      Λ₁ 0 = 0 ∧
      HasDerivAt Λ₁
        (-(S.indexForm γ V₀ a t₀ + S.indexForm γ V₁ t₀ t₁ + S.indexForm γ V₂ t₁ b)) 0) ∧
    ∃ ε > (0 : ℝ), ∀ s : ℝ, s ≠ 0 → |s| < ε →
      S.IsFutureTimelikeC1On (S.radialSlice γ V₀ s) a t₀ ∧
      S.IsFutureTimelikeC1On (S.radialSlice γ V₁ s) t₀ t₁ ∧
      S.IsFutureTimelikeC1On (S.radialSlice γ V₂ s) t₁ b ∧
      b - a < S.properTimeC2 (S.radialSlice γ V₀ s) a t₀ +
        S.properTimeC2 (S.radialSlice γ V₁ s) t₀ t₁ + S.properTimeC2 (S.radialSlice γ V₂ s) t₁ b

/-- **§5 main root**: for any actual `C²` space-time, any actual geodesic, a unit future-timelike
closed segment `[a,b] ⊆ I` and an actual conjugate pair `a ≤ t₀ < t₁ < b` (the first piece may be
degenerate, `a = t₀`), there are three actual radial pieces `σ_k = radialSlice γ V_k s`,
`τ = (a, t₀, t₁, b)`, each `C¹` future timelike, from `γ a` to `γ b`, with strictly equal
junctions and total proper time `> b − a` (piecewise `C¹` only). -/
def ConjugateLonger : Prop :=
  ∀ (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (a b t₀ t₁ : ℝ),
    S.IsSpacetimeGeodesic γ I → Icc a b ⊆ I → a ≤ t₀ → t₁ < b →
    S.IsConjugateAlong γ I t₀ t₁ →
    (∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = -1) →
    (∀ t ∈ Icc a b, S.IsFutureVecC2 (γ t) (vel γ t)) →
    PiecewiseLongerProps S γ I a t₀ t₁ b

end SG24Spec

end SingularityLab.Geometry
