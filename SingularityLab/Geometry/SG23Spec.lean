import SingularityLab.Geometry.C2RadialDefs

/-!
# SG-23 C1 (general part): the complete general targets as transparent named propositions

Written and type-checked **before** any SG-23 main proof (contract §8).  Every target is a plain
`Prop` built only from actual inputs/constructions (`LorentzSpacetimeC2`, chart metrics, `Γ`,
`riem`, `trD`, `rep`, `vel`, `gA`, `covDA`, `riemA`, `IsSpacetimeGeodesic`, `IsJacobiAlong`,
SG-21 `IsC1PhaseFlow`/`phaseRead`/`phaseCurve`, SG-22 `maxGeo`/`maxDom`/`famC`/`LocRep`, and the
SG-23 input definitions of `C2RadialDefs`) and ordinary mathematics.

The common width `η` and the common open interval `J = Ioo L R ⊇ [a,b]` are always **asserted**
(`∃ η L R`), never inputs.  The property blocks are transparent conjunctions about the one actual
radial family `radialVar γ V` (which is a construction from the initial data only):

* `RadialFamilyProps` (§3 items 1–3): geodesic `s`-curves on the common width with the right
  initial data, joint continuity, joint `C¹` position/`s`-velocity readings in every atlas chart,
  actual `C¹` `t`-slices, identification with every chart's actual phase flow composed with the
  `C¹` initial phase near `s = 0`, and SG-22 local flow representation on the whole common box.
* `RadialJacobiProps` (§3 items 4–5): `U = ∂ₜF` is an actual Jacobi field along each `α_t` with
  `U(0) = γ'`, `D_sU(0) = D_tV`; the chart readings of `U`, `D_sU` are the actual `t`-derivative
  of the same family's chart phase reading; joint continuity of the `U`, `D_sU`, `W` readings.
* `EnergyProps` (§4): actual `s`-derivatives of `e` and of `e_s`, their `s = 0` values, joint
  continuity of `e`, `e_s`, `e_ss`, integrability, and the legal integral derivatives
  `E' = E₁` (`E₁` explicit), `E₁(0) = [g(V,γ')]_a^b`, `E₁'(0) = I(V)`, unnormalized `2E₁`, `2I`.
* `ProperTimeProps` (§5): common `δ`, `C¹` future-timelike slices with strictly fixed endpoints,
  `L(0) = b − a`, `L' = L₁`, `L₁(0) = 0`, `L₁'(0) = −I(V)`.

Targets: `RadialSecondVariation` (§3–§4, any `LorentzSpacetimeC2`, any geodesic, any `a < b`,
`[a,b] ⊆ I`, any `C1Along` field; fixed endpoints `V a = V b = 0` give strict finite-`s` endpoint
equality and `E₁(0) = 0`), `TimelikeSecondVariation` (§5, unit future-timelike `γ`, `V ⊥ γ'`,
`V a = V b = 0`; negative index gives actually longer `C¹` future-timelike fixed-endpoint slices).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG23Spec

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- §3 items 1–3: the actual radial family on the common box `(−η,η) × (L,R)`. -/
def RadialFamilyProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (V : ℝ → E) (η L R : ℝ) :
    Prop :=
  (∀ t ∈ Ioo L R, Ioo (-η) η ⊆ S.radialDom γ V t ∧
    S.IsSpacetimeGeodesic (S.radialCurve γ V t) (S.radialDom γ V t) ∧
    S.IsSpacetimeGeodesic (S.radialCurve γ V t) (Ioo (-η) η) ∧
    S.radialVar γ V 0 t = γ t ∧ vel (E := E) (S.radialCurve γ V t) 0 = V t) ∧
  ContinuousOn (fun p : ℝ × ℝ => S.radialVar γ V p.1 p.2) (Ioo (-η) η ×ˢ Ioo L R) ∧
  (∀ (e : OpenPartialHomeomorph X E), e ∈ atlas E X → ∀ p ∈ Ioo (-η) η ×ˢ Ioo L R,
    S.radialVar γ V p.1 p.2 ∈ e.source →
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ => phaseRead e (S.radialCurve γ V) q.2 q.1) p) ∧
  (∀ s ∈ Ioo (-η) η, ∀ t ∈ Ioo L R, ContinuousAt (S.radialSlice γ V s) t ∧
    ContDiffAt ℝ 1 (fun r => chartAt E (S.radialVar γ V s t) (S.radialVar γ V s r)) t) ∧
  (∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), ∀ t₁ ∈ Ioo L R, γ t₁ ∈ e.source →
    ContDiffAt ℝ 1 (radialZeta e γ V) t₁ ∧
    ∃ (ε ρ : ℝ) (W : Set (E × E)) (Φ : ℝ × (E × E) → E × E),
      (S.metric e he).IsC1PhaseFlow 0 ε W Φ ∧ 0 < ρ ∧
      ∀ t ∈ Ioo (t₁ - ρ) (t₁ + ρ), γ t ∈ e.source ∧ radialZeta e γ V t ∈ W ∧
        ∀ s ∈ Ioo (-ε) ε, S.radialVar γ V s t = phaseCurve e Φ (radialZeta e γ V t) s) ∧
  (∀ s ∈ Ioo (-η) η, ∀ t ∈ Ioo L R, ∃ e : OpenPartialHomeomorph X E, e ∈ atlas E X ∧
    γ t ∈ e.source ∧ S.LocRep e 0 s (radialZeta e γ V t) ∧
    ∀ t' : ℝ, γ t' ∈ e.source → S.famC e 0 (radialZeta e γ V t') = S.radialCurve γ V t')

/-- §3 items 4–5: `U = ∂ₜF` is an actual Jacobi field along every `α_t`, with the actual flow
readings and joint continuity. -/
def RadialJacobiProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (V : ℝ → E) (η L R : ℝ) :
    Prop :=
  (∀ t ∈ Ioo L R, S.IsJacobiAlong (S.radialCurve γ V t) (S.radialU γ V t) (Ioo (-η) η)) ∧
  (∀ t ∈ Ioo L R, S.radialU γ V t 0 = vel γ t ∧ S.radialP γ V t 0 = S.covDA γ V t) ∧
  (∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), ∀ s ∈ Ioo (-η) η, ∀ t ∈ Ioo L R,
    S.radialVar γ V s t ∈ e.source →
    HasDerivAt (fun t' => phaseRead e (S.radialCurve γ V) t' s)
      (rep e (S.radialCurve γ V t) (S.radialU γ V t) s,
        rep e (S.radialCurve γ V t) (S.radialP γ V t) s -
          (S.metric e he).Γ (phaseRead e (S.radialCurve γ V) t s).1
            (phaseRead e (S.radialCurve γ V) t s).2
            (rep e (S.radialCurve γ V t) (S.radialU γ V t) s)) t) ∧
  (∀ (e : OpenPartialHomeomorph X E), e ∈ atlas E X → ∀ p ∈ Ioo (-η) η ×ˢ Ioo L R,
    S.radialVar γ V p.1 p.2 ∈ e.source →
    ContinuousAt (fun q : ℝ × ℝ => rep e (S.radialCurve γ V q.2) (S.radialU γ V q.2) q.1) p ∧
    ContinuousAt (fun q : ℝ × ℝ => rep e (S.radialCurve γ V q.2) (S.radialP γ V q.2) q.1) p ∧
    ContinuousAt (fun q : ℝ × ℝ => rep e (S.radialCurve γ V q.2) (S.radialW γ V q.2) q.1) p)

/-- `e_s / 2 = g(P, U)` along `α_t` at `s`. -/
noncomputable def gPU (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (V : ℝ → E) (s t : ℝ) : ℝ :=
  S.gA (S.radialCurve γ V t) (S.radialP γ V t) (S.radialU γ V t) s

/-- `e_ss / 2 = g(P, P) − g(R(U,W)W, U)` along `α_t` at `s`. -/
noncomputable def gSecond (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (V : ℝ → E) (s t : ℝ) : ℝ :=
  S.gA (S.radialCurve γ V t) (S.radialP γ V t) (S.radialP γ V t) s -
    S.gA (S.radialCurve γ V t)
      (S.riemA (S.radialCurve γ V t) (S.radialU γ V t) (S.radialW γ V t) (S.radialW γ V t))
      (S.radialU γ V t) s

/-- §4: the actual `s`-direction energy bridge (only `s` derivatives, legal integral
derivatives). -/
def EnergyProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (V : ℝ → E) (a b η L R : ℝ) :
    Prop :=
  (∀ t ∈ Ioo L R, ∀ s ∈ Ioo (-η) η,
    HasDerivAt (fun σ => S.energyDensity γ V σ t) (2 * gPU S γ V s t) s ∧
    HasDerivAt (fun σ => 2 * gPU S γ V σ t) (2 * gSecond S γ V s t) s) ∧
  (∀ t ∈ Ioo L R, S.energyDensity γ V 0 t = S.gA γ (vel γ) (vel γ) t ∧
    2 * gPU S γ V 0 t = 2 * S.gA γ (S.covDA γ V) (vel γ) t ∧
    2 * gSecond S γ V 0 t = 2 * S.indexDensity γ V t) ∧
  ContinuousOn (fun p : ℝ × ℝ => S.energyDensity γ V p.1 p.2) (Ioo (-η) η ×ˢ Ioo L R) ∧
  ContinuousOn (fun p : ℝ × ℝ => 2 * gPU S γ V p.1 p.2) (Ioo (-η) η ×ˢ Ioo L R) ∧
  ContinuousOn (fun p : ℝ × ℝ => 2 * gSecond S γ V p.1 p.2) (Ioo (-η) η ×ˢ Ioo L R) ∧
  IntervalIntegrable (S.indexDensity γ V) volume a b ∧
  (∀ s ∈ Ioo (-η) η, IntervalIntegrable (fun t => S.energyDensity γ V s t) volume a b) ∧
  ∃ δ : ℝ, 0 < δ ∧ δ < η ∧
    (∀ s ∈ Ioo (-δ) δ, HasDerivAt (fun σ => S.curveEnergyC2 (S.radialSlice γ V σ) a b)
      (∫ t in a..b, gPU S γ V s t) s) ∧
    (∫ t in a..b, gPU S γ V 0 t) = S.gA γ V (vel γ) b - S.gA γ V (vel γ) a ∧
    HasDerivAt (fun σ => ∫ t in a..b, gPU S γ V σ t) (S.indexForm γ V a b) 0 ∧
    (∀ s ∈ Ioo (-δ) δ, HasDerivAt (fun σ => ∫ t in a..b, S.energyDensity γ V σ t)
      (2 * ∫ t in a..b, gPU S γ V s t) s) ∧
    HasDerivAt (fun σ => 2 * ∫ t in a..b, gPU S γ V σ t) (2 * S.indexForm γ V a b) 0

/-- §5: proper time of the same family (common `δ`, `C¹` future-timelike fixed-endpoint slices,
`L(0) = b − a`, `L₁(0) = 0`, `L₁'(0) = −I(V)`). -/
def ProperTimeProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (V : ℝ → E) (a b η : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < η ∧
    (∀ s ∈ Icc (-δ) δ, S.IsFutureTimelikeC1On (S.radialSlice γ V s) a b ∧
      S.radialVar γ V s a = γ a ∧ S.radialVar γ V s b = γ b) ∧
    S.properTimeC2 (S.radialSlice γ V 0) a b = b - a ∧
    ∃ L₁ : ℝ → ℝ,
      (∀ s ∈ Ioo (-δ) δ, HasDerivAt (fun σ => S.properTimeC2 (S.radialSlice γ V σ) a b)
        (L₁ s) s) ∧
      L₁ 0 = 0 ∧ HasDerivAt L₁ (-S.indexForm γ V a b) 0

/-- **§3–§4 target**: the actual radial family, actual `U`-Jacobi field, strict finite-`s`
endpoints for `V a = V b = 0`, and the actual second energy variation `E'' = I`, for any actual
`C²` space-time, any geodesic, any `a < b` with `[a,b] ⊆ I` and any `C¹` field along `γ`. -/
def RadialSecondVariation : Prop :=
  ∀ (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (V : ℝ → E) (a b : ℝ),
    S.IsSpacetimeGeodesic γ I → a < b → Icc a b ⊆ I → C1Along γ V I →
    ∃ η L R : ℝ, 0 < η ∧ L < a ∧ b < R ∧ Ioo L R ⊆ I ∧
      RadialFamilyProps S γ V η L R ∧ RadialJacobiProps S γ V η L R ∧
      EnergyProps S γ V a b η L R ∧
      (V a = 0 → V b = 0 →
        (∀ s : ℝ, S.radialVar γ V s a = γ a ∧ S.radialVar γ V s b = γ b) ∧
        (∫ t in a..b, gPU S γ V 0 t) = 0)

/-- **§5 target**: unit future-timelike geodesic, `V ⊥ γ'`, `V a = V b = 0`: proper-time second
variation `L'' = −I(V)` of the same family, and negative index gives actually longer `C¹`
future-timelike fixed-endpoint comparison curves `F_s`. -/
def TimelikeSecondVariation : Prop :=
  ∀ (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (V : ℝ → E) (a b : ℝ),
    S.IsSpacetimeGeodesic γ I → a < b → Icc a b ⊆ I → C1Along γ V I →
    (∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = -1) →
    (∀ t ∈ Icc a b, S.IsFutureVecC2 (γ t) (vel γ t)) →
    V a = 0 → V b = 0 → (∀ t ∈ Icc a b, S.gA γ V (vel γ) t = 0) →
    ∃ η L R : ℝ, 0 < η ∧ L < a ∧ b < R ∧ Ioo L R ⊆ I ∧
      RadialFamilyProps S γ V η L R ∧ RadialJacobiProps S γ V η L R ∧
      EnergyProps S γ V a b η L R ∧ ProperTimeProps S γ V a b η ∧
      (S.indexForm γ V a b < 0 → ∃ ε > (0 : ℝ), ∀ s : ℝ, s ≠ 0 → |s| < ε →
        S.IsFutureTimelikeC1On (S.radialSlice γ V s) a b ∧
        S.radialVar γ V s a = γ a ∧ S.radialVar γ V s b = γ b ∧
        b - a < S.properTimeC2 (S.radialSlice γ V s) a b)

end SG23Spec

end SingularityLab.Geometry
