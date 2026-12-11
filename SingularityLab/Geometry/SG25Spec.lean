import SingularityLab.Geometry.C2NullDefs
import SingularityLab.Geometry.SG23Spec

/-!
# SG-25 C1 (general part): complete general targets as transparent named propositions

Written and type-checked **before** any SG-25 main proof (contract §8).  Every target is a plain
`Prop` built only from actual inputs/constructions (`LorentzSpacetimeC2`, `gA`, `covDA`, `riemA`,
`vel`, `rep`, `phaseRead`, `IsSpacetimeGeodesic`, `IsJacobiAlong`, `IsParallelAlong`,
`IsConjugateAlong`, `C1Along`, `radialVar`/`radialCurve`/`radialU`/`radialP`/`radialW`,
`energyDensity`, `indexDensity`, `indexForm`, `indexBilin`, `timeVecC2`, `IsFutureVecC2`,
`IsFutureTimelikeC1On`, the SG-23 property blocks / `gPU` / `gSecond`, the SG-24 broken-field
inputs and the SG-25 input definitions of `C2NullDefs`) and ordinary mathematics.

* `CorrCommonFamily` (§3): for any `C1Along` fields `V`, `Z` and any `a ≤ b` (including `a = b`)
  one common box `(r,u,t) ∈ (−η,η)² × (L,R)` with `L < a`, `b < R`: the auxiliary family
  `G(r,u,t) = radialVar γ (V+uZ) r t` (every SG-23 radial block for each `u`, joint continuity,
  joint `C¹` phase readings, joint continuity of the `U`, `P = D_rU`, `W` readings), the actual
  `r`-derivatives `e_r = 2 g(P,U)`, `e_rr = 2[g(P,P) − g(R(U,W)W,U)]` with their `r = 0` values and
  joint continuity of `e`, `e_r`, `e_rr` in `(r,u,t)`; and the corrected family `corrVar` (legal
  domain, joint `C¹` position readings, jointly continuous `t`-velocity readings, `C¹` slices).
* `CorrEnergyUniform` (§3): null `γ′` and `g(D_tV, γ′) = 0` on `[a,b]` ⇒ the uniform second-order
  estimate `|corrEnergy(s,t) − s² Q(t)| ≤ ε s²` for `|s| < δ`, all `t ∈ [a,b]`.
* `NullCorrectionBridge` (§4): three pieces with negative total index and a given actual parallel
  `L` with `g(γ′, L) = −1`: the cumulative `C¹` primitives (`h′ = c − q`), `C1Along` corrections,
  `g(D_tZ, γ′) = c − q`, `Q ≡ c`, matched/vanishing correction values, strictly equal endpoints and
  junctions for every `s`, and one `δ` with `corrEnergy ≤ (c/2) s²` and actual `C¹` future
  timelike slices on every piece.  `NullCorrectionExists`: the same with `L` constructed
  internally from the normalized time field at `γ a`.
* `NullConjugateScreen` (§5.1–5.2): null/non-zero propagation, orthogonality on `I`,
  `D_tJ(t₁) ≠ 0`, `D_tJ(t₁) ∉ span γ′(t₁)`, `α = g(D_tJ, D_tJ)(t₁) > 0`.
* `NullBrokenIndex` (§5.3): the null broken field `V₁ = J + εW`, `V₂ = εW`, `ΣI = −2εα + ε²β < 0`.
* `NullConjugateConnection` (§5 main root): interior conjugate pair `a ≤ t₀ < t₁ < b` on a null
  geodesic (non-zero null at `t₀`, future on `[a,b]`) ⇒ three actual corrected `C¹` future-timelike
  pieces from `γ a` to `γ b` with strictly equal junctions (piecewise `C¹` only; `V₀ = 0` piece is
  also corrected).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG25Spec

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

section Family

/-- §3 the auxiliary family `G(r,u,t)` on the common box `(−η,η) × (−η,η) × (L,R)`. -/
def AuxFamilyProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (V Z : ℝ → E) (η L R : ℝ) :
    Prop :=
  (∀ u ∈ Ioo (-η) η, SG23Spec.RadialFamilyProps S γ (auxField V Z u) η L R ∧
    SG23Spec.RadialJacobiProps S γ (auxField V Z u) η L R) ∧
  ContinuousOn (fun p : ℝ × ℝ × ℝ => S.auxVar γ V Z p.1 p.2.1 p.2.2)
    (Ioo (-η) η ×ˢ (Ioo (-η) η ×ˢ Ioo L R)) ∧
  ∀ (e : OpenPartialHomeomorph X E), e ∈ atlas E X →
    ∀ p ∈ Ioo (-η) η ×ˢ (Ioo (-η) η ×ˢ Ioo L R), S.auxVar γ V Z p.1 p.2.1 p.2.2 ∈ e.source →
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ =>
      phaseRead e (fun w : ℝ × ℝ => S.radialCurve γ (auxField V Z w.1) w.2) q.2 q.1) p ∧
    ContinuousAt (fun q : ℝ × ℝ × ℝ => rep e (S.radialCurve γ (auxField V Z q.2.1) q.2.2)
      (S.radialU γ (auxField V Z q.2.1) q.2.2) q.1) p ∧
    ContinuousAt (fun q : ℝ × ℝ × ℝ => rep e (S.radialCurve γ (auxField V Z q.2.1) q.2.2)
      (S.radialP γ (auxField V Z q.2.1) q.2.2) q.1) p ∧
    ContinuousAt (fun q : ℝ × ℝ × ℝ => rep e (S.radialCurve γ (auxField V Z q.2.1) q.2.2)
      (S.radialW γ (auxField V Z q.2.1) q.2.2) q.1) p

/-- §3 the actual `r`-derivatives of the auxiliary energy, their `r = 0` values and joint
continuity in `(r,u,t)`. -/
def AuxEnergyProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (V Z : ℝ → E) (η L R : ℝ) :
    Prop :=
  (∀ u ∈ Ioo (-η) η, ∀ t ∈ Ioo L R, ∀ r ∈ Ioo (-η) η,
    HasDerivAt (fun ρ => S.auxEnergy γ V Z ρ u t) (2 * SG23Spec.gPU S γ (auxField V Z u) r t) r ∧
    HasDerivAt (fun ρ => 2 * SG23Spec.gPU S γ (auxField V Z u) ρ t)
      (2 * SG23Spec.gSecond S γ (auxField V Z u) r t) r) ∧
  (∀ u ∈ Ioo (-η) η, ∀ t ∈ Ioo L R,
    S.auxEnergy γ V Z 0 u t = S.gA γ (vel γ) (vel γ) t ∧
    2 * SG23Spec.gPU S γ (auxField V Z u) 0 t =
      2 * S.gA γ (S.covDA γ V) (vel γ) t + 2 * u * S.gA γ (S.covDA γ Z) (vel γ) t ∧
    2 * SG23Spec.gSecond S γ (auxField V Z u) 0 t = 2 * S.indexDensity γ (auxField V Z u) t) ∧
  (∀ t ∈ Ioo L R, 2 * SG23Spec.gSecond S γ (auxField V Z 0) 0 t = 2 * S.indexDensity γ V t) ∧
  ContinuousOn (fun p : ℝ × ℝ × ℝ => S.auxEnergy γ V Z p.1 p.2.1 p.2.2)
    (Ioo (-η) η ×ˢ (Ioo (-η) η ×ˢ Ioo L R)) ∧
  ContinuousOn (fun p : ℝ × ℝ × ℝ => 2 * SG23Spec.gPU S γ (auxField V Z p.2.1) p.1 p.2.2)
    (Ioo (-η) η ×ˢ (Ioo (-η) η ×ˢ Ioo L R)) ∧
  ContinuousOn (fun p : ℝ × ℝ × ℝ => 2 * SG23Spec.gSecond S γ (auxField V Z p.2.1) p.1 p.2.2)
    (Ioo (-η) η ×ˢ (Ioo (-η) η ×ˢ Ioo L R))

/-- §3 the corrected family `corrVar` on the common box `(−η,η) × (L,R)`. -/
def CorrFamilyProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (V Z : ℝ → E) (η L R : ℝ) :
    Prop :=
  (∀ s ∈ Ioo (-η) η, ∀ t ∈ Ioo L R, s ∈ S.radialDom γ (fun r => V r + (s / 2) • Z r) t) ∧
  (∀ t ∈ Ioo L R, S.corrVar γ V Z 0 t = γ t) ∧
  ContinuousOn (fun p : ℝ × ℝ => S.corrVar γ V Z p.1 p.2) (Ioo (-η) η ×ˢ Ioo L R) ∧
  (∀ (e : OpenPartialHomeomorph X E), e ∈ atlas E X → ∀ p ∈ Ioo (-η) η ×ˢ Ioo L R,
    S.corrVar γ V Z p.1 p.2 ∈ e.source →
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ => e (S.corrVar γ V Z q.1 q.2)) p ∧
    ContinuousAt (fun q : ℝ × ℝ =>
      rep e (S.corrSlice γ V Z q.1) (vel (S.corrSlice γ V Z q.1)) q.2) p) ∧
  ∀ s ∈ Ioo (-η) η, ∀ t ∈ Ioo L R, ContinuousAt (S.corrSlice γ V Z s) t ∧
    ContDiffAt ℝ 1 (fun r => chartAt E (S.corrVar γ V Z s t) (S.corrVar γ V Z s r)) t

/-- **§3 common domain and regularity** of the auxiliary and corrected families. -/
def CorrCommonFamily : Prop :=
  ∀ (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (V Z : ℝ → E) (a b : ℝ),
    S.IsSpacetimeGeodesic γ I → a ≤ b → Icc a b ⊆ I → C1Along γ V I → C1Along γ Z I →
    ∃ η L R : ℝ, 0 < η ∧ L < a ∧ b < R ∧ Icc L R ⊆ I ∧
      AuxFamilyProps S γ V Z η L R ∧ AuxEnergyProps S γ V Z η L R ∧ CorrFamilyProps S γ V Z η L R

/-- **§3 uniform second-order energy estimate** (uniform Peano form). -/
def CorrEnergyUniform : Prop :=
  ∀ (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (V Z : ℝ → E) (a b : ℝ),
    S.IsSpacetimeGeodesic γ I → a ≤ b → Icc a b ⊆ I → C1Along γ V I → C1Along γ Z I →
    (∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = 0) →
    (∀ t ∈ Icc a b, S.gA γ (S.covDA γ V) (vel γ) t = 0) →
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ s : ℝ, |s| < δ → ∀ t ∈ Icc a b,
      |S.corrEnergy γ V Z s t - s ^ 2 * S.corrDensity γ V Z t| ≤ ε * s ^ 2

end Family

section Correction

/-- §4 output block of the negative-index correction (pieces `[a,m₁]`, `[m₁,m₂]`, `[m₂,b]`). -/
def NullCorrectionProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ)
    (V₀ V₁ V₂ L : ℝ → E) (a m₁ m₂ b : ℝ) : Prop :=
  S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b < 0 ∧
  (∀ t ∈ I,
    HasDerivAt (S.corrH0 γ V₀ V₁ V₂ a m₁ m₂ b) (S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b - S.indexDensity γ V₀ t) t ∧
    HasDerivAt (S.corrH1 γ V₀ V₁ V₂ a m₁ m₂ b) (S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b - S.indexDensity γ V₁ t) t ∧
    HasDerivAt (S.corrH2 γ V₀ V₁ V₂ a m₁ m₂ b) (S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b - S.indexDensity γ V₂ t) t) ∧
  C1Along γ (S.corrZ0 γ V₀ V₁ V₂ L a m₁ m₂ b) I ∧ C1Along γ (S.corrZ1 γ V₀ V₁ V₂ L a m₁ m₂ b) I ∧ C1Along γ (S.corrZ2 γ V₀ V₁ V₂ L a m₁ m₂ b) I ∧
  (∀ t ∈ I,
    S.gA γ (S.covDA γ (S.corrZ0 γ V₀ V₁ V₂ L a m₁ m₂ b)) (vel γ) t = S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b - S.indexDensity γ V₀ t ∧
    S.gA γ (S.covDA γ (S.corrZ1 γ V₀ V₁ V₂ L a m₁ m₂ b)) (vel γ) t = S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b - S.indexDensity γ V₁ t ∧
    S.gA γ (S.covDA γ (S.corrZ2 γ V₀ V₁ V₂ L a m₁ m₂ b)) (vel γ) t = S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b - S.indexDensity γ V₂ t) ∧
  (∀ t ∈ I,
    S.corrDensity γ V₀ (S.corrZ0 γ V₀ V₁ V₂ L a m₁ m₂ b) t = S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b ∧
    S.corrDensity γ V₁ (S.corrZ1 γ V₀ V₁ V₂ L a m₁ m₂ b) t = S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b ∧
    S.corrDensity γ V₂ (S.corrZ2 γ V₀ V₁ V₂ L a m₁ m₂ b) t = S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) ∧
  (S.corrZ0 γ V₀ V₁ V₂ L a m₁ m₂ b) a = 0 ∧ (S.corrZ0 γ V₀ V₁ V₂ L a m₁ m₂ b) m₁ = (S.corrZ1 γ V₀ V₁ V₂ L a m₁ m₂ b) m₁ ∧
  (S.corrZ1 γ V₀ V₁ V₂ L a m₁ m₂ b) m₂ = (S.corrZ2 γ V₀ V₁ V₂ L a m₁ m₂ b) m₂ ∧ (S.corrZ2 γ V₀ V₁ V₂ L a m₁ m₂ b) b = 0 ∧
  (∀ s : ℝ, S.corrVar γ V₀ (S.corrZ0 γ V₀ V₁ V₂ L a m₁ m₂ b) s a = γ a ∧
    S.corrVar γ V₀ (S.corrZ0 γ V₀ V₁ V₂ L a m₁ m₂ b) s m₁ = S.corrVar γ V₁ (S.corrZ1 γ V₀ V₁ V₂ L a m₁ m₂ b) s m₁ ∧
    S.corrVar γ V₁ (S.corrZ1 γ V₀ V₁ V₂ L a m₁ m₂ b) s m₂ = S.corrVar γ V₂ (S.corrZ2 γ V₀ V₁ V₂ L a m₁ m₂ b) s m₂ ∧
    S.corrVar γ V₂ (S.corrZ2 γ V₀ V₁ V₂ L a m₁ m₂ b) s b = γ b) ∧
  ∃ δ > (0 : ℝ), ∀ s : ℝ, s ≠ 0 → |s| < δ →
    (∀ t ∈ Icc a m₁, S.corrEnergy γ V₀ (S.corrZ0 γ V₀ V₁ V₂ L a m₁ m₂ b) s t ≤ S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b / 2 * s ^ 2) ∧
    (∀ t ∈ Icc m₁ m₂, S.corrEnergy γ V₁ (S.corrZ1 γ V₀ V₁ V₂ L a m₁ m₂ b) s t ≤ S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b / 2 * s ^ 2) ∧
    (∀ t ∈ Icc m₂ b, S.corrEnergy γ V₂ (S.corrZ2 γ V₀ V₁ V₂ L a m₁ m₂ b) s t ≤ S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b / 2 * s ^ 2) ∧
    S.IsFutureTimelikeC1On (S.corrSlice γ V₀ (S.corrZ0 γ V₀ V₁ V₂ L a m₁ m₂ b) s) a m₁ ∧
    S.IsFutureTimelikeC1On (S.corrSlice γ V₁ (S.corrZ1 γ V₀ V₁ V₂ L a m₁ m₂ b) s) m₁ m₂ ∧
    S.IsFutureTimelikeC1On (S.corrSlice γ V₂ (S.corrZ2 γ V₀ V₁ V₂ L a m₁ m₂ b) s) m₂ b

/-- **§4 negative broken index ⇒ actual corrected timelike connection** (given parallel `L`). -/
def NullCorrectionBridge : Prop :=
  ∀ (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (V₀ V₁ V₂ L : ℝ → E)
    (a m₁ m₂ b : ℝ),
    S.IsSpacetimeGeodesic γ I → a < b → Icc a b ⊆ I → a ≤ m₁ → m₁ ≤ m₂ → m₂ ≤ b →
    (∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = 0) → (∀ t ∈ Icc a b, vel (E := E) γ t ≠ 0) →
    (∀ t ∈ Icc a b, S.IsFutureVecC2 (γ t) (vel γ t)) →
    C1Along γ V₀ I → C1Along γ V₁ I → C1Along γ V₂ I →
    (∀ t ∈ I, S.gA γ V₀ (vel γ) t = 0) → (∀ t ∈ I, S.gA γ V₁ (vel γ) t = 0) →
    (∀ t ∈ I, S.gA γ V₂ (vel γ) t = 0) →
    V₀ a = 0 → V₀ m₁ = V₁ m₁ → V₁ m₂ = V₂ m₂ → V₂ b = 0 →
    S.indexForm γ V₀ a m₁ + S.indexForm γ V₁ m₁ m₂ + S.indexForm γ V₂ m₂ b < 0 →
    S.IsParallelAlong γ L I → (∀ t ∈ I, S.gA γ (vel γ) L t = -1) →
    NullCorrectionProps S γ I V₀ V₁ V₂ L a m₁ m₂ b

/-- **§4 complete existence root**: `L` is constructed internally (normalized time field). -/
def NullCorrectionExists : Prop :=
  ∀ (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (V₀ V₁ V₂ : ℝ → E) (a m₁ m₂ b : ℝ),
    S.IsSpacetimeGeodesic γ I → a < b → Icc a b ⊆ I → a ≤ m₁ → m₁ ≤ m₂ → m₂ ≤ b →
    (∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = 0) → (∀ t ∈ Icc a b, vel (E := E) γ t ≠ 0) →
    (∀ t ∈ Icc a b, S.IsFutureVecC2 (γ t) (vel γ t)) →
    C1Along γ V₀ I → C1Along γ V₁ I → C1Along γ V₂ I →
    (∀ t ∈ I, S.gA γ V₀ (vel γ) t = 0) → (∀ t ∈ I, S.gA γ V₁ (vel γ) t = 0) →
    (∀ t ∈ I, S.gA γ V₂ (vel γ) t = 0) →
    V₀ a = 0 → V₀ m₁ = V₁ m₁ → V₁ m₂ = V₂ m₂ → V₂ b = 0 →
    S.indexForm γ V₀ a m₁ + S.indexForm γ V₁ m₁ m₂ + S.indexForm γ V₂ m₂ b < 0 →
    ∃ L : ℝ → E, S.IsParallelAlong γ L I ∧
      L a = (-(S.gA γ (vel γ) (fun r => S.timeVecC2 (γ r)) a)⁻¹) • S.timeVecC2 (γ a) ∧
      (∀ t ∈ I, S.gA γ (vel γ) L t = -1) ∧ NullCorrectionProps S γ I V₀ V₁ V₂ L a m₁ m₂ b

end Correction

section Null

/-- **§5.1–5.2 null screen**: null/non-zero propagation, orthogonality, non-tangential final
`D_tJ`, positive screen norm. -/
def NullConjugateScreen : Prop :=
  ∀ (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (t₀ t₁ : ℝ) (J : ℝ → E),
    S.IsSpacetimeGeodesic γ I → t₀ ∈ I → t₁ ∈ I → t₀ < t₁ →
    S.IsJacobiAlong γ J I → J t₀ = 0 → S.covDA γ J t₀ ≠ 0 → J t₁ = 0 →
    vel (E := E) γ t₀ ≠ 0 → S.gA γ (vel γ) (vel γ) t₀ = 0 →
    (∀ t ∈ I, S.gA γ (vel γ) (vel γ) t = 0 ∧ vel (E := E) γ t ≠ 0) ∧
    (∀ t ∈ I, S.gA γ (vel γ) J t = 0 ∧ S.gA γ (vel γ) (S.covDA γ J) t = 0) ∧
    S.covDA γ J t₁ ≠ 0 ∧ (∀ μ : ℝ, S.covDA γ J t₁ ≠ μ • vel γ t₁) ∧
    0 < S.gA γ (S.covDA γ J) (S.covDA γ J) t₁

/-- **§5.3 null broken-Jacobi index** (no timelike hypothesis). -/
def NullBrokenIndex : Prop :=
  ∀ (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (t₀ t₁ b : ℝ) (J P : ℝ → E),
    S.IsSpacetimeGeodesic γ I → t₀ ∈ I → b ∈ I → t₀ < t₁ → t₁ < b →
    S.IsJacobiAlong γ J I → J t₀ = 0 → S.covDA γ J t₀ ≠ 0 → J t₁ = 0 →
    vel (E := E) γ t₀ ≠ 0 → S.gA γ (vel γ) (vel γ) t₀ = 0 →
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

/-- §5 output block of the null main root on `τ = (a, t₀, t₁, b)`. -/
def NullConnectionProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ)
    (a t₀ t₁ b : ℝ) : Prop :=
  ∃ V₀ V₁ V₂ L : ℝ → E,
    (∀ t, V₀ t = 0) ∧ C1Along γ V₁ I ∧ C1Along γ V₂ I ∧
    (∀ t ∈ I, S.gA γ V₁ (vel γ) t = 0 ∧ S.gA γ V₂ (vel γ) t = 0) ∧
    V₁ t₀ = 0 ∧ V₁ t₁ = V₂ t₁ ∧ V₂ b = 0 ∧
    S.indexForm γ V₀ a t₀ + S.indexForm γ V₁ t₀ t₁ + S.indexForm γ V₂ t₁ b < 0 ∧
    S.IsParallelAlong γ L I ∧
    L t₀ = (-(S.gA γ (vel γ) (fun r => S.timeVecC2 (γ r)) t₀)⁻¹) • S.timeVecC2 (γ t₀) ∧
    (∀ t ∈ I, S.gA γ (vel γ) L t = -1) ∧
    NullCorrectionProps S γ I V₀ V₁ V₂ L a t₀ t₁ b

/-- **§5 general null main root**: interior conjugate pair on a null geodesic ⇒ actual
three-piece corrected `C¹` future-timelike connection with strictly equal junctions. -/
def NullConjugateConnection : Prop :=
  ∀ (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (a b t₀ t₁ : ℝ),
    S.IsSpacetimeGeodesic γ I → Icc a b ⊆ I → a ≤ t₀ → t₁ < b →
    S.IsConjugateAlong γ I t₀ t₁ →
    vel (E := E) γ t₀ ≠ 0 → S.gA γ (vel γ) (vel γ) t₀ = 0 →
    (∀ t ∈ Icc a b, S.IsFutureVecC2 (γ t) (vel γ t)) →
    NullConnectionProps S γ I a t₀ t₁ b

end Null

end SG25Spec

end SingularityLab.Geometry
