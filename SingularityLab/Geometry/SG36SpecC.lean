import SingularityLab.Geometry.SG36SpecB

/-!
# SG-36 C1c (registered **before** its proof): the vertical-correction impossibility, as a theorem

The SG-36 review (finding 1, high) observed that the round's headline — "the SG-25 longitudinal
correction cannot make the SG-35 surface-start variation pointwise timelike" — was an argument in
prose, combining three Lean facts (G21′ weighted identity, the SG-35 numbers, the frozen
`piece_timelike`) that no SG-36 proof put together.  This file registers that combination as a
theorem, before its proof:

* `CorrectionImpossibility` — on any actual `C²` space-time, a corrected piece with **constant**
  density `c` that is pointwise timelike for every small `s ≠ 0` (energy density `< 0` on the whole
  piece) must have `c ≤ 0`.  This is the step that turns "uniform density `c`" and "pointwise
  timelike" into a sign condition on `c`; it is precisely the frozen `CorrEnergyUniform` Peano
  estimate applied to the frozen `corrEnergy`/`corrDensity` of SG-25 (null `γ′`, screen field).
* `CorrectionRouteIndexNonpos` — therefore, whenever both pieces of a two-piece corrected family are
  uniform with densities `c₁, c₂`, pointwise timelike and fixed-end (`h₂(b) = 0`, i.e. the weighted
  identity of G21′), the piece-index sum `I₁ + I₂ = c₁(m−a) + c₂(b−m)` is `≤ 0`.

Consequence used by the report: the SG-35 negative broken field has `I₁ + I₂ = 79/121 > 0`
(`SG36Ctl`), so *no* two-piece uniform-density correction with the fixed end `γ(b)` makes both
pieces pointwise timelike — now a theorem, not a prose inference.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG36Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral
open SG31Spec SG32Spec SG33Spec SG34Spec SG35Spec LorentzSpacetimeC2

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- **C1c-1**: a constant-density corrected piece that is pointwise timelike for all small `s ≠ 0`
has non-positive density. -/
def CorrectionImpossibility (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (γ : ℝ → X) (I : Set ℝ) (V Z : ℝ → E) (α β c : ℝ),
    S.IsSpacetimeGeodesic γ I → α ≤ β → Icc α β ⊆ I →
    C1Along γ V I → C1Along γ Z I →
    (∀ t ∈ Icc α β, S.gA γ (vel γ) (vel γ) t = 0) →
    (∀ t ∈ Icc α β, S.gA γ (S.covDA γ V) (vel γ) t = 0) →
    (∀ t ∈ Icc α β, S.corrDensity γ V Z t = c) →
    (∀ s : ℝ, s ≠ 0 → ∀ t ∈ Icc α β, S.corrEnergy γ V Z s t < 0) →
    c ≤ 0

/-- **C1c-2**: the two-piece version — pointwise timelike uniform pieces with the fixed end force a
non-positive piece-index sum. -/
def CorrectionRouteIndexNonpos (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (γ : ℝ → X) (I : Set ℝ) (V₁ V₂ Z₁ Z₂ : ℝ → E) (a m b c₁ c₂ : ℝ),
    S.IsSpacetimeGeodesic γ I → a < m → m < b → Icc a b ⊆ I →
    C1Along γ V₁ I → C1Along γ V₂ I → C1Along γ Z₁ I → C1Along γ Z₂ I →
    (∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = 0) →
    (∀ t ∈ Icc a b, S.gA γ (S.covDA γ V₁) (vel γ) t = 0) →
    (∀ t ∈ Icc a b, S.gA γ (S.covDA γ V₂) (vel γ) t = 0) →
    (∀ t ∈ Icc a m, S.corrDensity γ V₁ Z₁ t = c₁) →
    (∀ t ∈ Icc m b, S.corrDensity γ V₂ Z₂ t = c₂) →
    (∀ s : ℝ, s ≠ 0 → ∀ t ∈ Icc a m, S.corrEnergy γ V₁ Z₁ s t < 0) →
    (∀ s : ℝ, s ≠ 0 → ∀ t ∈ Icc m b, S.corrEnergy γ V₂ Z₂ s t < 0) →
    S.corrPrim γ V₂ c₂ (S.corrPrim γ V₁ c₁ 0 a m) m b = 0 →
    S.indexForm γ V₁ a m + S.indexForm γ V₂ m b ≤ 0

end General

end SG36Spec

end SingularityLab.Geometry
