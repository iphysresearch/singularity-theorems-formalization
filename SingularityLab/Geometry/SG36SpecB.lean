import SingularityLab.Geometry.SG36Spec

/-!
# SG-36 C1b (corrections to the C1 statements of `SG36Spec`; registered **before** their proofs)

Written and type-checked before any SG-36 C1b proof.  Three of the targets registered in
`SG36Spec.lean` (C1) are **not provable as stated**; the precise defects were found while setting up
the proofs and are corrected here, without weakening the mathematical content:

## G21 → `CorrectionWeightedAverageC`

The C1 form claimed `c₁(m−a) + c₂(b−m) = I(V₁;a,m) + I(V₂;m,b)` from the two constant-density
conditions alone.  Reading the frozen constructions,
`Z₁ = −h₁ L` with `h₁ = corrPrim γ V₁ c₁ 0 a`, so `h₁(a) = 0` and `h₁′ = c₁ − q_{V₁}`, whence
`h₁(m) = c₁(m−a) − I(V₁;a,m)`; and `h₂ = corrPrim γ V₂ c₂ h₁(m) m` gives
`h₂(b) = c₁(m−a) − I₁ + c₂(b−m) − I₂`.  The claimed identity is therefore **exactly** `h₂(b) = 0`,
which is the fixed-end condition `Z₂(b) = 0` — an endpoint condition on the *corrected* field, not a
consequence of the density conditions.  The corrected statement carries `h₂(b) = 0` as an explicit
hypothesis.  (The obstruction use in `SG36CtlConsumer`/`G19` is unaffected: the negative conclusion
needs `h₂(b) = 0` to be *achievable*, which is exactly the point.)

## G16 → `ChordRegularC`

The C1 form asserted `chordPoint … s 0 = σ (u₀ + s•w)` from `IsNullNormalSurfaceAt` and chart
containment of the chord points only.  Since `chordRead s 0 = (chartAt E (σ u₀)) (σ (u₀ + s•w))`
and `surfRead` is junk outside `c.source`, the identity `c⁻¹(c σ(u₀+s•w)) = σ(u₀+s•w)` needs
`σ(u₀ + s•w) ∈ c.source`; `IsNullNormalSurfaceAt` supplies it only *eventually* near `u₀`.  The
corrected statement carries `σ(u₀ + s•w) ∈ c.source` explicitly; for small `s` it follows from the
eventual statement, so the Q2b use is unaffected.

## G18 → `ChordTimelikeOfDensityC`

The C1 form claimed future timelikeness from `C1CurveAt` + pointwise timelike + future at `0`.  The
pairing `t ↦ gA c (fun r => S.timeVecC2 (c r)) (vel c) t` is read in the **preferred chart at `c t`**,
which moves with `t`.  Its continuity is **not proved** from the frozen `C1CurveAt` here (the same
kind of gap as the SG-35 review item I3); we do **not** claim it is underivable — a chart-transition
chain rule plausibly gives it, in the spirit of the frozen SG-25 machinery, but that argument is not
formalized.  The corrected statement therefore carries the continuity as an explicit hypothesis, and
the honest status of the gap is "not proved in this round", not "not a consequence".  Pointwise
non-vanishing follows from timelikeness (`pos_of_perp_timelike`), so the sign then persists by G17.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG36Spec

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec SG32Spec SG33Spec SG34Spec
  SG35Spec
open Minkowski (E4 ev)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- **G21′: the weighted-average identity with the fixed-end condition.**  With the frozen
correction primitives (`Z_i = −h_i L`, `h₁ = corrPrim γ V₁ c₁ 0 a`, `h₂ = corrPrim γ V₂ c₂ h₁(m) m`),
the identity `c₁(m−a) + c₂(b−m) = I(V₁;a,m) + I(V₂;m,b)` is equivalent to the fixed-end condition
`h₂(b) = 0`; it is stated in that form. -/
def CorrectionWeightedAverageC (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (γ : ℝ → X) (I : Set ℝ) (V₁ V₂ : ℝ → E) (a m b c₁ c₂ : ℝ),
    S.IsSpacetimeGeodesic γ I → a < m → m < b → Icc a b ⊆ I →
    C1Along γ V₁ I → C1Along γ V₂ I →
    S.corrPrim γ V₂ c₂ (S.corrPrim γ V₁ c₁ 0 a m) m b = 0 →
    c₁ * (m - a) + c₂ * (b - m) = S.indexForm γ V₁ a m + S.indexForm γ V₂ m b

/-- **G16′: chord regularity with the chart-source condition on the moved start.** -/
def ChordRegularC (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ) (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ),
    IsNullNormalSurfaceAt S σ ℓ u₀ →
    ∀ b : ℝ, 0 < b → normalGeo S σ ℓ u₀ b ∈ (chartAt E (σ u₀)).source →
      (∀ t ∈ Icc 0 b, normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source) →
      ∀ s : ℝ, σ (u₀ + s • w) ∈ (chartAt E (σ u₀)).source →
        (∀ t ∈ Icc 0 b, chordRead S σ ℓ u₀ w b s t ∈ (chartAt E (σ u₀)).target) →
        chordPoint S σ ℓ u₀ w b s 0 = σ (u₀ + s • w) ∧
        chordPoint S σ ℓ u₀ w b s b = normalGeo S σ ℓ u₀ b ∧
        (∀ t ∈ Icc 0 b, C1CurveAt (E := E) (chordSlice S σ ℓ u₀ w b s) t) ∧
        (∀ t ∈ Icc 0 b,
          HasDerivAt (fun r => chartAt E (σ u₀) (chordSlice S σ ℓ u₀ w b s r))
            (chordVel S σ ℓ u₀ w b s) t)

/-- **G18′: future timelikeness from pointwise data plus continuity of the time pairing.**  The extra
hypothesis `ContinuousOn` is the moving-chart regularity input (see the module note); deriving it
from `C1CurveAt` alone is OPEN. -/
def ChordTimelikeOfDensityC (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (c : ℝ → X) (b : ℝ), 0 < b →
    (∀ t ∈ Icc 0 b, C1CurveAt (E := E) c t) →
    ContinuousOn (fun t => S.gA c (fun r => S.timeVecC2 (c r)) (vel c) t) (Icc 0 b) →
    (∀ t ∈ Icc 0 b, S.gA c (vel c) (vel c) t < 0) →
    S.gA c (fun r => S.timeVecC2 (c r)) (vel c) 0 < 0 →
    S.IsFutureTimelikeC1On c 0 b

end General

end SG36Spec

end SingularityLab.Geometry
