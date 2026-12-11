import SingularityLab.Geometry.SG29MainRoot
import SingularityLab.Geometry.SG29CtlSpec

/-!
# SG-29R C1: the finite closeout targets (written before any SG-29R proof)

Transparent `Prop`s only: one strong rigidity root (the SG-29 §6 witness plus the actual single-piece
`CCPiece` of the common geodesic on the finite segment, the inherited `LengthMaxIn`, the same-`k` join
velocity relation, and `Continuous`/`StrictMono` for the affine parameter relation), and one strong
control per frozen model (nonlinear SH with the actual split, SH TL and null with the same root's `k`
read back as `2`, and the strict-`C²` two-chart model in **each** of its two charts).

No target asks the caller for a common geodesic, a piece certificate, a maximality certificate, a
uniform deformation parameter or an already-given unit parametrisation.  Nothing here is a new
scientific statement: this is the finite closure of the SG-29 contract.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG29RSpec

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec
  SG28Spec SG29Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- **R1 strong affine splice rigidity**: same inputs as `GeodesicSpliceRigidityProps`, and one
witness `k, Γ, J` carrying the original fields plus

* `vel γ₁ m = k • vel γ₀ m` with the **same** `k` as the common parametrisation;
* `S.CCPiece Γ a T` — the common geodesic itself is an actual nonzero future causal `C¹` piece on
  the whole finite segment `[a,T]`, `T = m + k(b−m)`, not merely a piecewise splice;
* `LengthMaxIn S C Γ a T` — the original maximality quantifiers transferred to that piece;
* `Continuous (geodesicTheta m k)` and `StrictMono (geodesicTheta m k)`.

Everything is the same `Γ`; no field may be supplied from a different curve. -/
def RigidityStrongProps (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (C : Set X), IsOpen C →
  ∀ (γ₀ : ℝ → X) (I₀ : Set ℝ) (γ₁ : ℝ → X) (I₁ : Set ℝ),
    S.IsSpacetimeGeodesic γ₀ I₀ → S.IsSpacetimeGeodesic γ₁ I₁ →
  ∀ a m b : ℝ, a < m → m < b → Icc a m ⊆ I₀ → Icc m b ⊆ I₁ →
    S.CCPiece γ₀ a m → S.CCPiece γ₁ m b → γ₀ m = γ₁ m →
    (∀ t ∈ Icc a m, γ₀ t ∈ C) → (∀ t ∈ Icc m b, γ₁ t ∈ C) →
    LengthMaxIn S C (splice γ₀ γ₁ m) a b →
    ∃ (k : ℝ) (Γ : ℝ → X) (J : Set ℝ),
      0 < k ∧ S.IsMaximalSpacetimeGeodesic Γ J ∧ m ∈ J ∧ Γ m = γ₀ m ∧
      vel (E := E) Γ m = vel (E := E) γ₀ m ∧
      vel (E := E) γ₁ m = k • vel (E := E) γ₀ m ∧
      I₀ ⊆ J ∧ {s : ℝ | geodesicShift m k s ∈ I₁} ⊆ J ∧
      EqOn γ₀ Γ I₀ ∧ EqOn (fun s => γ₁ (geodesicShift m k s)) Γ {s : ℝ | geodesicShift m k s ∈ I₁} ∧
      Icc a (m + k * (b - m)) ⊆ J ∧
      Γ a = γ₀ a ∧ Γ (m + k * (b - m)) = γ₁ b ∧
      S.CCPiece Γ a (m + k * (b - m)) ∧
      S.IsPWFutureCausalC2 Γ a (m + k * (b - m)) ∧
      (∀ t ∈ Icc a (m + k * (b - m)), Γ t ∈ C) ∧
      S.properTimeC2 Γ a (m + k * (b - m)) = S.properTimeC2 (splice γ₀ γ₁ m) a b ∧
      LengthMaxIn S C Γ a (m + k * (b - m)) ∧
      Continuous (geodesicTheta m k) ∧ StrictMono (geodesicTheta m k) ∧
      ∀ t ∈ Icc a b, splice γ₀ γ₁ m t = Γ (geodesicTheta m k t)

end SG29RSpec

end SingularityLab.Geometry
