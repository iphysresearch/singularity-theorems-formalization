import SingularityLab.Geometry.C2RadialDefs

/-!
# SG-24 input definitions: `C²` point-point conjugacy and the broken-Jacobi constructions

Pure definitions only (contract §3–§4); no orthogonality, regularity, index sign, variation or
length conclusion is stored in any definition.

* `IsConjugateAlong γ I a b` (namespace `LorentzSpacetimeC2`): the same content as the smooth
  `LorentzSpacetime.IsConjugateAlong` — `γ` is an actual geodesic on `I` (open, preconnected,
  nonempty), `a, b ∈ I`, `a < b`, and there is an actual `C²` Jacobi field `J` along `γ` on `I`
  with `J a = 0`, `D_tJ(a) ≠ 0`, `J b = 0`.
* `indexBilin γ V W a b = ∫_a^b (g(D_tV, D_tW) − g(R(V,γ')γ', W))` (the bilinear index form of
  the same actual `gA`/`covDA`/`riemA`; `indexForm γ V a b = indexBilin γ V V a b` pointwise).
* `conjBump t₀ t₁ b t = (t − t₀)(b − t) / ((t₁ − t₀)(b − t₁))` and
  `conjCorrector P t₀ t₁ b t = conjBump t₀ t₁ b t • P t` (the corrector `W = φ P`).
* `conjEps α β = α / (|β| + 1)`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- The bump `φ(t) = (t − t₀)(b − t) / ((t₁ − t₀)(b − t₁))` (`φ t₀ = φ b = 0`, `φ t₁ = 1`). -/
noncomputable def conjBump (t₀ t₁ b t : ℝ) : ℝ :=
  (t - t₀) * (b - t) / ((t₁ - t₀) * (b - t₁))

/-- The corrector `W = φ P`. -/
noncomputable def conjCorrector (P : ℝ → E) (t₀ t₁ b : ℝ) (t : ℝ) : E :=
  conjBump t₀ t₁ b t • P t

/-- `ε = α / (|β| + 1)`. -/
noncomputable def conjEps (α β : ℝ) : ℝ := α / (|β| + 1)

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- **Point-point conjugacy along an actual `C²` geodesic** (same content as the smooth
`LorentzSpacetime.IsConjugateAlong`). -/
def IsConjugateAlong (γ : ℝ → X) (I : Set ℝ) (a b : ℝ) : Prop :=
  S.IsSpacetimeGeodesic γ I ∧ a ∈ I ∧ b ∈ I ∧ a < b ∧
    ∃ J : ℝ → E, S.IsJacobiAlong γ J I ∧ J a = 0 ∧ S.covDA γ J a ≠ 0 ∧ J b = 0

/-- The bilinear index form `∫_a^b (g(D_tV, D_tW) − g(R(V,γ')γ', W))`. -/
noncomputable def indexBilin (γ : ℝ → X) (V W : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, (S.gA γ (S.covDA γ V) (S.covDA γ W) t -
    S.gA γ (S.riemA γ V (vel γ) (vel γ)) W t)

end LorentzSpacetimeC2

end SingularityLab.Geometry
