import SingularityLab.Geometry.ScalarPointControls

/-!
# SG-11R: the fixed expected types

Each `example` below states the **complete** expected type of an SG-11R target and closes it by bare
application of the actual theorem.  Lean must unify the theorem's type with the stated one, so a
weakened hypothesis, an added hypothesis, a changed conclusion or a missing parameter fails to
compile: this is an exact-type check, not a name existence check.

Targets fixed here:

* R1 — the original trigger implies the matter trigger for the actual scalar stress, and the
  original-trigger matter roots with their finite-endpoint witnesses;
* R2 — the smooth Einstein–KG system implies the HP conclusion (main, dual, both witnesses) and the
  matter-route variant;
* R3 — the point-source budget and the conjugate point for `pw.scalarStress phiU UZero`;
* R4 — the smooth potential's differentiability and real derivative binding.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE Minkowski PlaneWave

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]

/-! ### R1: trigger conversion (no chronology, average, genericity or completeness input) -/

example {S : LorentzSpacetime E X} {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ} {κ Λ : ℝ}
    (hκ : 0 < κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ) (htrap : S.HPTrappingCondition) :
    S.HPMatterBudgetTrappingCondition (S.scalarStress φ U) κ :=
  S.originalTrigger_implies_matterBudget hκ hefe htrap

example {S : LorentzSpacetime E X} {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ} {κ Λ : ℝ}
    (hκ : 0 < κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ) (htrap : S.HPTrappingConditionDual) :
    S.HPMatterBudgetTrappingConditionDual (S.scalarStress φ U) κ :=
  S.originalTriggerDual_implies_matterBudget hκ hefe htrap

/-- R1 root: **original** trigger in, incompleteness out, `κ > 0`. -/
example {S : LorentzSpacetime E X} {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ} {κ Λ : ℝ}
    (hκ : 0 < κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ) (hchr : S.IsChronological)
    (havg : S.ScalarTimelikePlateauAverage φ U κ Λ) (hgen : S.CausalGeneric)
    (htrap : S.HPTrappingCondition) : ¬ S.IsCausallyComplete :=
  S.hawking_penrose_scalar_via_matter hκ hefe hchr havg hgen htrap

example {S : LorentzSpacetime E X} {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ} {κ Λ : ℝ}
    (hκ : 0 < κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ) (hchr : S.IsChronological)
    (havg : S.ScalarTimelikePlateauAverage φ U κ Λ) (hgen : S.CausalGeneric)
    (htrap : S.HPTrappingConditionDual) : ¬ S.IsCausallyComplete :=
  S.hawking_penrose_scalar_via_matter_dual hκ hefe hchr havg hgen htrap

example {S : LorentzSpacetime E X} {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ} {κ Λ : ℝ}
    (hκ : 0 < κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ) (hchr : S.IsChronological)
    (havg : S.ScalarTimelikePlateauAverage φ U κ Λ) (hgen : S.CausalGeneric)
    (htrap : S.HPTrappingCondition) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T0 : ℝ,
        (IsLUB D T0 ∧ ∀ t ∈ D, t < T0) ∨ (IsGLB D T0 ∧ ∀ t ∈ D, T0 < t) :=
  S.hawking_penrose_scalar_via_matter_witness hκ hefe hchr havg hgen htrap

example {S : LorentzSpacetime E X} {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ} {κ Λ : ℝ}
    (hκ : 0 < κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ) (hchr : S.IsChronological)
    (havg : S.ScalarTimelikePlateauAverage φ U κ Λ) (hgen : S.CausalGeneric)
    (htrap : S.HPTrappingConditionDual) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T0 : ℝ,
        (IsLUB D T0 ∧ ∀ t ∈ D, t < T0) ∨ (IsGLB D T0 ∧ ∀ t ∈ D, T0 < t) :=
  S.hawking_penrose_scalar_via_matter_dual_witness hκ hefe hchr havg hgen htrap

/-! ### R2: smooth system to HP -/

example {S : LorentzSpacetime E X} {φ : ScalarField (E := E) (X := X)} {U : SmoothPotential}
    {κ Λ : ℝ} (hκ : 0 ≤ κ) (hsys : S.SmoothEinsteinKGSystem φ U κ Λ)
    (hchr : S.IsChronological) (havg : S.ScalarTimelikePlateauAverage φ U.toFun κ Λ)
    (hgen : S.CausalGeneric) (htrap : S.HPTrappingCondition) : ¬ S.IsCausallyComplete :=
  S.hawking_penrose_scalarKG hκ hsys hchr havg hgen htrap

example {S : LorentzSpacetime E X} {φ : ScalarField (E := E) (X := X)} {U : SmoothPotential}
    {κ Λ : ℝ} (hκ : 0 ≤ κ) (hsys : S.SmoothEinsteinKGSystem φ U κ Λ)
    (hchr : S.IsChronological) (havg : S.ScalarTimelikePlateauAverage φ U.toFun κ Λ)
    (hgen : S.CausalGeneric) (htrap : S.HPTrappingConditionDual) : ¬ S.IsCausallyComplete :=
  S.hawking_penrose_scalarKG_dual hκ hsys hchr havg hgen htrap

example {S : LorentzSpacetime E X} {φ : ScalarField (E := E) (X := X)} {U : SmoothPotential}
    {κ Λ : ℝ} (hκ : 0 ≤ κ) (hsys : S.SmoothEinsteinKGSystem φ U κ Λ)
    (hchr : S.IsChronological) (havg : S.ScalarTimelikePlateauAverage φ U.toFun κ Λ)
    (hgen : S.CausalGeneric) (htrap : S.HPTrappingCondition) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T0 : ℝ,
        (IsLUB D T0 ∧ ∀ t ∈ D, t < T0) ∨ (IsGLB D T0 ∧ ∀ t ∈ D, T0 < t) :=
  S.hawking_penrose_scalarKG_witness hκ hsys hchr havg hgen htrap

example {S : LorentzSpacetime E X} {φ : ScalarField (E := E) (X := X)} {U : SmoothPotential}
    {κ Λ : ℝ} (hκ : 0 ≤ κ) (hsys : S.SmoothEinsteinKGSystem φ U κ Λ)
    (hchr : S.IsChronological) (havg : S.ScalarTimelikePlateauAverage φ U.toFun κ Λ)
    (hgen : S.CausalGeneric) (htrap : S.HPTrappingConditionDual) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T0 : ℝ,
        (IsLUB D T0 ∧ ∀ t ∈ D, t < T0) ∨ (IsGLB D T0 ∧ ∀ t ∈ D, T0 < t) :=
  S.hawking_penrose_scalarKG_dual_witness hκ hsys hchr havg hgen htrap

example {S : LorentzSpacetime E X} {φ : ScalarField (E := E) (X := X)} {U : SmoothPotential}
    {κ Λ : ℝ} (hκ : 0 < κ) (hsys : S.SmoothEinsteinKGSystem φ U κ Λ)
    (hchr : S.IsChronological) (havg : S.ScalarTimelikePlateauAverage φ U.toFun κ Λ)
    (hgen : S.CausalGeneric) (htrap : S.HPTrappingCondition) : ¬ S.IsCausallyComplete :=
  S.hawking_penrose_scalarKG_via_matter hκ hsys hchr havg hgen htrap

/-- The system is the SG-11 system for the potential's actual function: no hidden extra field. -/
example {S : LorentzSpacetime E X} {φ : ScalarField (E := E) (X := X)} {U : SmoothPotential}
    {κ Λ : ℝ} : S.SmoothEinsteinKGSystem φ U κ Λ ↔ S.EinsteinKGSystem φ U.toFun κ Λ :=
  S.smoothEinsteinKGSystem_iff φ U κ Λ

/-! ### R3: the actual scalar stress point-source budget and conjugate point -/

example : LorentzSpacetime.matterPlateauFocusingBudget 2 (pw.scalarStress phiU UZero) 2 gamN
    (3 * Real.pi / 4)
    (theta (pw.jacobiMatA gamN nE sinJ (3 * Real.pi / 4))
      (pw.jacobiMatA' gamN nE sinJ (3 * Real.pi / 4))) :=
  phiU_scalarStress_matterBudget

example : ∃ R, 0 < R ∧ ∃ b, 3 * Real.pi / 4 < b ∧
    b ≤ 3 * Real.pi / 4 + 2 * R ∧ pw.IsConjugateAlong gamN univ 0 b :=
  phiU_scalarStress_conjugate

/-! ### R4: the smooth potential really is differentiable, with a real derivative -/

example (U : SmoothPotential) (u : ℝ) : HasDerivAt U.toFun (deriv U.toFun u) u :=
  U.hasDerivAt u

example (U : SmoothPotential) : Differentiable ℝ U.toFun := U.differentiable

example : HasDerivAt smoothUZero.toFun 0 0 := by
  have h := smoothUZero.hasDerivAt (0 : ℝ)
  rwa [smoothUZero_deriv] at h

end SingularityLab.Geometry
