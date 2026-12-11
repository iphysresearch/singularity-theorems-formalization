import SingularityLab.Geometry.ScalarPotential
import SingularityLab.Geometry.ScalarMatterTrigger

/-!
# SG-11 R2: the complete Einstein–Klein–Gordon system implies the HP conclusions

These theorems take the **full system** — the scalar Einstein equation and the Klein–Gordon
equation for a genuine `C^∞` potential — together with chronology, the scalar timelike average,
causal genericity and the original HP trapping alternative, and conclude causal geodesic
incompleteness (and, in the witness forms, a maximal causal geodesic with a finite non-attained
affine endpoint).

The HP argument consumes **only the Einstein half** of the system: the proofs project
`SmoothEinsteinKGSystem.scalarEinstein` and then call the already accepted minimal scalar root.
The Klein–Gordon equation is part of the dynamical system and is *not* needed by the singularity
argument; nothing here derives KG from the Einstein equation, divides by `dφ`, or claims a new
solution of any PDE.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MatrixODE Minkowski PlaneWave

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]

namespace LorentzSpacetime

variable {S : LorentzSpacetime E X}

/-- **R2 main root**: a `C^∞` potential whose complete Einstein–Klein–Gordon system holds, together
with `κ ≥ 0`, chronology, the scalar timelike average, causal genericity and the original trapping
alternative, gives causal geodesic incompleteness.  Only the Einstein half is used. -/
theorem hawking_penrose_scalarKG {φ : ScalarField (E := E) (X := X)} {U : SmoothPotential}
    {κ Λ : ℝ} (hκ : 0 ≤ κ) (hsys : S.SmoothEinsteinKGSystem φ U κ Λ)
    (hchr : S.IsChronological) (havg : S.ScalarTimelikePlateauAverage φ U.toFun κ Λ)
    (hgen : S.CausalGeneric) (htrap : S.HPTrappingCondition) : ¬ S.IsCausallyComplete :=
  hawking_penrose_scalar hκ hsys.scalarEinstein hchr havg hgen htrap

/-- **R2 dual root**. -/
theorem hawking_penrose_scalarKG_dual {φ : ScalarField (E := E) (X := X)} {U : SmoothPotential}
    {κ Λ : ℝ} (hκ : 0 ≤ κ) (hsys : S.SmoothEinsteinKGSystem φ U κ Λ)
    (hchr : S.IsChronological) (havg : S.ScalarTimelikePlateauAverage φ U.toFun κ Λ)
    (hgen : S.CausalGeneric) (htrap : S.HPTrappingConditionDual) : ¬ S.IsCausallyComplete :=
  hawking_penrose_scalar_dual hκ hsys.scalarEinstein hchr havg hgen htrap

/-- **R2 main witness**: a maximal causal geodesic whose maximal affine domain has a finite
supremum (not attained) or a finite infimum (not attained).  Which end is finite is not asserted. -/
theorem hawking_penrose_scalarKG_witness {φ : ScalarField (E := E) (X := X)} {U : SmoothPotential}
    {κ Λ : ℝ} (hκ : 0 ≤ κ) (hsys : S.SmoothEinsteinKGSystem φ U κ Λ)
    (hchr : S.IsChronological) (havg : S.ScalarTimelikePlateauAverage φ U.toFun κ Λ)
    (hgen : S.CausalGeneric) (htrap : S.HPTrappingCondition) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T0 : ℝ,
        (IsLUB D T0 ∧ ∀ t ∈ D, t < T0) ∨ (IsGLB D T0 ∧ ∀ t ∈ D, T0 < t) :=
  exists_incomplete_end (hawking_penrose_scalarKG hκ hsys hchr havg hgen htrap)

/-- **R2 dual witness**. -/
theorem hawking_penrose_scalarKG_dual_witness {φ : ScalarField (E := E) (X := X)}
    {U : SmoothPotential} {κ Λ : ℝ} (hκ : 0 ≤ κ) (hsys : S.SmoothEinsteinKGSystem φ U κ Λ)
    (hchr : S.IsChronological) (havg : S.ScalarTimelikePlateauAverage φ U.toFun κ Λ)
    (hgen : S.CausalGeneric) (htrap : S.HPTrappingConditionDual) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T0 : ℝ,
        (IsLUB D T0 ∧ ∀ t ∈ D, t < T0) ∨ (IsGLB D T0 ∧ ∀ t ∈ D, T0 < t) :=
  exists_incomplete_end (hawking_penrose_scalarKG_dual hκ hsys hchr havg hgen htrap)

/-- **R2 with the matter route**: the same system conclusion derived through SG-10's matter root,
using the R1 trigger conversion.  This is a second, independent path with the same hypotheses and
the same conclusion; it really passes through `hawking_penrose_matterBudget`. -/
theorem hawking_penrose_scalarKG_via_matter {φ : ScalarField (E := E) (X := X)}
    {U : SmoothPotential} {κ Λ : ℝ} (hκ : 0 < κ) (hsys : S.SmoothEinsteinKGSystem φ U κ Λ)
    (hchr : S.IsChronological) (havg : S.ScalarTimelikePlateauAverage φ U.toFun κ Λ)
    (hgen : S.CausalGeneric) (htrap : S.HPTrappingCondition) : ¬ S.IsCausallyComplete :=
  hawking_penrose_scalar_via_matter hκ hsys.scalarEinstein hchr havg hgen htrap

end LorentzSpacetime

/-! ### The two positive controls, as systems implying the conclusion's hypotheses are satisfiable -/

/-- The `q = 2` control satisfies the smooth system at `κ = 2`, `Λ = 0`, so the R2 root's system
hypothesis is inhabited by a real system (its space-time is not causally generic, so no
incompleteness is claimed for it). -/
theorem phiU_smoothSystem_inhabited :
    LorentzSpacetime.SmoothEinsteinKGSystem pw phiU smoothUZero 2 0 := phiU_smoothSystem

/-- The Minkowski control satisfies the smooth system at `κ = Λ = 1` (likewise not a singularity
example). -/
theorem phiZero_smoothSystem_inhabited :
    LorentzSpacetime.SmoothEinsteinKGSystem minkowskiSpacetime phiZero smoothUMinusOne 1 1 :=
  phiZero_smoothSystem

end SingularityLab.Geometry
