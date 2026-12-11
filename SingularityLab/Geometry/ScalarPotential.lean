import SingularityLab.Geometry.ScalarControls

/-!
# SG-11 R4: a genuine `C^∞` potential, its real derivative, and the physical entry

SG-11 stated the Klein–Gordon equation with an arbitrary `U : ℝ → ℝ` and Lean's total `deriv`.  That
is a valid **algebraic** statement and it is kept.  For the physical entry point this file adds an
explicit `C^∞` potential (`SmoothPotential`) whose smoothness field is actually used: every point is
differentiable and the derivative is bound to `HasDerivAt`.  The three constant potentials of the
SG-11 controls get real smoothness proofs, so the two positive controls can be stated as smooth
Einstein–Klein–Gordon systems; the negative control keeps its Einstein-equation failure (smoothness
of `U ≡ +1` does not make the EFE hold).

`SmoothEinsteinKGSystem` is, by definition, the SG-11 `EinsteinKGSystem` for the actual function
`U.toFun`; no Ricci, convergence, average, genericity or budget conclusion is added to it.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Minkowski PlaneWave

/-- **A smooth potential**: a genuine function `ℝ → ℝ` with a real `C^∞` proof.  The field is used
below to derive differentiability and the derivative binding, not merely stored. -/
structure SmoothPotential where
  /-- the potential as a function -/
  toFun : ℝ → ℝ
  /-- the smoothness that makes the Klein–Gordon right-hand side meaningful -/
  contDiff : ContDiff ℝ (⊤ : ℕ∞) toFun

namespace SmoothPotential

/-- A smooth potential is differentiable everywhere. -/
theorem differentiable (U : SmoothPotential) : Differentiable ℝ U.toFun :=
  U.contDiff.differentiable (by simp)

/-- Pointwise differentiability, derived from the smoothness field. -/
theorem differentiableAt (U : SmoothPotential) (u : ℝ) : DifferentiableAt ℝ U.toFun u :=
  U.differentiable u

/-- **The real derivative binding**: `U` has derivative `deriv U u` at `u`.  The KG right-hand side
`deriv U (φ x)` is therefore a genuine derivative and not Lean's default value for an
undifferentiable function. -/
theorem hasDerivAt (U : SmoothPotential) (u : ℝ) : HasDerivAt U.toFun (deriv U.toFun u) u :=
  (U.differentiableAt u).hasDerivAt

end SmoothPotential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]

namespace LorentzSpacetime

variable (S : LorentzSpacetime E X)

/-- **The physical Einstein–Klein–Gordon system**: the SG-11 complete system for the actual function
of a smooth potential.  Transparently the same predicate, with no extra conclusions. -/
def SmoothEinsteinKGSystem (φ : ScalarField (E := E) (X := X)) (U : SmoothPotential) (κ Λ : ℝ) :
    Prop :=
  S.EinsteinKGSystem φ U.toFun κ Λ

/-- The physical system is exactly the SG-11 system for `U.toFun`. -/
theorem smoothEinsteinKGSystem_iff (φ : ScalarField (E := E) (X := X)) (U : SmoothPotential)
    (κ Λ : ℝ) : S.SmoothEinsteinKGSystem φ U κ Λ ↔ S.EinsteinKGSystem φ U.toFun κ Λ := Iff.rfl

/-- The physical system's scalar Einstein equation (the half the HP argument consumes). -/
theorem SmoothEinsteinKGSystem.scalarEinstein {φ : ScalarField (E := E) (X := X)}
    {U : SmoothPotential} {κ Λ : ℝ} (h : S.SmoothEinsteinKGSystem φ U κ Λ) :
    S.ScalarEinsteinEquation φ U.toFun κ Λ := h.1

/-- The physical system contains the Klein–Gordon equation; this is a dynamical input, **not**
derived from the Einstein equation. -/
theorem SmoothEinsteinKGSystem.kleinGordon {φ : ScalarField (E := E) (X := X)}
    {U : SmoothPotential} {κ Λ : ℝ} (h : S.SmoothEinsteinKGSystem φ U κ Λ) :
    S.KleinGordon φ U.toFun := h.2

/-- The KG right-hand side of the physical system is a real derivative on every chart point. -/
theorem SmoothEinsteinKGSystem.box_eq_deriv {φ : ScalarField (E := E) (X := X)}
    {U : SmoothPotential} {κ Λ : ℝ} (h : S.SmoothEinsteinKGSystem φ U κ Λ)
    (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) {y : E}
    (hy : y ∈ (S.metric e he).U) (u : ℝ) (hu : φ.toFun (e.symm y) = u) :
    S.boxChart φ e he y = deriv U.toFun u := by
  rw [h.2 e he y hy, hu]

end LorentzSpacetime

/-! ### The three constant potentials of the SG-11 controls, now with real smoothness -/

/-- `U ≡ 0` as a smooth potential. -/
def smoothUZero : SmoothPotential where
  toFun := UZero
  contDiff := by
    have h : UZero = fun _ : ℝ => (0 : ℝ) := rfl
    rw [h]; exact contDiff_const

/-- `U ≡ −1` as a smooth potential. -/
def smoothUMinusOne : SmoothPotential where
  toFun := UMinusOne
  contDiff := by
    have h : UMinusOne = fun _ : ℝ => (-1 : ℝ) := rfl
    rw [h]; exact contDiff_const

/-- `U ≡ +1` as a smooth potential (the negative control's potential is smooth too). -/
def smoothUPlusOne : SmoothPotential where
  toFun := UPlusOne
  contDiff := by
    have h : UPlusOne = fun _ : ℝ => (1 : ℝ) := rfl
    rw [h]; exact contDiff_const

@[simp] theorem smoothUZero_toFun : smoothUZero.toFun = UZero := rfl
@[simp] theorem smoothUMinusOne_toFun : smoothUMinusOne.toFun = UMinusOne := rfl
@[simp] theorem smoothUPlusOne_toFun : smoothUPlusOne.toFun = UPlusOne := rfl

/-- The physical entry really is the old potential: `U′ = 0` for `U ≡ 0`. -/
theorem smoothUZero_deriv (u : ℝ) : deriv smoothUZero.toFun u = 0 := deriv_UZero u
theorem smoothUMinusOne_deriv (u : ℝ) : deriv smoothUMinusOne.toFun u = 0 := deriv_UMinusOne u
theorem smoothUPlusOne_deriv (u : ℝ) : deriv smoothUPlusOne.toFun u = 0 := deriv_UPlusOne u

/-- **Control 1 as a physical system**: the `q = 2` plane wave, `φ = u`, smooth `U ≡ 0`,
`κ = 2`, `Λ = 0`. -/
theorem phiU_smoothSystem : LorentzSpacetime.SmoothEinsteinKGSystem pw phiU smoothUZero 2 0 :=
  phiU_EinsteinKG

/-- **Control 2 as a physical system**: Minkowski, `φ ≡ 0`, smooth `U ≡ −1`, `κ = Λ = 1`. -/
theorem phiZero_smoothSystem :
    LorentzSpacetime.SmoothEinsteinKGSystem minkowskiSpacetime phiZero smoothUMinusOne 1 1 :=
  phiZero_EinsteinKG

/-- **The negative control stays negative**: smooth `U ≡ +1` does not make the full scalar EFE hold
(smoothness is not a substitute for the equation). -/
theorem phiZero_smoothUPlusOne_EFE_fails :
    ¬ LorentzSpacetime.SmoothEinsteinKGSystem minkowskiSpacetime phiZero smoothUPlusOne 1 1 :=
  fun h => phiZero_UPlusOne_EFE_fails h.1

end SingularityLab.Geometry
