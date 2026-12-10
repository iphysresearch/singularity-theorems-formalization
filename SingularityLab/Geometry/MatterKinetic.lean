import SingularityLab.Geometry.MatterControls
import SingularityLab.Geometry.ClassicalFocusing
import SingularityLab.Geometry.HalfLineHP

/-!
# SG-10 D: kinetic one-form, space-time layer

`CovectorField` is an actual covector field in the atlas: in every chart a covector at every point,
with the honest Jacobian pullback law on overlaps.  `KineticEinsteinEquation` is the full Einstein
equation with `Lambda = 0` whose right-hand side is `kappa` times the kinetic stress
`omega (x) omega - (n_g omega / 2) g` built from that field.  The conclusion `Ric(v,v) = kappa (omega v)^2`
holds for every vector, so the original `RicciConvergence` and its classical and averaged comparison
consequences follow when `kappa >= 0`.

This is only a kinetic one-form algebraic bridge: `omega = d phi` and the Klein-Gordon equation are
neither assumed nor proved, so no complete Einstein-scalar theory is claimed.  The kinetic stress is
not packaged as a `StressTensorField`, because that structure asks for symmetry at every point while
the kinetic form is symmetric only on the chart domain.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- **A covector field in the atlas**: a covector at every point of every chart, related on overlaps
by the Jacobian pullback.  Nothing about `dphi` or any field equation is recorded. -/
structure CovectorField (X : Type*) [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))] where
  /-- the covector read in a chart -/
  form : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] ℝ
  /-- overlap compatibility: the covector transforms by the Jacobian pullback -/
  compat : ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    (y : E), y ∈ (transition e e').source →
    form e he y = (form e' he' (transition e e' y)).comp (fderiv ℝ (transition e e') y)

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]

namespace LorentzSpacetime

variable (S : LorentzSpacetime E X)

/-- **Kinetic Einstein equation** (`Lambda = 0`): in every chart, at every point of its domain, for all
`v, w`, `Ric(v,w) - (Scal/2) g(v,w) = kappa * T_omega(v,w)` with the kinetic stress of `omega`.  An
explicit hypothesis; not an axiom and not a structure field. -/
def KineticEinsteinEquation (ω : CovectorField (E := E) X) (κ : ℝ) : Prop :=
  ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y : E), y ∈ (S.metric e he).U →
    ∀ v w : E, (S.metric e he).ricci y v w - (S.chartScal e he y / 2) * (S.metric e he).g y v w +
      (0 : ℝ) * (S.metric e he).g y v w =
        κ * (S.metric e he).kineticStress y (ω.form e he y) v w

variable {S}

/-- Under the kinetic Einstein equation, `Ric(v,v) = kappa (omega v)^2` for **every** actual vector,
read in the preferred chart. -/
theorem KineticEinsteinEquation.ricci_eq_sq {ω : CovectorField (E := E) X} {κ : ℝ}
    (h : S.KineticEinsteinEquation ω κ) (x : X) (v : E) :
    (S.met x).ricci (chartAt E x x) v v =
      κ * (ω.form (chartAt E x) (chart_mem_atlas E x) (chartAt E x x) v) ^ 2 := by
  have hx : chartAt E x x ∈ (S.met x).U := S.met_mem_U x
  exact (S.met x).ricci_eq_kineticSquare hx (Fact.out : Module.finrank ℝ E = 4)
    (ω.form (chartAt E x) (chart_mem_atlas E x) (chartAt E x x))
    (h (chartAt E x) (chart_mem_atlas E x) (chartAt E x x) hx) v

/-- With `kappa >= 0`, `Ric(v,v) >= 0` for all vectors. -/
theorem KineticEinsteinEquation.ricci_nonneg {ω : CovectorField (E := E) X} {κ : ℝ}
    (hκ : 0 ≤ κ) (h : S.KineticEinsteinEquation ω κ) (x : X) (v : E) :
    0 ≤ (S.met x).ricci (chartAt E x x) v v := by
  rw [h.ricci_eq_sq x v]
  exact mul_nonneg hκ (sq_nonneg _)

/-- **Kinetic one-form bridge to the original `RicciConvergence`.** -/
theorem KineticEinsteinEquation.ricciConvergence {ω : CovectorField (E := E) X} {κ : ℝ}
    (hκ : 0 ≤ κ) (h : S.KineticEinsteinEquation ω κ) : S.RicciConvergence :=
  fun x v _ => h.ricci_nonneg hκ x v

/-- The timelike form of the convergence condition. -/
theorem KineticEinsteinEquation.timelikeRicciConvergence {ω : CovectorField (E := E) X} {κ : ℝ}
    (hκ : 0 ≤ κ) (h : S.KineticEinsteinEquation ω κ) : S.TimelikeRicciConvergence :=
  ricciConvergence_iff_timelike.1 (h.ricciConvergence hκ)

/-- Classical and averaged comparison: null convergence and the timelike plateau average. -/
theorem KineticEinsteinEquation.null_and_average {ω : CovectorField (E := E) X} {κ : ℝ}
    (hκ : 0 ≤ κ) (h : S.KineticEinsteinEquation ω κ) :
    S.NullRicciConvergence ∧ S.TimelikePlateauAverage :=
  (h.ricciConvergence hκ).null_and_average

/-- Averaged comparison: the timelike plateau average and the null half-line average. -/
theorem KineticEinsteinEquation.average_and_halfline {ω : CovectorField (E := E) X} {κ : ℝ}
    (hκ : 0 ≤ κ) (h : S.KineticEinsteinEquation ω κ) :
    S.TimelikePlateauAverage ∧ S.NullHalfLinePlateauAverage :=
  (h.ricciConvergence hκ).average_and_halfline

end LorentzSpacetime

end SingularityLab.Geometry
