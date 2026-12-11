import SingularityLab.Geometry.EinsteinTrace
import SingularityLab.Geometry.Spacetime
import SingularityLab.Geometry.Along

/-!
# SG-10 A: stress-energy tensor in the atlas, full Einstein equation, trace reversal

The matter content is an **independently specified** symmetric bilinear form in every atlas chart,
with a real overlap transformation law.  It is never defined from the Ricci tensor: `StressTensorField`
contains no occurrence of `ricci`, and no field of the structure asserts anything about `Ric`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- **A symmetric stress-energy field in the atlas.** -/
structure StressTensorField (X : Type*) [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))] where
  /-- the bilinear form read in a chart -/
  T : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] E →L[ℝ] ℝ
  /-- symmetry in each chart -/
  symm : ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y u v : E),
    T e he y u v = T e he y v u
  /-- overlap compatibility: `T` transforms by the Jacobian pullback -/
  compat : ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    (y : E), y ∈ (transition e e').source →
    T e he y = LorentzMetric.ChartMap.pullForm (T e' he' (transition e e' y))
      (fderiv ℝ (transition e e') y)

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]

namespace LorentzSpacetime

variable (S : LorentzSpacetime E X)

/-- Invertibility of a chart metric at a point of its domain. -/
theorem chartMetric_isInvertible (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) {y : E}
    (hy : y ∈ (S.metric e he).U) : ((S.metric e he).g y).IsInvertible :=
  (S.metric e he).isInvertible hy

/-- A transition point lies in the target chart's domain. -/
theorem transition_mem_U {e e' : OpenPartialHomeomorph X E} (_he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) {y : E} (hy : y ∈ (transition e e').source) :
    transition e e' y ∈ (S.metric e' he').U := by
  rw [S.domain]
  exact (transition e e').map_source hy |>.1

/-- **Metric trace of the matter form in a chart.** -/
noncomputable def traceT (T : StressTensorField (E := E) (X := X)) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (y : E) : ℝ :=
  (S.metric e he).traceG y (T.T e he y)

/-- **Scalar curvature in a chart**. -/
noncomputable def chartScal (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y : E) : ℝ :=
  (S.metric e he).scalarCurvature y

/-! ### Chart transformation laws -/

theorem traceT_transition {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) (T : StressTensorField (E := E) (X := X))
    {y : E} (hy : y ∈ (transition e e').source) :
    S.traceT T e he y = S.traceT T e' he' (transition e e' y) := by
  have hg : (S.metric e he).g y =
      LorentzMetric.ChartMap.pullForm ((S.metric e' he').g (transition e e' y))
        (fderiv ℝ (transition e e') y) := S.compat e he e' he' y hy
  have hT : T.T e he y =
      LorentzMetric.ChartMap.pullForm (T.T e' he' (transition e e' y))
        (fderiv ℝ (transition e e') y) := T.compat e e' he he' y hy
  have hL : (fderiv ℝ (transition e e') y).IsInvertible := transition_isInvertible he he' hy
  have hG : ((S.metric e' he').g (transition e e' y)).IsInvertible :=
    (S.metric e' he').isInvertible (S.transition_mem_U he he' hy)
  show LorentzMetric.formTrace ((S.metric e he).g y) (T.T e he y) =
    LorentzMetric.formTrace ((S.metric e' he').g (transition e e' y))
      (T.T e' he' (transition e e' y))
  rw [hg, hT]
  exact LorentzMetric.formTrace_pullForm _ _ hG hL

theorem chartScal_transition {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) {y : E} (hy : y ∈ (transition e e').source) :
    S.chartScal e he y = S.chartScal e' he' (transition e e' y) := by
  have hg : (S.metric e he).g y =
      LorentzMetric.ChartMap.pullForm ((S.metric e' he').g (transition e e' y))
        (fderiv ℝ (transition e e') y) := S.compat e he e' he' y hy
  have hL : (fderiv ℝ (transition e e') y).IsInvertible := transition_isInvertible he he' hy
  have hG : ((S.metric e' he').g (transition e e' y)).IsInvertible :=
    (S.metric e' he').isInvertible (S.transition_mem_U he he' hy)
  have hric : (S.metric e he).ricciForm y =
      LorentzMetric.ChartMap.pullForm ((S.metric e' he').ricciForm (transition e e' y))
        (fderiv ℝ (transition e e') y) := by
    ext u v
    rw [LorentzMetric.ricciForm_apply, LorentzMetric.ChartMap.pullForm_apply,
      LorentzMetric.ricciForm_apply]
    exact S.ricci_transition he he' hy u v
  show LorentzMetric.formTrace ((S.metric e he).g y) ((S.metric e he).ricciForm y) =
    LorentzMetric.formTrace ((S.metric e' he').g (transition e e' y))
      ((S.metric e' he').ricciForm (transition e e' y))
  rw [hg, hric]
  exact LorentzMetric.formTrace_pullForm _ _ hG hL


/-! ### The full Einstein equation and trace reversal -/

variable (T : StressTensorField (E := E) (X := X))

/-- **The full Einstein equation at a chart point**: for **all** `v, w`,
`Ric(v,w) − (Scal/2) g(v,w) + Λ g(v,w) = κ T(v,w)`.  An explicit hypothesis, never an axiom and
never a structure field; `T` is the independently given matter form. -/
def EinsteinEquationAt (κ Λ : ℝ) (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X)
    (y : E) : Prop :=
  ∀ v w : E, (S.metric e he).ricci y v w -
      (S.chartScal e he y / 2) * (S.metric e he).g y v w +
        Λ * (S.metric e he).g y v w = κ * T.T e he y v w

/-- **The Einstein equation** holds in every chart, at every point of its domain. -/
def EinsteinEquation (κ Λ : ℝ) : Prop :=
  ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y : E),
    y ∈ (S.metric e he).U → S.EinsteinEquationAt T κ Λ e he y

/-- The Einstein equation as an identity of bilinear forms (chart point). -/
theorem einsteinForm_eq_of_at (_h4 : Module.finrank ℝ E = 4) {κ Λ : ℝ}
    {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y : E}
    (_hy : y ∈ (S.metric e he).U) (h : S.EinsteinEquationAt T κ Λ e he y) :
    (S.metric e he).ricciForm y - (S.chartScal e he y / 2) • (S.metric e he).g y +
        Λ • (S.metric e he).g y = κ • T.T e he y := by
  ext v w
  simpa only [sub_apply, add_apply, smul_apply, smul_eq_mul,
    LorentzMetric.ricciForm_apply] using h v w

/-- **Taking the metric trace of the full Einstein equation** in dimension four:
`Scal = 4Λ − κ tr_g T`. -/
theorem scalar_of_einsteinAt (h4 : Module.finrank ℝ E = 4) {κ Λ : ℝ}
    {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y : E}
    (hy : y ∈ (S.metric e he).U) (h : S.EinsteinEquationAt T κ Λ e he y) :
    S.chartScal e he y = 4 * Λ - κ * S.traceT T e he y := by
  have hform := S.einsteinForm_eq_of_at T h4 hy h
  have hg : (S.metric e he).traceG y ((S.metric e he).g y) = 4 :=
    (S.metric e he).traceG_self_four hy h4
  have htr : S.chartScal e he y - (S.chartScal e he y / 2) * 4 + Λ * 4 =
      κ * S.traceT T e he y := by
    have h := congrArg ((S.metric e he).traceG y) hform
    rw [LorentzMetric.traceG_add, LorentzMetric.traceG_sub, LorentzMetric.traceG_smul,
      LorentzMetric.traceG_smul, LorentzMetric.traceG_smul, hg] at h
    simpa only [chartScal, traceT, LorentzMetric.scalarCurvature] using h
  linarith

/-- **Trace reversal**: the full Einstein equation implies
`Ric(v,w) = κ (T(v,w) − (tr T / 2) g(v,w)) + Λ g(v,w)`. -/
theorem ricci_eq_traceReversed (h4 : Module.finrank ℝ E = 4) {κ Λ : ℝ}
    {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y : E}
    (hy : y ∈ (S.metric e he).U) (h : S.EinsteinEquationAt T κ Λ e he y) (v w : E) :
    (S.metric e he).ricci y v w =
      κ * (T.T e he y v w - (S.traceT T e he y / 2) * (S.metric e he).g y v w) +
        Λ * (S.metric e he).g y v w := by
  have hsc := S.scalar_of_einsteinAt T h4 hy h
  have := h v w
  rw [hsc] at this
  linarith

/-- **The trace-reversed equation implies the full Einstein equation.**  Together with
`ricci_eq_traceReversed` this is the equivalence of the two forms (no positivity of `κ` needed). -/
theorem einsteinAt_of_traceReversed (h4 : Module.finrank ℝ E = 4) {κ Λ : ℝ}
    {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y : E}
    (hy : y ∈ (S.metric e he).U)
    (h : ∀ v w : E, (S.metric e he).ricci y v w =
      κ * (T.T e he y v w - (S.traceT T e he y / 2) * (S.metric e he).g y v w) +
        Λ * (S.metric e he).g y v w) :
    S.EinsteinEquationAt T κ Λ e he y := by
  have hform : (S.metric e he).ricciForm y =
      κ • (T.T e he y - (S.traceT T e he y / 2) • (S.metric e he).g y) +
        Λ • (S.metric e he).g y := by
    ext v w
    simpa only [sub_apply, add_apply, smul_apply, smul_eq_mul,
      LorentzMetric.ricciForm_apply] using h v w
  have hg : (S.metric e he).traceG y ((S.metric e he).g y) = 4 :=
    (S.metric e he).traceG_self_four hy h4
  have htr : S.chartScal e he y =
      κ * (S.traceT T e he y - (S.traceT T e he y / 2) * 4) + Λ * 4 := by
    have h := congrArg ((S.metric e he).traceG y) hform
    simp only [LorentzMetric.traceG_add, LorentzMetric.traceG_sub,
      LorentzMetric.traceG_smul, hg] at h
    simpa only [chartScal, traceT, LorentzMetric.scalarCurvature] using h
  have hsc : S.chartScal e he y = 4 * Λ - κ * S.traceT T e he y := by linarith
  intro v w
  rw [hsc, h v w]
  ring


/-- **Einstein tensor in a chart**. -/
noncomputable def chartEinstein (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  (S.metric e he).einsteinForm y

/-- **Chart transformation law for the Einstein form**: it pulls back exactly like the metric and
the Ricci form, because the scalar curvature is chart independent. -/
theorem chartEinstein_transition {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) {y : E} (hy : y ∈ (transition e e').source) :
    S.chartEinstein e he y =
      LorentzMetric.ChartMap.pullForm (S.chartEinstein e' he' (transition e e' y))
        (fderiv ℝ (transition e e') y) := by
  have hg := S.compat e he e' he' y hy
  have hsc : (S.metric e he).scalarCurvature y =
      (S.metric e' he').scalarCurvature (transition e e' y) :=
    S.chartScal_transition he he' hy
  have hric : (S.metric e he).ricciForm y =
      LorentzMetric.ChartMap.pullForm ((S.metric e' he').ricciForm (transition e e' y))
        (fderiv ℝ (transition e e') y) := by
    ext u v
    rw [LorentzMetric.ricciForm_apply, LorentzMetric.ChartMap.pullForm_apply,
      LorentzMetric.ricciForm_apply]
    exact S.ricci_transition he he' hy u v
  have hR : (S.metric e he).ricciForm y - ((S.metric e he).scalarCurvature y / 2) •
      (S.metric e he).g y =
      LorentzMetric.ChartMap.pullForm
        ((S.metric e' he').ricciForm (transition e e' y) -
          ((S.metric e' he').scalarCurvature (transition e e' y) / 2) •
            (S.metric e' he').g (transition e e' y))
        (fderiv ℝ (transition e e') y) := by
    rw [LorentzMetric.pullForm_sub, LorentzMetric.pullForm_smul, hric, hg, hsc]
  simp only [chartEinstein, LorentzMetric.einsteinForm]
  exact hR

end LorentzSpacetime

end SingularityLab.Geometry
