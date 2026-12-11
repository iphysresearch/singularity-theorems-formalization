import SingularityLab.Geometry.MatterKinetic

/-!
# SG-11 A: a real smooth scalar field, its differential and the chain rule

`ScalarField E X` is a genuine global function `X → ℝ` whose chart representative
`F_e(y) = φ(e.symm y)` is smooth on each chart target.  Its **differential** is
`dform φ e y = fderiv ℝ F_e y`; on overlaps it obeys the real Jacobian pullback law
(`dform_compat`), so it packages as the existing `CovectorField` (`covector`).
The chain rule `deriv (φ ∘ γ) = dform (γ')` (`deriv_comp`) is proved from the actual `fderiv`
of the chart representative, together with its full-`ℝ` geodesic form (`deriv_comp_geodesic`).

Nothing here assumes any relation between `ω` and `dφ`: `ω` *is* `dφ` by construction.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- **A real global scalar field**: a function on the space whose chart representative
`y ↦ φ(e.symm y)` is `C^∞` on every chart target. -/
structure ScalarField (X : Type*) [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))] where
  /-- the underlying function -/
  toFun : X → ℝ
  /-- smoothness read in every chart -/
  smooth : ∀ (e : OpenPartialHomeomorph X E), e ∈ atlas E X →
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => toFun (e.symm y)) e.target

namespace ScalarField

variable (φ : ScalarField (E := E) (X := X))

/-- The chart-`e` representative `F_e(y) = φ(e.symm y)`. -/
noncomputable def chartRep (e : OpenPartialHomeomorph X E) : E → ℝ :=
  fun y => φ.toFun (e.symm y)

/-- **The differential in a chart**: `ω_e(y) = fderiv ℝ F_e y`. -/
noncomputable def dform (e : OpenPartialHomeomorph X E) (y : E) : E →L[ℝ] ℝ :=
  fderiv ℝ (φ.chartRep e) y

theorem chartRep_apply (e : OpenPartialHomeomorph X E) (y : E) :
    φ.chartRep e y = φ.toFun (e.symm y) := rfl

/-- Smoothness of the chart representative at a point of the chart target. -/
theorem contDiffAt_chartRep {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {y : E}
    (hy : y ∈ e.target) : ContDiffAt ℝ (⊤ : ℕ∞) (φ.chartRep e) y :=
  (φ.smooth e he).contDiffAt (e.open_target.mem_nhds hy)

/-- Differentiability of the chart representative at a point of the chart target. -/
theorem differentiableAt_chartRep {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {y : E}
    (hy : y ∈ e.target) : DifferentiableAt ℝ (φ.chartRep e) y :=
  (φ.contDiffAt_chartRep he hy).differentiableAt (by simp)

/-- **The scalar value is chart independent** on overlaps: `F_e = F_{e'} ∘ τ`. -/
theorem value_transition {e e' : OpenPartialHomeomorph X E} {y : E}
    (hy : y ∈ (transition e e').source) :
    φ.toFun (e.symm y) = φ.toFun (e'.symm (transition e e' y)) := by
  have h : e'.symm (transition e e' y) = e.symm y := e'.left_inv hy.2
  rw [h]

/-- The chart representatives agree with the transition composition near a point of the overlap. -/
theorem chartRep_eventuallyEq {e e' : OpenPartialHomeomorph X E} {y : E}
    (hy : y ∈ (transition e e').source) :
    (fun z => φ.toFun (e.symm z)) =ᶠ[𝓝 y]
      (fun z => φ.toFun (e'.symm (e' (e.symm z)))) := by
  filter_upwards [(transition e e').open_source.mem_nhds hy] with z hz
  exact φ.value_transition hz

/-- **The real Jacobian covariance law for `dφ`** on overlaps:
`ω_e(y) = ω_{e'}(τ y) ∘ Dτ(y)`. -/
theorem dform_compat {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) {y : E} (hy : y ∈ (transition e e').source) :
    φ.dform e y = (φ.dform e' (transition e e' y)).comp (fderiv ℝ (transition e e') y) := by
  have hτm : transition e e' y ∈ e'.target := by
    simpa [transition] using (transition e e').map_source hy |>.1
  have hFd : DifferentiableAt ℝ (φ.chartRep e') (transition e e' y) :=
    φ.differentiableAt_chartRep he' hτm
  have hτd : DifferentiableAt ℝ (transition e e') y :=
    (transition_contDiffAt he he' hy).differentiableAt (by simp)
  have hEq' : φ.chartRep e =ᶠ[𝓝 y] (φ.chartRep e' ∘ transition e e') := by
    filter_upwards [φ.chartRep_eventuallyEq hy] with z hz
    simpa [chartRep, transition, OpenPartialHomeomorph.coe_trans, Function.comp_apply] using hz
  have hcomp : fderiv ℝ (φ.chartRep e' ∘ transition e e') y =
      (fderiv ℝ (φ.chartRep e') (transition e e' y)).comp
        (fderiv ℝ (transition e e') y) :=
    (hFd.hasFDerivAt.comp y hτd.hasFDerivAt).fderiv
  show fderiv ℝ (φ.chartRep e) y = _
  rw [hEq'.fderiv_eq, hcomp]
  rfl

/-- **Chain rule along a differentiable curve**: `ω_e(γ') = (φ ∘ γ)'(t)`. -/
theorem deriv_comp {γ : ℝ → X} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    deriv (fun s => φ.toFun (γ s)) t =
      φ.dform e (e (γ t)) (deriv (fun s => e (γ s)) t) := by
  have hev : (fun s => φ.toFun (γ s)) =ᶠ[𝓝 t] (φ.chartRep e) ∘ (fun s => e (γ s)) := by
    filter_upwards [eventually_mem_source hγ.1 ht] with s hs
    simp [chartRep, e.left_inv hs]
  have hF : HasFDerivAt (φ.chartRep e) (φ.dform e (e (γ t))) (e (γ t)) :=
    (φ.differentiableAt_chartRep he (e.map_source ht)).hasFDerivAt
  have hcomp := (hF.comp_hasDerivAt t (hasDerivAt_chart hγ he ht)).deriv
  rw [hev.deriv_eq]
  rw [hcomp, deriv_chart hγ he ht]
  rfl

/-- **`dφ` as an actual `CovectorField`**: no free `ω`, the field is the differential. -/
noncomputable def covector (φ : ScalarField (E := E) (X := X)) :
    CovectorField (E := E) X where
  form := fun e _ y => φ.dform e y
  compat := fun _e _e' he he' _y hy => φ.dform_compat he he' hy

@[simp] theorem covector_form (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y : E) :
    φ.covector.form e he y = φ.dform e y := rfl

end ScalarField

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]

namespace LorentzSpacetime

variable (S : LorentzSpacetime E X)

/-- **Chain rule along a full-`ℝ` space-time geodesic**, in the preferred chart:
`(φ ∘ G)'(t) = dφ(vel G t)`. -/
theorem scalarDeriv_geodesic (φ : ScalarField (E := E) (X := X))
    {G : ℝ → X} (hG : S.IsSpacetimeGeodesic G univ) (t : ℝ) :
    deriv (fun s => φ.toFun (G s)) t =
      φ.dform (chartAt E (G t)) (chartAt E (G t) (G t)) (vel G t) :=
  φ.deriv_comp (hG.curveDiffAt S (mem_univ t)) (chart_mem_atlas E (G t))
    (mem_chart_source E (G t))

end LorentzSpacetime

end SingularityLab.Geometry
