import SingularityLab.Geometry.ScalarConvergence
import SingularityLab.Geometry.ChartChange

/-!
# SG-11 C: the covariant Hessian, the wave operator and the Klein–Gordon range

In a chart with metric `g` and the **actual** Levi-Civita map `Γ` (built by the Koszul formula in
`LeviCivita`), the covariant Hessian of `F : E → ℝ` is

  `Hess F (y)(v,w) = D²F(y)(v,w) − DF(y)(Γ(y) v w)`,

where `D²F = fderiv ℝ (fderiv ℝ F)` is a genuine second derivative, not a supplied field.  We prove
chart symmetry, the real second-order chain rule, the chart transformation law
`Hess = pullForm Hess`, and `box F = tr_g(Hess F)` with scalar chart independence.

The Klein–Gordon equation is `box F = U′(F)`; `EinsteinKGSystem` is the scalar EFE **and** KG.
The HP conclusions consume only the EFE half: KG is an extra dynamical input, never derived from
the EFE.  No conservation law, Bianchi identity, PDE existence or `C²` claim is made.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable (M : LorentzMetric E)

/-- **Covariant Hessian** in a chart: `D²F − DF ∘ Γ`, built from the real second Fréchet
derivative and the constructed Levi–Civita map. -/
noncomputable def hessForm (F : E → ℝ) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ F) y - (compL ℝ E E ℝ (fderiv ℝ F y)) ∘L M.Γ y

theorem hessForm_apply (F : E → ℝ) (y v w : E) :
    M.hessForm F y v w = fderiv ℝ (fderiv ℝ F) y v w - fderiv ℝ F y (M.Γ y v w) := by
  simp [hessForm, compL_apply]

/-- **Symmetry in a chart domain**: the second derivative is symmetric and `Γ` is torsion free. -/
theorem hessForm_symm {F : E → ℝ} {x : E} (hx : x ∈ M.U)
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) F x) (v w : E) :
    M.hessForm F x v w = M.hessForm F x w v := by
  rw [M.hessForm_apply, M.hessForm_apply, M.Γ_symm hx v w,
    hF.isSymmSndFDerivAt minSmoothness_two_le_top v w]

/-- **The real second-order chain rule** for `F ∘ τ`:
`D²(F∘τ)(y)(v,w) = D²F(τy)(Dτ v, Dτ w) + DF(τy)(D²τ(y)(v,w))`. -/
theorem fderiv_fderiv_comp {F : E → ℝ} {τ : E → E} {y : E}
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) F (τ y)) (hτ : ContDiffAt ℝ (⊤ : ℕ∞) τ y) (v w : E) :
    fderiv ℝ (fderiv ℝ (F ∘ τ)) y v w =
      fderiv ℝ (fderiv ℝ F) (τ y) (fderiv ℝ τ y v) (fderiv ℝ τ y w) +
        fderiv ℝ F (τ y) (fderiv ℝ (fderiv ℝ τ) y v w) := by
  have hτd : DifferentiableAt ℝ τ y := hτ.differentiableAt (by simp)
  have hF2 : ContDiffAt ℝ (2 : ℕ∞) F (τ y) :=
    hF.of_le (WithTop.coe_le_coe.2 le_top)
  have hτ2 : ContDiffAt ℝ (2 : ℕ∞) τ y :=
    hτ.of_le (WithTop.coe_le_coe.2 le_top)
  have hF'd : DifferentiableAt ℝ (fderiv ℝ F) (τ y) :=
    ((hF2.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
  have hτ'd : DifferentiableAt ℝ (fderiv ℝ τ) y :=
    ((hτ2.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
  set c : E → E →L[ℝ] ℝ := fun z => fderiv ℝ F (τ z)
  set d : E → E →L[ℝ] E := fun z => fderiv ℝ τ z
  have hF1 : ContDiffAt ℝ (1 : ℕ∞) F (τ y) :=
    hF.of_le (WithTop.coe_le_coe.2 le_top)
  have hevF : ∀ᶠ z in 𝓝 (τ y), ContDiffAt ℝ (1 : ℕ∞) F z :=
    hF1.eventually (by norm_num)
  have hevτ : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ (1 : ℕ∞) τ z :=
    (hτ.of_le (WithTop.coe_le_coe.2 le_top)).eventually (by norm_num)
  have hev : fderiv ℝ (F ∘ τ) =ᶠ[𝓝 y] fun z => (c z).comp (d z) := by
    filter_upwards [hτ.continuousAt.preimage_mem_nhds hevF, hevτ] with z hz hzt
    exact ((show ContDiffAt ℝ (1 : ℕ∞) F (τ z) from hz).differentiableAt
      (by norm_num)).hasFDerivAt.comp z (hzt.differentiableAt (by norm_num)).hasFDerivAt
      |>.fderiv
  have hc' : HasFDerivAt c ((fderiv ℝ (fderiv ℝ F) (τ y)).comp (fderiv ℝ τ y)) y :=
    hF'd.hasFDerivAt.comp y hτd.hasFDerivAt
  have hd' : HasFDerivAt d (fderiv ℝ (fderiv ℝ τ) y) y := hτ'd.hasFDerivAt
  have hmain := hc'.clm_comp hd'
  have hderiv : fderiv ℝ (fderiv ℝ (F ∘ τ)) y =
      (compL ℝ E E ℝ (c y)).comp (fderiv ℝ (fderiv ℝ τ) y) +
        ((compL ℝ E E ℝ).flip (d y)).comp
          ((fderiv ℝ (fderiv ℝ F) (τ y)).comp (fderiv ℝ τ y)) := by
    rw [hev.fderiv_eq]; exact hmain.fderiv
  rw [hderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, compL_apply,
    ContinuousLinearMap.flip_apply]
  ring

end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]

namespace LorentzSpacetime

variable (S : LorentzSpacetime E X)

/-- **The covariant Hessian of a scalar field in a chart**, from the real second derivative of the
chart representative and the chart's constructed Levi–Civita map. -/
noncomputable def hessChart (φ : ScalarField (E := E) (X := X)) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (S.metric e he).hessForm (φ.chartRep e) y

theorem hessChart_apply (φ : ScalarField (E := E) (X := X))
    (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y v w : E) :
    S.hessChart φ e he y v w =
      fderiv ℝ (fderiv ℝ (φ.chartRep e)) y v w -
        φ.dform e y ((S.metric e he).Γ y v w) :=
  (S.metric e he).hessForm_apply _ y v w

/-- Symmetry of the chart Hessian on the chart domain. -/
theorem hessChart_symm (φ : ScalarField (E := E) (X := X)) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) {y : E} (hy : y ∈ (S.metric e he).U) (v w : E) :
    S.hessChart φ e he y v w = S.hessChart φ e he y w v := by
  have hy' : y ∈ e.target := by rwa [S.domain] at hy
  exact (S.metric e he).hessForm_symm hy (φ.contDiffAt_chartRep he hy') v w

/-- **Chart transformation law of the covariant Hessian**: the chart Hessian is the pullback of the
other chart's Hessian by the transition Jacobian. -/
theorem hessChart_transition (φ : ScalarField (E := E) (X := X))
    {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    {y : E} (hy : y ∈ (transition e e').source) (v w : E) :
    S.hessChart φ e he y v w =
      S.hessChart φ e' he' (transition e e' y)
        (fderiv ℝ (transition e e') y v) (fderiv ℝ (transition e e') y w) := by
  set L := fderiv ℝ (transition e e') y
  have hτm : transition e e' y ∈ e'.target := by
    simpa [transition] using (transition e e').map_source hy |>.1
  have hF' : ContDiffAt ℝ (⊤ : ℕ∞) (φ.chartRep e') (transition e e' y) :=
    φ.contDiffAt_chartRep he' hτm
  have hτ : ContDiffAt ℝ (⊤ : ℕ∞) (transition e e') y := transition_contDiffAt he he' hy
  -- the chart representative is the composed one on a neighbourhood
  have heqfun : ∀ z ∈ (transition e e').source,
      φ.chartRep e =ᶠ[𝓝 z] (φ.chartRep e' ∘ transition e e') := by
    intro z hz
    filter_upwards [(transition e e').open_source.mem_nhds hz] with u hu
    simpa [ScalarField.chartRep, transition, OpenPartialHomeomorph.coe_trans,
      Function.comp_apply] using φ.value_transition hu
  have hD2 : fderiv ℝ (fderiv ℝ (φ.chartRep e)) y =
      fderiv ℝ (fderiv ℝ (φ.chartRep e' ∘ transition e e')) y := by
    have hfuneq : (fun z => fderiv ℝ (φ.chartRep e) z) =ᶠ[𝓝 y]
        (fun z => fderiv ℝ (φ.chartRep e' ∘ transition e e') z) := by
      filter_upwards [(transition e e').open_source.mem_nhds hy] with z hz
      exact (heqfun z hz).fderiv_eq
    exact hfuneq.fderiv_eq
  -- metric identity for `dφ`
  have hdform : φ.dform e y = (φ.dform e' (transition e e' y)).comp L :=
    φ.dform_compat he he' hy
  -- Christoffel transformation
  have hΓeq : (S.metric e he).Γ y = (S.transitionChart he he').pullback.Γ y :=
    (LorentzMetric.Γ_eq_of_eqOn (transition e e').open_source
      (S.transitionChart_pullback_g he he') hy).symm
  have hΓapply : L ((S.metric e he).Γ y v w) =
      fderiv ℝ (fderiv ℝ (transition e e')) y v w +
        (S.metric e' he').Γ (transition e e' y) (L v) (L w) := by
    rw [hΓeq]
    exact LorentzMetric.ChartMap.Γ_pullback_apply (C := S.transitionChart he he') hy v w
  rw [hessChart_apply, hessChart_apply, hD2]
  have hchain := LorentzMetric.fderiv_fderiv_comp (F := φ.chartRep e')
    (τ := transition e e') hF' hτ v w
  rw [hchain, hdform]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hΓapply, map_add]
  simp only [ScalarField.dform]
  ring

/-- **The wave operator in a chart**: `box_e F = tr_g(Hess F)`. -/
noncomputable def boxChart (φ : ScalarField (E := E) (X := X)) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (y : E) : ℝ :=
  (S.metric e he).traceG y (S.hessChart φ e he y)

/-- **The wave operator is chart independent**: it is the metric trace of a form transforming by
pullback, and the metric trace is pullback invariant. -/
theorem boxChart_transition (φ : ScalarField (E := E) (X := X))
    {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    {y : E} (hy : y ∈ (transition e e').source) :
    S.boxChart φ e he y = S.boxChart φ e' he' (transition e e' y) := by
  have hyU : y ∈ (S.metric e he).U := S.source_subset he he' hy
  have hyU' : transition e e' y ∈ (S.metric e' he').U := S.transition_mem_U he he' hy
  have hL : (fderiv ℝ (transition e e') y).IsInvertible := transition_isInvertible he he' hy
  have hG : ((S.metric e' he').g (transition e e' y)).IsInvertible :=
    (S.metric e' he').isInvertible hyU'
  have hhess : S.hessChart φ e he y =
      LorentzMetric.ChartMap.pullForm (S.hessChart φ e' he' (transition e e' y))
        (fderiv ℝ (transition e e') y) := by
    ext a b
    exact S.hessChart_transition φ he he' hy a b
  show LorentzMetric.formTrace ((S.metric e he).g y) (S.hessChart φ e he y) =
    LorentzMetric.formTrace ((S.metric e' he').g (transition e e' y))
      (S.hessChart φ e' he' (transition e e' y))
  rw [hhess, S.compat e he e' he' y hy]
  exact LorentzMetric.formTrace_pullForm _ _ hG hL

/-- **The globally defined wave operator**, read in the preferred chart.  Chart independence is
proved above, so this is a genuine scalar on the space. -/
noncomputable def box (φ : ScalarField (E := E) (X := X)) (x : X) : ℝ :=
  S.boxChart φ (chartAt E x) (chart_mem_atlas E x) (chartAt E x x)

@[simp] theorem box_chartAt (φ : ScalarField (E := E) (X := X)) (x : X) :
    S.box φ x = S.boxChart φ (chartAt E x) (chart_mem_atlas E x) (chartAt E x x) := rfl

/-- **The Klein–Gordon equation** `box φ = U′(φ)`, read in every chart at every domain point.
An explicit hypothesis, never derived from the Einstein equation. -/
def KleinGordon (φ : ScalarField (E := E) (X := X)) (U : ℝ → ℝ) : Prop :=
  ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y : E),
    y ∈ (S.metric e he).U → S.boxChart φ e he y = deriv U (φ.toFun (e.symm y))

/-- **The complete Einstein–Klein–Gordon system**: the full scalar EFE *and* the KG equation. -/
def EinsteinKGSystem (φ : ScalarField (E := E) (X := X)) (U : ℝ → ℝ) (κ Λ : ℝ) : Prop :=
  S.ScalarEinsteinEquation φ U κ Λ ∧ S.KleinGordon φ U

/-- The Einstein–Klein–Gordon system implies the scalar Einstein equation: the HP conclusions
consume **only** this part, never the Klein–Gordon equation. -/
theorem EinsteinKGSystem.scalarEinstein {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ}
    {κ Λ : ℝ} (h : S.EinsteinKGSystem φ U κ Λ) : S.ScalarEinsteinEquation φ U κ Λ := h.1

end LorentzSpacetime

end SingularityLab.Geometry
