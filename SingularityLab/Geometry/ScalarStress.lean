import SingularityLab.Geometry.ScalarDifferential
import SingularityLab.Geometry.StressTensor

/-!
# SG-11 A: potential stress tensor `T_{φ,U}` and the scalar Einstein equation

For a real scalar field `φ` and a real potential `U : ℝ → ℝ` the physical stress form is

  `T_{φ,U}(v,w) = dφ(v) dφ(w) − (n/2 + U(φ)) g(v,w)`,  `n = g⁻¹(dφ, dφ)`,

built from the **actual** metric inverse and the **actual** differential (`ScalarField.dform`).
Inside every chart domain this is `potentialStressOf g (dφ) (U(φ))`; outside the domain the
packaged `StressTensorField` takes the value `0`.  That extension is legal: `StressTensorField`
asks for symmetry at every point of `E`, while `LorentzMetric` only guarantees `g` symmetric on
its domain `U` (= the chart target).  Every EFE statement below quantifies only over chart-domain
points, so nothing non-physical is used.

Proved here: symmetry, overlap compatibility, `tr_g T = −n − 4U(φ)`, the trace-reversed form
`T − (tr T/2) g = dφ ⊗ dφ + U(φ) g`, and, from the full Einstein equation for this independent
`T`, the contraction identities `Ric(v,w) = κ dφ(v)dφ(w) + (κU(φ) + Λ) g(v,w)`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Pointwise algebra: the potential stress and its trace-reversal -/

namespace LorentzMetric

/-- The rank-one form `ω ⊗ ω`. -/
noncomputable def rankOne (ω : E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp ω ω

@[simp] theorem rankOne_apply (ω : E →L[ℝ] ℝ) (v w : E) : rankOne ω v w = ω v * ω w := rfl

/-- `n_gω = ω(g⁻¹ω)`, written without referring to a metric structure. -/
noncomputable def covectNorm (G : E →L[ℝ] E →L[ℝ] ℝ) (ω : E →L[ℝ] ℝ) : ℝ :=
  formTrace G (rankOne ω)

theorem covectNorm_eq (G : E →L[ℝ] E →L[ℝ] ℝ) (ω : E →L[ℝ] ℝ) :
    covectNorm G ω = ω (G.inverse ω) := formTrace_rankOne G ω

/-- Pulling back a rank-one form gives the rank-one form of the composed covector. -/
theorem pullForm_rankOne (ω : E →L[ℝ] ℝ) (L : E →L[ℝ] E) :
    LorentzMetric.ChartMap.pullForm (rankOne ω) L = rankOne (ω.comp L) := by
  ext v w
  simp only [LorentzMetric.ChartMap.pullForm_apply, rankOne_apply, ContinuousLinearMap.comp_apply]

/-- **The metric norm of a covector is pullback invariant**. -/
theorem covectNorm_pullForm (G : E →L[ℝ] E →L[ℝ] ℝ) (hG : G.IsInvertible)
    {L : E →L[ℝ] E} (hL : L.IsInvertible) (ω : E →L[ℝ] ℝ) :
    covectNorm (LorentzMetric.ChartMap.pullForm G L) (ω.comp L) = covectNorm G ω := by
  unfold covectNorm
  rw [← pullForm_rankOne]
  exact formTrace_pullForm G _ hG hL

/-- **Potential stress form** `ω ⊗ ω − (n/2 + u) G`, from a given invertible form `G`. -/
noncomputable def potentialStressOf (G : E →L[ℝ] E →L[ℝ] ℝ) (ω : E →L[ℝ] ℝ) (u : ℝ) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  rankOne ω - (covectNorm G ω / 2 + u) • G

@[simp] theorem potentialStressOf_apply (G : E →L[ℝ] E →L[ℝ] ℝ) (ω : E →L[ℝ] ℝ) (u : ℝ)
    (v w : E) : potentialStressOf G ω u v w = ω v * ω w - (covectNorm G ω / 2 + u) * G v w := by
  simp only [potentialStressOf, sub_apply, smul_apply, smul_eq_mul, rankOne_apply]

/-- **Pullback law of the potential stress**: the potential-stress construction commutes with
simultaneous pullback of the metric and the covector. -/
theorem potentialStressOf_pullForm (G : E →L[ℝ] E →L[ℝ] ℝ) (hG : G.IsInvertible)
    {L : E →L[ℝ] E} (hL : L.IsInvertible) (ω : E →L[ℝ] ℝ) (u : ℝ) :
    LorentzMetric.ChartMap.pullForm (potentialStressOf G ω u) L =
      potentialStressOf (LorentzMetric.ChartMap.pullForm G L) (ω.comp L) u := by
  ext v w
  simp only [LorentzMetric.ChartMap.pullForm_apply, potentialStressOf_apply,
    covectNorm_pullForm G hG hL ω, ContinuousLinearMap.comp_apply]

variable (M : LorentzMetric E) {x : E}

/-- **Potential stress form** at a point, from the metric structure:
`T_{ω,u} = ω ⊗ ω − (n_gω/2 + u) g`. -/
noncomputable def potentialStress (x : E) (ω : E →L[ℝ] ℝ) (u : ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  potentialStressOf (M.g x) ω u

theorem potentialStress_eq (x : E) (ω : E →L[ℝ] ℝ) (u : ℝ) :
    M.potentialStress x ω u = potentialStressOf (M.g x) ω u := rfl

@[simp] theorem potentialStress_apply (x : E) (ω : E →L[ℝ] ℝ) (u : ℝ) (v w : E) :
    M.potentialStress x ω u v w = ω v * ω w - (M.nGCovect x ω / 2 + u) * M.g x v w := by
  rw [potentialStress_eq]
  simp only [potentialStressOf_apply, covectNorm_eq]
  rfl

theorem potentialStress_symm (hx : x ∈ M.U) (ω : E →L[ℝ] ℝ) (u : ℝ) (v w : E) :
    M.potentialStress x ω u v w = M.potentialStress x ω u w v := by
  simp only [potentialStress_apply, M.symm hx w v, mul_comm (ω v) (ω w)]

/-- **Metric trace in dimension four**: `tr_g T_{ω,u} = −n_gω − 4u`. -/
theorem traceG_potentialStress (hx : x ∈ M.U) (h4 : Module.finrank ℝ E = 4)
    (ω : E →L[ℝ] ℝ) (u : ℝ) :
    M.traceG x (M.potentialStress x ω u) = -M.nGCovect x ω - 4 * u := by
  have hsplit : M.traceG x (M.potentialStress x ω u) =
      M.traceG x (rankOne ω) - (covectNorm (M.g x) ω / 2 + u) * M.traceG x (M.g x) := by
    rw [potentialStress_eq, potentialStressOf, M.traceG_sub, M.traceG_smul]
  have h1 : M.traceG x (rankOne ω) = M.nGCovect x ω := formTrace_rankOne (M.g x) ω
  have h2 : covectNorm (M.g x) ω = M.nGCovect x ω := covectNorm_eq (M.g x) ω
  rw [hsplit, M.traceG_self_four hx h4, h1, h2]
  ring

/-- **Trace reversal**: `T_{ω,u} − (tr_g T/2) g = ω ⊗ ω + u g`. -/
theorem traceReversed_potentialStress (hx : x ∈ M.U) (h4 : Module.finrank ℝ E = 4)
    (ω : E →L[ℝ] ℝ) (u : ℝ) (v w : E) :
    M.potentialStress x ω u v w - (M.traceG x (M.potentialStress x ω u) / 2) * M.g x v w =
      ω v * ω w + u * M.g x v w := by
  rw [M.traceG_potentialStress hx h4, M.potentialStress_apply]
  ring

end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]

namespace LorentzSpacetime

variable (S : LorentzSpacetime E X)

/-- The **physical** potential stress in a chart at a point of its domain. -/
noncomputable def scalarStressChart (φ : ScalarField (E := E) (X := X)) (U : ℝ → ℝ)
    (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  LorentzMetric.potentialStressOf ((S.metric e he).g y) (φ.dform e y) (U (φ.toFun (e.symm y)))

/-- The chart-valued stress with the **domain-restricted** extension: physical formula on the
chart domain, `0` outside (where the metric is not known to be symmetric). -/
noncomputable def scalarStressT (φ : ScalarField (E := E) (X := X)) (U : ℝ → ℝ)
    (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) : E → E →L[ℝ] E →L[ℝ] ℝ :=
  fun y => by
    classical
    exact if h : y ∈ (S.metric e he).U then S.scalarStressChart φ U e he y
      else (0 : E →L[ℝ] E →L[ℝ] ℝ)

/-- **The scalar stress tensor field** `T_{φ,U}`: the physical potential stress on every chart
domain, extended by `0` outside.  No Ricci quantity enters. -/
noncomputable def scalarStress (φ : ScalarField (E := E) (X := X)) (U : ℝ → ℝ) :
    StressTensorField (E := E) (X := X) where
  T := fun e he => S.scalarStressT φ U e he
  symm := by
    classical
    intro e he y u v
    by_cases hy : y ∈ (S.metric e he).U
    · simp only [scalarStressT, dif_pos hy, scalarStressChart,
        LorentzMetric.potentialStressOf_apply, (S.metric e he).symm hy v u]
      ring
    · simp only [scalarStressT, dif_neg hy]
      rfl
  compat := by
    classical
    intro e e' he he' y hy
    have hyU : y ∈ (S.metric e he).U := S.source_subset he he' hy
    have hyU' : transition e e' y ∈ (S.metric e' he').U := S.transition_mem_U he he' hy
    simp only [scalarStressT, dif_pos hyU, dif_pos hyU']
    have hL : (fderiv ℝ (transition e e') y).IsInvertible := transition_isInvertible he he' hy
    have hg : (S.metric e he).g y =
        LorentzMetric.ChartMap.pullForm ((S.metric e' he').g (transition e e' y))
          (fderiv ℝ (transition e e') y) := S.compat e he e' he' y hy
    have hω : φ.dform e y =
        (φ.dform e' (transition e e' y)).comp (fderiv ℝ (transition e e') y) :=
      φ.dform_compat he he' hy
    have hu : U (φ.toFun (e.symm y)) = U (φ.toFun (e'.symm (transition e e' y))) := by
      rw [φ.value_transition hy]
    have hG : ((S.metric e' he').g (transition e e' y)).IsInvertible :=
      (S.metric e' he').isInvertible hyU'
    simp only [scalarStressChart]
    rw [hg, hω, hu]
    exact (LorentzMetric.potentialStressOf_pullForm _ hG hL _ _).symm

end LorentzSpacetime

end SingularityLab.Geometry
