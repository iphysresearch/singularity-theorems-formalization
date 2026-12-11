import SingularityLab.Geometry.C2NullDirectionTransition
import SingularityLab.Geometry.C2EmbeddedTangent

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology SG32Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- Unit future null normals to the displayed tangent plane in one actual atlas chart. -/
def c2ChartNormalFiber (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X)
    (x : X) (T : (Fin 2 → ℝ) →L[ℝ] E) : Set E :=
  {v | ‖v‖ = 1 ∧ (S.metric e he).g (e x) v v = 0 ∧
    (∀ w, (S.metric e he).g (e x) v (T w) = 0) ∧
    (S.metric e he).g (e x) (S.timeField e he (e x)) v < 0}

variable {S}

/-- Actual tangent transport and explicit norm renormalization preserve nullness, normality,
and time orientation. The source and target time fields need only the proved cone compatibility.
-/
theorem c2UnitChartTransport_mem_normalFiber {e e' : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (he' : e' ∈ atlas E X) {x : X}
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) {T : (Fin 2 → ℝ) →L[ℝ] E} {v : E}
    (hv : v ∈ S.c2ChartNormalFiber e he x T) :
    c2UnitChartTransport e e' x v ∈
      S.c2ChartNormalFiber e' he' x ((trD e e' x).comp T) := by
  obtain ⟨hnorm, hnull, hnormal, hfuture⟩ := hv
  let L := trD e e' x
  let b := (S.metric e' he').g (e' x)
  let Te := S.timeField e he (e x)
  let Te' := S.timeField e' he' (e' x)
  have hv0 : v ≠ 0 := ne_zero_of_norm_ne_zero (by rw [hnorm]; exact one_ne_zero)
  have hLv0 : L v ≠ 0 := by
    intro h
    apply hv0
    apply trD_injective he he' hx hx'
    simpa only [map_zero] using h
  have hLvnull : b (L v) (L v) = 0 := by
    rw [← S.g_trD he he' hx hx']
    exact hnull
  have hLt : b (L Te) (L Te) < 0 := by
    rw [← S.g_trD he he' hx hx']
    exact S.timeField_timelike e he _ (e.map_source hx)
  have htargetT : b Te' Te' < 0 := S.timeField_timelike e' he' _ (e'.map_source hx')
  have hTf : b Te' (L Te) < 0 := by
    have h := S.timeField_compat e he e' he' (e x) (mem_transition_source hx hx')
    rw [transition_apply_chart hx] at h
    exact h
  have hLf : b (L Te) (L v) < 0 := by
    rw [← S.g_trD he he' hx hx']
    exact hfuture
  have hb := (S.metric e' he').lorentz _ (by rw [S.domain]; exact e'.map_source hx')
  have hfuture' : b Te' (L v) < 0 :=
    cone_same_C2 hb hLt htargetT (by rw [hb.symm]; exact hTf) hLvnull.le hLv0 hLf
  have ha : 0 < ‖L v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hLv0)
  refine ⟨c2UnitDirection_norm hLv0, ?_, ?_, ?_⟩
  · change b (‖L v‖⁻¹ • L v) (‖L v‖⁻¹ • L v) = 0
    simp only [map_smul, _root_.smul_apply, smul_eq_mul, hLvnull, mul_zero]
  · intro w
    change b (‖L v‖⁻¹ • L v) (L (T w)) = 0
    rw [map_smul, _root_.smul_apply, smul_eq_mul, ← S.g_trD he he' hx hx', hnormal w, mul_zero]
  · change b Te' (‖L v‖⁻¹ • L v) < 0
    rw [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg ha hfuture'

/-- Equality of the actual unordered fibers under atlas transport. -/
theorem c2UnitChartTransport_image_normalFiber {e e' : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (he' : e' ∈ atlas E X) {x : X}
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) (T : (Fin 2 → ℝ) →L[ℝ] E) :
    (c2UnitChartTransport e e' x) '' S.c2ChartNormalFiber e he x T =
      S.c2ChartNormalFiber e' he' x ((trD e e' x).comp T) := by
  apply Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact c2UnitChartTransport_mem_normalFiber he he' hx hx' hv
  · intro v hv
    have hback := c2UnitChartTransport_mem_normalFiber he' he hx' hx hv
    have hcomp : (trD e' e x).comp ((trD e e' x).comp T) = T := by
      rw [← ContinuousLinearMap.comp_assoc, trD_comp he he' he hx hx' hx, trD_self hx,
        ContinuousLinearMap.id_comp]
    rw [hcomp] at hback
    exact ⟨_, hback, c2UnitChartTransport_inverse he' he hx' hx hv.1⟩

/-- The two selected rays describe the full actual normalized normal fiber in every atlas
chart containing their base point; no ordering of branches is retained. -/
theorem C2SelectedFutureNullPair.chart_unit_pair (P : C2SelectedFutureNullPair S)
    (hdim : Module.finrank ℝ E = 4) {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (hx : P.σ P.u₀ ∈ e.source) :
    S.c2ChartNormalFiber e he (P.σ P.u₀)
      ((trD (chartAt E (P.σ P.u₀)) e (P.σ P.u₀)).comp
        (fderiv ℝ (surfRead (E := E) P.σ P.u₀) P.u₀)) =
      {c2UnitChartTransport (chartAt E (P.σ P.u₀)) e (P.σ P.u₀) P.unitPlus,
       c2UnitChartTransport (chartAt E (P.σ P.u₀)) e (P.σ P.u₀) P.unitMinus} := by
  rw [← c2UnitChartTransport_image_normalFiber (chart_mem_atlas E (P.σ P.u₀)) he
    (mem_chart_source E (P.σ P.u₀)) hx]
  change (c2UnitChartTransport (chartAt E (P.σ P.u₀)) e (P.σ P.u₀)) ''
    P.unitFutureNormalFiber = _
  rw [P.unitFutureNormalFiber_eq_pair hdim, Set.image_pair]

end LorentzSpacetimeC2
end SingularityLab.Geometry
