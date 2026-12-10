import SingularityLab.Geometry.Spacetime

/-! An actual spacetime on the subtype of a nonempty open metric domain.
The inclusion chart has target exactly M.U. No connectivity, causal, geodesic,
or completeness property is supplied by this atlas construction. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.OpenMetric
open Set Filter Topology ContinuousLinearMap Manifold
open Minkowski (E4)

def Carrier (M : LorentzMetric E4) := {z : E4 // z ∈ M.U}
instance carrierCoe (M : LorentzMetric E4) : CoeOut (Carrier M) E4 := ⟨Subtype.val⟩
instance carrierTopology (M : LorentzMetric E4) : TopologicalSpace (Carrier M) :=
  inferInstanceAs (TopologicalSpace {z : E4 // z ∈ M.U})
instance carrierT2 (M : LorentzMetric E4) : T2Space (Carrier M) :=
  inferInstanceAs (T2Space {z : E4 // z ∈ M.U})
instance carrierSecondCountable (M : LorentzMetric E4) : SecondCountableTopology (Carrier M) :=
  inferInstanceAs (SecondCountableTopology {z : E4 // z ∈ M.U})

variable (M : LorentzMetric E4) [Nonempty (Carrier M)]

theorem val_isOpenEmbedding : IsOpenEmbedding (Subtype.val : Carrier M → E4) :=
  M.isOpen_U.isOpenEmbedding_subtypeVal
noncomputable def chart : OpenPartialHomeomorph (Carrier M) E4 :=
  (val_isOpenEmbedding M).toOpenPartialHomeomorph (Subtype.val : Carrier M → E4)
theorem chart_apply (x : Carrier M) : chart M x = (x : E4) := rfl
theorem chart_source : (chart M).source = univ := rfl
theorem chart_target : (chart M).target = M.U := by
  rw [← (chart M).image_source_eq_target, chart_source, Set.image_univ]
  change Set.range (Subtype.val : Carrier M → E4) = M.U
  exact Subtype.range_coe
noncomputable instance carrierChartedSpace : ChartedSpace E4 (Carrier M) :=
  (chart M).singletonChartedSpace (chart_source M)
noncomputable instance carrierHasGroupoid :
    HasGroupoid (Carrier M) (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E4)) :=
  (chart M).singleton_hasGroupoid (chart_source M) _
theorem chart_mem_atlas : chart M ∈ atlas E4 (Carrier M) := mem_singleton _
theorem atlas_eq (e : OpenPartialHomeomorph (Carrier M) E4) (he : e ∈ atlas E4 (Carrier M)) :
    e = chart M := (chart M).singletonChartedSpace_mem_atlas_eq (chart_source M) e he
theorem chartAt_eq (x : Carrier M) : chartAt E4 x = chart M := rfl
theorem chartAt_apply (x y : Carrier M) : chartAt E4 x y = (y : E4) := rfl
theorem self_source : (transition (chart M) (chart M)).source = M.U := by
  change (chart M).target ∩ (chart M).symm ⁻¹' (chart M).source = M.U
  rw [chart_source, preimage_univ, inter_univ, chart_target]
theorem self_apply {y : E4} (hy : y ∈ M.U) : transition (chart M) (chart M) y = y := by
  change chart M ((chart M).symm y) = y
  exact (chart M).right_inv (by rwa [chart_target])
theorem self_fderiv {y : E4} (hy : y ∈ M.U) :
    fderiv ℝ (transition (chart M) (chart M)) y = ContinuousLinearMap.id ℝ E4 := by
  have he : (transition (chart M) (chart M) : E4 → E4) =ᶠ[𝓝 y] id := by
    filter_upwards [M.isOpen_U.mem_nhds hy] with z hz
    exact self_apply M hz
  rw [he.fderiv_eq, fderiv_id]

noncomputable def spacetime (T : E4 → E4) (hTc : ContinuousOn T M.U)
    (hTt : ∀ y ∈ M.U, M.g y (T y) (T y) < 0) : LorentzSpacetime E4 (Carrier M) where
  metric := fun _ _ => M
  domain := fun e he => by rw [atlas_eq M e he]; exact (chart_target M).symm
  compat := fun e he e' he' y hy => by
    rw [atlas_eq M e he, atlas_eq M e' he'] at hy ⊢
    have hyU : y ∈ M.U := by rwa [self_source] at hy
    rw [self_apply M hyU, self_fderiv M hyU]
    ext u v
    simp
  timeField := fun _ _ => T
  timeField_timelike := fun e he y hy => by
    have hyU : y ∈ M.U := by rwa [atlas_eq M e he, chart_target] at hy
    exact hTt y hyU
  timeField_cont := fun e he => by rw [atlas_eq M e he, chart_target]; exact hTc
  timeField_compat := fun e he e' he' y hy => by
    rw [atlas_eq M e he, atlas_eq M e' he'] at hy ⊢
    have hyU : y ∈ M.U := by rwa [self_source] at hy
    rw [self_apply M hyU, self_fderiv M hyU]
    exact hTt y hyU

theorem spacetime_metric (T : E4 → E4) (hTc : ContinuousOn T M.U)
    (hTt : ∀ y ∈ M.U, M.g y (T y) (T y) < 0)
    (e : OpenPartialHomeomorph (Carrier M) E4) (he : e ∈ atlas E4 (Carrier M)) :
    (spacetime M T hTc hTt).metric e he = M := rfl

end SingularityLab.Geometry.OpenMetric
