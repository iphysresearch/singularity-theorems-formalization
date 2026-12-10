import SingularityLab.Geometry.RadialWarpMetric
import SingularityLab.Geometry.Causal
import Mathlib.Analysis.Normed.Module.Connected

/-! The actual open punctured carrier and its singleton atlas, with the
same constructed radial warp metric and its actual radial time field. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set Filter Topology ContinuousLinearMap
open Minkowski (E4 ev)

/- Actual open-subtype chart, copied structurally from BounceWindowSpacetime.
The carrier is punctured E4, not an unconstructed global R × S3 chart. -/
def Carrier := {z : E4 // z ∈ domain}
instance carrierCoe : Coe Carrier E4 := ⟨Subtype.val⟩
instance carrierTopology : TopologicalSpace Carrier :=
  inferInstanceAs (TopologicalSpace {z : E4 // z ∈ domain})
instance carrierT2 : T2Space Carrier :=
  inferInstanceAs (T2Space {z : E4 // z ∈ domain})
instance carrierSecondCountable : SecondCountableTopology Carrier :=
  inferInstanceAs (SecondCountableTopology {z : E4 // z ∈ domain})
theorem ev0_mem_domain : (ev 0 : E4) ∈ domain := by
  apply (mem_domain_iff_ne_zero _).mpr
  intro h
  have h0 := congrFun h 0
  norm_num [ev, Pi.single_apply] at h0
def point : Carrier := ⟨ev 0, ev0_mem_domain⟩
instance carrierNonempty : Nonempty Carrier := ⟨point⟩

theorem domain_eq_compl_zero : domain = ({(0 : E4)} : Set E4)ᶜ := by
  ext z
  simp only [mem_domain_iff_ne_zero, mem_compl_iff, mem_singleton_iff]
theorem isPathConnected_domain : IsPathConnected domain := by
  rw [domain_eq_compl_zero]
  apply isPathConnected_compl_singleton_of_one_lt_rank
  rw [← Module.finrank_eq_rank, Minkowski.finrank_E4]
  norm_num
instance carrierPathConnected : PathConnectedSpace Carrier :=
  isPathConnected_iff_pathConnectedSpace.mp isPathConnected_domain

theorem val_isOpenEmbedding : IsOpenEmbedding (Subtype.val : Carrier → E4) :=
  isOpen_domain.isOpenEmbedding_subtypeVal
noncomputable def chart : OpenPartialHomeomorph Carrier E4 :=
  val_isOpenEmbedding.toOpenPartialHomeomorph (Subtype.val : Carrier → E4)
theorem chart_apply (x : Carrier) : chart x = (x : E4) := rfl
theorem chart_source : chart.source = univ := rfl
theorem chart_target : chart.target = domain := by
  rw [← chart.image_source_eq_target, chart_source, Set.image_univ]
  change Set.range (Subtype.val : Carrier → E4) = domain
  exact Subtype.range_coe
noncomputable instance carrierChartedSpace : ChartedSpace E4 Carrier :=
  chart.singletonChartedSpace chart_source
noncomputable instance carrierHasGroupoid :
    HasGroupoid Carrier (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E4)) :=
  chart.singleton_hasGroupoid chart_source _
theorem chart_mem_atlas : chart ∈ atlas E4 Carrier := by
  exact mem_singleton _
theorem atlas_eq (e : OpenPartialHomeomorph Carrier E4) (he : e ∈ atlas E4 Carrier) :
    e = chart := chart.singletonChartedSpace_mem_atlas_eq chart_source e he
theorem chartAt_eq (x : Carrier) : chartAt E4 x = chart := rfl
theorem chartAt_apply (x y : Carrier) : chartAt E4 x y = (y : E4) := rfl
theorem self_source : (transition chart chart).source = domain := by
  change chart.target ∩ chart.symm ⁻¹' chart.source = domain
  rw [chart_source, preimage_univ, inter_univ, chart_target]
theorem self_apply {y : E4} (hy : y ∈ domain) : transition chart chart y = y := by
  change chart (chart.symm y) = y
  exact chart.right_inv (by rwa [chart_target])
theorem self_fderiv {y : E4} (hy : y ∈ domain) :
    fderiv ℝ (transition chart chart) y = ContinuousLinearMap.id ℝ E4 := by
  have he : (transition chart chart : E4 → E4) =ᶠ[𝓝 y] id := by
    filter_upwards [isOpen_domain.mem_nhds hy] with z hz
    exact self_apply hz
  rw [he.fderiv_eq, fderiv_id]

noncomputable def spacetime (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) : LorentzSpacetime E4 Carrier where
  metric := fun _ _ => metric a ha hpos
  domain := fun e he => by
    rw [atlas_eq e he]
    exact chart_target.symm
  compat := fun e he e' he' y hy => by
    rw [atlas_eq e he, atlas_eq e' he'] at hy ⊢
    have hyU : y ∈ domain := by rwa [self_source] at hy
    rw [self_apply hyU, self_fderiv hyU]
    ext u v
    simp
  timeField := fun _ _ => timeVector
  timeField_timelike := fun e he y hy => by
    have hyU : y ∈ domain := by rwa [atlas_eq e he, chart_target] at hy
    change g a y (timeVector y) (timeVector y) < 0
    rw [g_time_time a y hyU]
    norm_num
  timeField_cont := fun e he => by
    rw [atlas_eq e he, chart_target]
    exact continuous_id.continuousOn
  timeField_compat := fun e he e' he' y hy => by
    rw [atlas_eq e he, atlas_eq e' he'] at hy ⊢
    have hyU : y ∈ domain := by rwa [self_source] at hy
    rw [self_apply hyU, self_fderiv hyU]
    change g a y (timeVector y) (timeVector y) < 0
    rw [g_time_time a y hyU]
    norm_num

theorem spacetime_g (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) (x : Carrier) (V W : E4) :
    ((spacetime a ha hpos).met x).g (chartAt E4 x x) V W = g a (x : E4) V W := rfl
theorem spacetime_timeAt (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) (x : Carrier) :
    (spacetime a ha hpos).timeAt x = (x : E4) := rfl

end SingularityLab.Geometry.RadialWarp
