import SingularityLab.Geometry.BounceWindowCurvature
import SingularityLab.Geometry.NullHalfAverage
import SingularityLab.Geometry.P07PlusSpec

/-!
# Actual spacetime on the open bounce-window domain

The topology is the actual subtype topology and the singleton atlas is
constructed from its actual open inclusion.  No chart equality is assumed.  No chronology,
connectedness, causal completeness, complete-test nonemptiness, genericity, trapping or
timelike average is asserted by this construction.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry.BounceWindow

open Set Filter Topology ContinuousLinearMap
open Minkowski (E4 ev)
open Flrw (sdot)

def Window := {z : E4 // z ∈ windowDomain}

instance windowCoe : Coe Window E4 := ⟨Subtype.val⟩

instance windowTopologicalSpace : TopologicalSpace Window :=
  inferInstanceAs (TopologicalSpace {z : E4 // z ∈ windowDomain})

instance windowT2Space : T2Space Window :=
  inferInstanceAs (T2Space {z : E4 // z ∈ windowDomain})

instance windowSecondCountable : SecondCountableTopology Window :=
  inferInstanceAs (SecondCountableTopology {z : E4 // z ∈ windowDomain})

theorem zero_mem_windowDomain : (0 : E4) ∈ windowDomain := by
  norm_num [windowDomain, windowTime]

def origin : Window := ⟨0, zero_mem_windowDomain⟩

instance windowNonempty : Nonempty Window := ⟨origin⟩

theorem windowVal_isOpenEmbedding :
    IsOpenEmbedding (Subtype.val : Window → E4) :=
  isOpen_windowDomain.isOpenEmbedding_subtypeVal

noncomputable def windowChart : OpenPartialHomeomorph Window E4 :=
  windowVal_isOpenEmbedding.toOpenPartialHomeomorph (Subtype.val : Window → E4)

theorem windowChart_apply (x : Window) : windowChart x = (x : E4) := rfl

theorem windowChart_source : windowChart.source = univ := rfl

theorem windowChart_target : windowChart.target = windowDomain := by
  rw [← windowChart.image_source_eq_target, windowChart_source, Set.image_univ]
  change Set.range (Subtype.val : Window → E4) = windowDomain
  exact Subtype.range_coe

noncomputable instance windowChartedSpace : ChartedSpace E4 Window :=
  windowChart.singletonChartedSpace windowChart_source

noncomputable instance windowHasGroupoid :
    HasGroupoid Window
      (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E4)) :=
  windowChart.singleton_hasGroupoid windowChart_source _

theorem windowChart_mem_atlas : windowChart ∈ atlas E4 Window := by
  exact mem_singleton _

theorem windowAtlas_eq (e : OpenPartialHomeomorph Window E4) (he : e ∈ atlas E4 Window) :
    e = windowChart :=
  windowChart.singletonChartedSpace_mem_atlas_eq windowChart_source e he

theorem windowChartAt_eq (x : Window) : chartAt E4 x = windowChart := rfl

theorem windowChartAt_apply (x y : Window) : chartAt E4 x y = (y : E4) := rfl

theorem self_transition_source :
    (transition windowChart windowChart).source = windowDomain := by
  change windowChart.target ∩ windowChart.symm ⁻¹' windowChart.source = windowDomain
  rw [windowChart_source, preimage_univ, inter_univ, windowChart_target]

theorem self_transition_apply {y : E4} (hy : y ∈ windowDomain) :
    transition windowChart windowChart y = y := by
  change windowChart (windowChart.symm y) = y
  exact windowChart.right_inv (by rwa [windowChart_target])

theorem self_transition_fderiv {y : E4} (hy : y ∈ windowDomain) :
    fderiv ℝ (transition windowChart windowChart) y = ContinuousLinearMap.id ℝ E4 := by
  have h : (transition windowChart windowChart : E4 → E4) =ᶠ[𝓝 y] id := by
    filter_upwards [isOpen_windowDomain.mem_nhds hy] with z hz
    exact self_transition_apply hz
  rw [h.fderiv_eq, fderiv_id]

/-- The same actual metric, now read in the actual global chart of its open domain. -/
noncomputable def spacetime : LorentzSpacetime E4 Window where
  metric := fun _ _ => metric
  domain := fun e he => by
    rw [windowAtlas_eq e he]
    exact windowChart_target.symm
  compat := fun e he e' he' y hy => by
    rw [windowAtlas_eq e he, windowAtlas_eq e' he'] at hy ⊢
    have hyU : y ∈ windowDomain := by rwa [self_transition_source] at hy
    rw [self_transition_apply hyU, self_transition_fderiv hyU]
    ext u v
    simp
  timeField := fun _ _ _ => ev 0
  timeField_timelike := fun _ _ y _ => by
    rw [g_time_time]
    norm_num
  timeField_cont := fun _ _ => continuous_const.continuousOn
  timeField_compat := fun e he e' he' y hy => by
    rw [windowAtlas_eq e he, windowAtlas_eq e' he'] at hy ⊢
    have hyU : y ∈ windowDomain := by rwa [self_transition_source] at hy
    rw [self_transition_apply hyU, self_transition_fderiv hyU]
    change metric.g y (ev 0) (ev 0) < 0
    rw [g_time_time]
    norm_num

theorem spacetime_metric (e : OpenPartialHomeomorph Window E4) (he : e ∈ atlas E4 Window) :
    spacetime.metric e he = metric := rfl

theorem spacetime_met (x : Window) : spacetime.met x = metric := rfl

theorem spacetime_g (x : Window) (u v : E4) :
    (spacetime.met x).g (chartAt E4 x x) u v = g (x : E4) u v := rfl

theorem spacetime_ricci (x : Window) (u v : E4) :
    (spacetime.met x).ricci (chartAt E4 x x) u v = metric.ricci (x : E4) u v := rfl

theorem spacetime_timeAt (x : Window) : spacetime.timeAt x = ev 0 := rfl

theorem spacetime_isFutureVec_iff (x : Window) (v : E4) :
    spacetime.IsFutureVec x v ↔ 0 < v 0 := by
  change (spacetime.met x).g (chartAt E4 x x) (spacetime.timeAt x) v < 0 ↔ _
  rw [spacetime_g, spacetime_timeAt, g_apply]
  simp [ev, sdot]

theorem spacetime_nullRicciConvergence : spacetime.NullRicciConvergence := by
  intro x v _ hnull
  rw [spacetime_g] at hnull
  rw [spacetime_ricci]
  exact ricci_null_nonneg x.2 v hnull

/-- Exact frozen all-start, both-direction null average condition; no curve-existence claim. -/
theorem spacetime_nullHalfLinePlateauAverage : spacetime.NullHalfLinePlateauAverage :=
  spacetime_nullRicciConvergence.nullHalfLinePlateauAverage

theorem spacetime_geodesic_iff {G : ℝ → Window} {I : Set ℝ} :
    spacetime.IsSpacetimeGeodesic G I ↔
      metric.IsGeodesic (fun s => (G s : E4)) I := by
  constructor
  · intro h
    simpa only [spacetime_metric, windowChart_apply] using
      (LorentzSpacetime.IsSpacetimeGeodesic.chart spacetime h windowChart_mem_atlas
        h.1 h.2.1 h.2.2.1 subset_rfl (fun _ _ => by rw [windowChart_source]; exact mem_univ _))
  · intro h
    refine ⟨h.isOpen, h.isPreconnected, h.nonempty, fun t ht =>
      ⟨windowChart, windowChart_mem_atlas, I, ht, subset_rfl, ?_, ?_⟩⟩
    · intro s _
      rw [windowChart_source]
      exact mem_univ _
    · simpa only [spacetime_metric, windowChart_apply] using h

theorem spacetime_vel (G : ℝ → Window) (s : ℝ) :
    vel (E := E4) G s = deriv (fun u => (G u : E4)) s := rfl

theorem spacetime_ricA (G : ℝ → Window) (s : ℝ) :
    spacetime.ricA G s = metric.ricci (G s : E4)
      (deriv (fun u => (G u : E4)) s) (deriv (fun u => (G u : E4)) s) := rfl

/-- Full timelike/null pointwise convergence fails at an actual point of this same spacetime.
This is not a complete-test, H, New, or compensated-witness theorem. -/
theorem spacetime_not_ricciConvergence : ¬ spacetime.RicciConvergence := by
  intro h
  have ht : spacetime.TCone origin (ev 0) := by
    constructor
    · change metric.g (0 : E4) (ev 0) (ev 0) < 0
      rw [g_time_time]
      norm_num
    · apply (spacetime_isFutureVec_iff origin (ev 0)).mpr
      simp [ev]
  have hn := h origin (ev 0) ht.cCone
  rw [spacetime_ricci] at hn
  have hr : metric.ricci (origin : E4) (ev 0) (ev 0) = -3 :=
    ricci_unit_at_bounce origin.2 (ev 0) rfl (g_time_time 0)
  rw [hr] at hn
  norm_num at hn

theorem spacetime_not_oldFixed : ¬ P07PlusSpec.OldFixed spacetime :=
  spacetime_not_ricciConvergence

end SingularityLab.Geometry.BounceWindow
