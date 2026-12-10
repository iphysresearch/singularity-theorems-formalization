import SingularityLab.Geometry.RadialWarpAugmentedLocalWindow
import SingularityLab.Geometry.OpenMetricCoordinates
import SingularityLab.Geometry.C2AlongBridge

/-! Actual canonical null line and two actual parallel screen fields define the augmented reference trajectory and a common finite-window family. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented
open Set MatrixODE ControlProfile
open Minkowski (E4)

private theorem actualParentNonempty : Nonempty (OpenMetric.Carrier metric) := ⟨nullLine 0⟩
attribute [local instance] actualParentNonempty

theorem canonical_raw_geodesic :
    metric.IsGeodesic (fun s => (nullLine s : E4)) univ :=
  (Tube.spacetime_geodesic_iff collarWarp_contDiff collarWarp_pos Q_contDiff L_contDiff).mp
    nullLine_test.1

/-- The ACTUAL metric parallel-IVP fields give the actual coordinate equations.
Whole rep/velocity dictionary is the already proved OpenMetric equivalence. -/
theorem canonical_screen_ode (i : Fin 2) (s : ℝ) :
    HasDerivAt (nullScreenField collarWarp collarWarp_contDiff warpLower i)
      (-metric.Γ (nullLine s : E4) (deriv (fun r => (nullLine r : E4)) s)
        (nullScreenField collarWarp collarWarp_contDiff warpLower i s)) s := by
  have hP : spacetime.IsParallelAlong nullLine
      (nullScreenField collarWarp collarWarp_contDiff warpLower i) univ :=
    (spacetime.toC2_isParallelAlong_iff _ _ _).mp (nullLine_nullFrame.parallel i)
  have hh := (OpenMetric.spacetime_parallelAt_iff metric timeVector
    (Tube.metric_time_cont collarWarp collarWarp_contDiff collarWarp_pos Q L Q_contDiff L_contDiff)
    (fun _ hz => Tube.metric_time_timelike collarWarp_contDiff collarWarp_pos Q_contDiff L_contDiff hz)
    nullLine (nullScreenField collarWarp collarWarp_contDiff warpLower i) s).mp (hP s (mem_univ s))
  exact hh.1.hasDerivAt.congr_deriv (eq_neg_iff_add_eq_zero.mpr hh.2)

noncomputable def canonical : ℝ → State :=
  pack (fun s => (nullLine s : E4))
    (nullScreenField collarWarp collarWarp_contDiff warpLower 0)
    (nullScreenField collarWarp collarWarp_contDiff warpLower 1)

theorem canonical_mem_domain (s : ℝ) : canonical s ∈ stateDomain :=
  pack_mem_domain canonical_raw_geodesic (mem_univ s)

theorem canonical_hasDerivAt (s : ℝ) : HasDerivAt canonical (field (canonical s)) s :=
  pack_hasDerivAt canonical_raw_geodesic (fun s _ => canonical_screen_ode 0 s)
    (fun s _ => canonical_screen_ode 1 s) (mem_univ s)

/-- The requested entire [0,L+11] lies STRICTLY INSIDE this actual common window.
This proves existence of nearby ACTUAL geodesic/parallel trajectories without
claiming unproved joint-window continuity or matrix negativity. -/
theorem canonical_common_window_family :
    ∃ V : Set State, IsOpen V ∧ canonical 0 ∈ V ∧ V ⊆ stateDomain ∧
      ∃ σ : State → ℝ → State,
        (∀ q ∈ V, σ q 0 = q ∧
          (∀ t ∈ Icc (-1 : ℝ) (pulseLength+12), σ q t ∈ stateDomain) ∧
          ∀ t ∈ Ioo (-1 : ℝ) (pulseLength+12), HasDerivAt (σ q) (field (σ q t)) t) ∧
        (∀ t ∈ Icc (-1 : ℝ) (pulseLength+12),
          ContDiffAt ℝ (⊤ : ℕ∞) (fun q => σ q t) (canonical 0)) ∧
        (∀ t ∈ Icc (-1 : ℝ) (pulseLength+12), σ (canonical 0) t = canonical t) := by
  exact exists_common_window_family (by norm_num : (-1 : ℝ) < 0)
    (by unfold pulseLength; nlinarith [Real.pi_pos])
    (fun t _ => canonical_hasDerivAt t) (fun t _ => canonical_mem_domain t)

end SingularityLab.Geometry.RadialWarp.ControlledTube.Augmented
