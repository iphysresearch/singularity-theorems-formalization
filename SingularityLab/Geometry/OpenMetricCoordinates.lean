import SingularityLab.Geometry.OpenMetricSpacetime
import SingularityLab.Geometry.AlongODE
import SingularityLab.Geometry.Causal

/-! Exact coordinate dictionaries on the same nonempty open subtype.
The geodesic equivalence retains its actual parameter interval I. Whole-function
representative equality is proved before differentiating representatives. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.OpenMetric
open Set Filter Topology ContinuousLinearMap Manifold
open Minkowski (E4)
variable (M : LorentzMetric E4) [Nonempty (Carrier M)]
variable (T : E4 → E4) (hTc : ContinuousOn T M.U)
  (hTt : ∀ y ∈ M.U, M.g y (T y) (T y) < 0)

theorem spacetime_met (x : Carrier M) : (spacetime M T hTc hTt).met x = M := rfl
theorem spacetime_g (x : Carrier M) :
    ((spacetime M T hTc hTt).met x).g (chartAt E4 x x) = M.g (x : E4) := rfl
theorem spacetime_timeAt (x : Carrier M) : (spacetime M T hTc hTt).timeAt x = T (x : E4) := rfl
theorem spacetime_ricci (x : Carrier M) (v w : E4) :
    ((spacetime M T hTc hTt).met x).ricci (chartAt E4 x x) v w = M.ricci (x : E4) v w := rfl
theorem spacetime_isFutureVec_iff (x : Carrier M) (v : E4) :
    (spacetime M T hTc hTt).IsFutureVec x v ↔ M.g (x : E4) (T (x : E4)) v < 0 := Iff.rfl
theorem spacetime_gA (G : ℝ → Carrier M) (V W : ℝ → E4) (s : ℝ) :
    (spacetime M T hTc hTt).gA G V W s = M.g (G s : E4) (V s) (W s) := rfl

include T hTc hTt in
theorem spacetime_geodesic_iff {G : ℝ → Carrier M} {I : Set ℝ} :
    (spacetime M T hTc hTt).IsSpacetimeGeodesic G I ↔
      M.IsGeodesic (fun s => (G s : E4)) I := by
  constructor
  · intro h
    simpa only [spacetime_metric, chart_apply] using
      (LorentzSpacetime.IsSpacetimeGeodesic.chart (spacetime M T hTc hTt) h (chart_mem_atlas M)
        h.1 h.2.1 h.2.2.1 subset_rfl (fun _ _ => by rw [chart_source]; exact mem_univ _))
  · intro h
    refine ⟨h.isOpen, h.isPreconnected, h.nonempty, fun t ht =>
      ⟨chart M, chart_mem_atlas M, I, ht, subset_rfl, ?_, ?_⟩⟩
    · intro s _
      rw [chart_source]
      exact mem_univ _
    · simpa only [spacetime_metric, chart_apply] using h

theorem spacetime_vel (G : ℝ → Carrier M) (s : ℝ) :
    vel (E := E4) G s = deriv (fun u => (G u : E4)) s := rfl

theorem spacetime_ricA (G : ℝ → Carrier M) (s : ℝ) :
    (spacetime M T hTc hTt).ricA G s = M.ricci (G s : E4)
      (deriv (fun u => (G u : E4)) s) (deriv (fun u => (G u : E4)) s) := rfl

theorem rep_chart_id (G : ℝ → Carrier M) (V : ℝ → E4) : rep (chart M) G V = V := by
  funext s
  unfold rep
  rw [chartAt_eq M, trD_self (e := chart M) (x := G s)
    (by rw [chart_source]; exact mem_univ _)]
  rfl

theorem spacetime_covDA (G : ℝ → Carrier M) (V : ℝ → E4) (s : ℝ) :
    (spacetime M T hTc hTt).covDA G V s = deriv V s +
      M.Γ (G s : E4) (deriv (fun u => (G u : E4)) s) (V s) := by
  unfold LorentzSpacetime.covDA
  rw [chartAt_eq M, rep_chart_id]
  rfl

theorem spacetime_parallelAt_iff (G : ℝ → Carrier M) (V : ℝ → E4) (s : ℝ) :
    (spacetime M T hTc hTt).ParallelAt G V s ↔ DifferentiableAt ℝ V s ∧
      deriv V s + M.Γ (G s : E4) (deriv (fun u => (G u : E4)) s) (V s) = 0 := by
  unfold LorentzSpacetime.ParallelAt
  rw [chartAt_eq M, rep_chart_id, spacetime_covDA]

end SingularityLab.Geometry.OpenMetric
