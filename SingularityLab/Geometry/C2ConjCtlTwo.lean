import SingularityLab.Geometry.C2ConjMain
import SingularityLab.Geometry.SG24CtlSpec
import SingularityLab.Geometry.C2RadialCtlTwo

/-!
# SG-24 §6.2: the strict-`C²` two-chart splice with a nonzero junction value

Same frozen object `TwoChart.S` (metric not `C³` at `0`, neither chart contains `[-2,2]`), same
SG-23 physical field `V = (4 − t²) e₁`, now split into `[-2,0]` and `[0,2]`: `V 0 = 4 e₁ ≠ 0`, so
neither piece has two zero endpoints and the SG-23 fixed-endpoint root does not apply piecewise.
The new splice root `timelikeSplice` is **called**; the total index `5824/9` is the sum of the two
actual index integrals (SG-23 value on `[-2,2]`, split by adjacency of interval integrals with the
integrability read off the general root).  This positive-index control does not claim a longer
curve and is not a conjugacy statement.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open TwoChart ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

/-- **SG-24 §6.2 control** (through the new splice root). -/
theorem controlTwoChartSplice : SG24Spec.ControlTwoChartSplice := by
  obtain ⟨hgeo, hC1, hm2, hp2, -, -, hrep, hunit, hfut, horth, -, hI, -⟩ := control_twoChart
  have hV0 : SG23Spec.vTC 0 ≠ 0 := by
    have h := hrep (chartAt E4 (gamma 0)) (chart_mem_atlas E4 (gamma 0)) 0
      (mem_chart_source E4 (gamma 0))
    rw [rep_chartAt] at h
    rw [h]
    intro h0
    have := congrFun h0 1
    simp [StrictC2.ev] at this
  have hi1 := S.indexDensity_intervalIntegrable hgeo hC1 (by norm_num : (-2 : ℝ) < 0)
    (subset_univ _)
  have hi2 := S.indexDensity_intervalIntegrable hgeo hC1 (by norm_num : (0 : ℝ) < 2)
    (subset_univ _)
  have hsum : S.indexForm gamma SG23Spec.vTC (-2) 0 + S.indexForm gamma SG23Spec.vTC 0 2 =
      5824 / 9 := by
    rw [← hI]
    exact integral_add_adjacent_intervals hi1 hi2
  obtain ⟨hpts, δ, hSP, -⟩ := timelikeSplice S gamma univ SG23Spec.vTC SG23Spec.vTC (-2) 0 2
    hgeo (by norm_num) (by norm_num) (subset_univ _) hC1 hC1 (fun t _ => hunit t)
    (fun t _ => hfut t) (fun t _ => horth t) (fun t _ => horth t) hm2 rfl hp2
  obtain ⟨hδ, hT, hval, Λ₁, hd, h0, hdd⟩ := hSP
  rw [hsum] at hdd
  exact ⟨control_metric.2.2.2.2.1, gamma_not_mem_eMinus (by norm_num),
    gamma_not_mem_ePlus (by norm_num), hV0, fun s => ⟨(hpts s).1, (hpts s).2.2⟩, hsum, δ,
    ⟨hδ, hT, hval, Λ₁, hd, h0, by rw [hsum]; exact hdd⟩, Λ₁, hd, h0, hdd⟩

end SingularityLab.Geometry
