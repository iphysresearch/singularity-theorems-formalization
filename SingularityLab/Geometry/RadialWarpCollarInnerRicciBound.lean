import SingularityLab.Geometry.RadialWarpCollarInnerJets
import SingularityLab.Geometry.RadialWarpAxisRicciStar

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set
open Minkowski (E4)

theorem collarMetric_ricci_axis_inner_bound {t : ℝ} (ht : t ^ 2 < 1 / 16)
    (φ : ℝ) (V : E4) (hc : g collarWarp (nullCirclePoint t φ) V V ≤ 0) :
    collarMetric.ricci (nullCirclePoint t φ) V V ≤
      ((-6 + 40 * t ^ 2) / collarWarp t ^ 4) * (radialU (nullCirclePoint t φ) V) ^ 2 := by
  have hz := nullCirclePoint_mem_angularDomain t φ
  have hn := RicciControl.screenNorm_eq collarWarp hz (collarWarp_pos _).ne' V
  have hspace : (angularEta collarWarp (nullCirclePoint t φ) V)^2 +
      RicciControl.screenNorm collarWarp (nullCirclePoint t φ) V ≤
      (radialU (nullCirclePoint t φ) V)^2 := by
    linarith [hn, hc]
  have hcs : 0 ≤ RicciControl.axisCs collarWarp t :=
    (ControlProfile.collar_spatialTrace_pos ht).le
  have hmul := mul_le_mul_of_nonneg_left hspace hcs
  have hA : RicciControl.axisA collarWarp t = 4 / collarWarp t ^ 4 :=
    ControlProfile.collar_aRatio_inner ht
  have hS : RicciControl.axisCs collarWarp t = (6 + 40 * t ^ 2) / collarWarp t ^ 4 :=
    ControlProfile.collar_spatialTrace_inner ht
  have hcoef : -3 * RicciControl.axisA collarWarp t + RicciControl.axisCs collarWarp t =
      (-6 + 40 * t ^ 2) / collarWarp t ^ 4 := by
    rw [hA, hS]
    ring
  change (metric collarWarp collarWarp_contDiff collarWarp_pos).ricci (nullCirclePoint t φ) V V ≤ _
  rw [RicciControl.background_axis_ricci_screen collarWarp_contDiff collarWarp_pos t φ V]
  calc
    _ ≤ -3 * RicciControl.axisA collarWarp t * (radialU (nullCirclePoint t φ) V)^2 +
        RicciControl.axisCs collarWarp t * (radialU (nullCirclePoint t φ) V)^2 :=
      add_le_add (le_refl _) hmul
    _ = _ := by rw [← hcoef]; ring

theorem collarMetric_ricci_axis_transition_bound {t : ℝ} (ht : t ^ 2 ≤ 9 / 256)
    (φ : ℝ) (V : E4) (hV : V ≠ 0)
    (hc : g collarWarp (nullCirclePoint t φ) V V ≤ 0) :
    collarMetric.ricci (nullCirclePoint t φ) V V ≤
      ((-6 + 40 * t ^ 2) / collarWarp t ^ 4) * (radialU (nullCirclePoint t φ) V)^2 ∧
      ((-6 + 40 * t ^ 2) / collarWarp t ^ 4) * (radialU (nullCirclePoint t φ) V)^2 < 0 := by
  have hinner : t ^ 2 < 1 / 16 := by linarith
  refine ⟨collarMetric_ricci_axis_inner_bound hinner φ V hc, ?_⟩
  have hz := nullCirclePoint_mem_domain t φ
  have hu : radialU (nullCirclePoint t φ) V ≠ 0 := by
    intro hu
    have hp : g collarWarp (nullCirclePoint t φ) (timeVector (nullCirclePoint t φ)) V = 0 := by
      rw [g_radial_left collarWarp _ hz]
      change -radialU (nullCirclePoint t φ) V = 0
      rw [hu, neg_zero]
    have hstrict := g_pos_of_perp_radial collarWarp _ hz (collarWarp_pos _) V hp hV
    linarith
  have hnum : -6 + 40 * t ^ 2 < 0 := by linarith
  have hden : 0 < collarWarp t ^ 4 := pow_pos (collarWarp_pos t) 4
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hnum hden) (sq_pos_of_ne_zero hu)

end SingularityLab.Geometry.RadialWarp
