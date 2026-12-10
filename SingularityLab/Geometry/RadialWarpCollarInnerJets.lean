import SingularityLab.Geometry.RadialWarpCollarRicci
import SingularityLab.Geometry.RadialWarpControlTraces

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set Filter Topology

theorem collarCore_sq (t : ℝ) : collarCore t ^ 2 = 1 + 4 * t ^ 2 :=
  Real.sq_sqrt (by nlinarith [sq_nonneg t])

theorem collarCore_deriv_hasDerivAt (t : ℝ) :
    HasDerivAt (deriv collarCore) (4 / collarCore t ^ 3) t := by
  have he : deriv collarCore = fun s => 4 * s / collarCore s := funext collarCore_deriv
  rw [he]
  have hc : collarCore t ≠ 0 := (collarCore_pos t).ne'
  have hd := ((hasDerivAt_id t).const_mul 4).div (collarCore_hasDerivAt t) hc
  dsimp only [id] at hd
  convert hd using 1 <;> first | rfl | (field_simp [hc] <;> nlinarith [collarCore_sq t])

theorem collarWarp_eventually_core_at {t : ℝ} (ht : t ^ 2 < 1 / 16) :
    collarWarp =ᶠ[𝓝 t] collarCore := by
  have ho : IsOpen {s : ℝ | s ^ 2 < 1 / 16} :=
    isOpen_lt (continuous_id.pow 2) continuous_const
  filter_upwards [ho.mem_nhds ht] with s hs
  exact collarWarp_collar hs.le

theorem collarWarp_deriv_inner {t : ℝ} (ht : t ^ 2 < 1 / 16) :
    deriv collarWarp t = 4 * t / collarWarp t := by
  have he := collarWarp_eventually_core_at ht
  have hd := (collarCore_hasDerivAt t).congr_of_eventuallyEq he
  simpa only [he.self_of_nhds] using hd.deriv

theorem collarWarp_second_inner {t : ℝ} (ht : t ^ 2 < 1 / 16) :
    deriv (deriv collarWarp) t = 4 / collarWarp t ^ 3 := by
  have he := collarWarp_eventually_core_at ht
  have hd := (collarCore_deriv_hasDerivAt t).congr_of_eventuallyEq he.deriv
  simpa only [he.self_of_nhds] using hd.deriv

theorem collarWarp_sq_inner {t : ℝ} (ht : t ^ 2 < 1 / 16) :
    collarWarp t ^ 2 = 1 + 4 * t ^ 2 := by
  rw [(collarWarp_eventually_core_at ht).self_of_nhds]
  exact collarCore_sq t

namespace ControlProfile

theorem collar_aRatio_inner {t : ℝ} (ht : t ^ 2 < 1 / 16) :
    aRatio collarWarp t = 4 / collarWarp t ^ 4 := by
  unfold aRatio
  rw [collarWarp_second_inner ht]
  field_simp [(collarWarp_pos t).ne'] <;> ring

theorem collar_bRatio_inner {t : ℝ} (ht : t ^ 2 < 1 / 16) :
    bRatio collarWarp t = (1 + 20 * t ^ 2) / collarWarp t ^ 4 := by
  unfold bRatio
  rw [collarWarp_deriv_inner ht]
  field_simp [(collarWarp_pos t).ne'] <;> nlinarith [collarWarp_sq_inner ht]

theorem collar_spatialTrace_inner {t : ℝ} (ht : t ^ 2 < 1 / 16) :
    spatialTrace collarWarp t = (6 + 40 * t ^ 2) / collarWarp t ^ 4 := by
  unfold spatialTrace
  rw [collar_aRatio_inner ht, collar_bRatio_inner ht]
  ring

theorem collar_spatialTrace_pos {t : ℝ} (ht : t ^ 2 < 1 / 16) :
    0 < spatialTrace collarWarp t := by
  rw [collar_spatialTrace_inner ht]
  exact div_pos (by nlinarith [sq_nonneg t]) (pow_pos (collarWarp_pos t) 4)

end ControlProfile
end SingularityLab.Geometry.RadialWarp
