import SingularityLab.Geometry.SphereRawGraph
import SingularityLab.Geometry.SphereGraphCalculus

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.SphereChart
open Set Filter Topology ContinuousLinearMap
open Minkowski (E4)

noncomputable def freeProjectionLinear (j : Fin 4) : E4 →L[ℝ] E3 :=
  ContinuousLinearMap.pi fun i : Fin 3 => ContinuousLinearMap.proj (j.succAbove i)

@[simp] theorem freeProjectionLinear_apply (j : Fin 4) (z : E4) :
    freeProjectionLinear j z = freeProjection j z := rfl

theorem freeProjectionLinear_coe (j : Fin 4) :
    (freeProjectionLinear j : E4 → E3) = freeProjection j := rfl

@[simp] theorem freeProjectionLinear_rawGraph (j : Fin 4) (q : ℝ) (u : E3) :
    freeProjectionLinear j (rawGraph j q u) = u :=
  freeProjection_rawGraph j q u

theorem freeProjectionLinear_retraction (j : Fin 4) (q : ℝ) :
    (fun v : E3 => freeProjectionLinear j (rawGraph j q v)) = id := by
  funext v
  exact freeProjectionLinear_rawGraph j q v

/-- No sign/radius-normalization hypothesis is needed for this injectivity. -/
theorem rawGraph_fderiv_injective (j : Fin 4) (q : ℝ) {u : E3} (hu : u ∈ D) :
    Function.Injective (fderiv ℝ (rawGraph j q) u) := by
  exact fderiv_injective_of_linear_retraction
    ((rawGraph_contDiffAt j q hu).differentiableAt (by simp))
    (freeProjectionLinear j) (freeProjectionLinear_retraction j q)

theorem rawGraph_contDiffAt_two (j : Fin 4) (q : ℝ) {u : E3} (hu : u ∈ D) :
    ContDiffAt ℝ 2 (rawGraph j q) u :=
  (rawGraph_contDiffAt j q hu).of_le
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))

theorem rawGraph_cosmicTime_eq_zero (j : Fin 4) {q : ℝ} (hq : q ^ 2 = 1)
    {u : E3} (hu : u ∈ D) : cosmicTime (rawGraph j q u) = 0 := by
  have hR := rawGraph_radiusSquare_eq_one j hq (show r2 u ≤ 1 from hu.le)
  simp only [cosmicTime, hR, Real.log_one, zero_div]

/-- A genuine whole-neighborhood germ, obtained from the open parameter ball. -/
theorem rawGraph_cosmicTime_germ (j : Fin 4) {q : ℝ} (hq : q ^ 2 = 1)
    {u : E3} (hu : u ∈ D) :
    (fun v : E3 => cosmicTime (rawGraph j q v)) =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
  filter_upwards [D_isOpen.mem_nhds hu] with v hv
  exact rawGraph_cosmicTime_eq_zero j hq hv

theorem rawGraph_radialU_fderiv_eq_zero (j : Fin 4) {q : ℝ} (hq : q ^ 2 = 1)
    {u : E3} (hu : u ∈ D) :
    ∀ w, radialU (rawGraph j q u) (fderiv ℝ (rawGraph j q) u w) = 0 := by
  exact radialU_fderiv_eq_zero_of_time_germ
    ((rawGraph_contDiffAt j q hu).differentiableAt (by simp))
    (rawGraph_mem_domain j hq u) (rawGraph_cosmicTime_germ j hq hu)

end SingularityLab.Geometry.RadialWarp.SphereChart
