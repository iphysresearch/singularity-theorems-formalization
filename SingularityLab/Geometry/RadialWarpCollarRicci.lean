import SingularityLab.Geometry.RadialWarpCurvature
import SingularityLab.Geometry.RadialWarpCollar
import SingularityLab.Geometry.RadialWarpSlices

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set Filter Topology
open Minkowski (E4)

noncomputable def collarCore (t : ℝ) : ℝ := Real.sqrt (1 + 4 * t ^ 2)

theorem collarCore_pos (t : ℝ) : 0 < collarCore t := by
  exact Real.sqrt_pos.2 (by nlinarith [sq_nonneg t])
theorem collarCore_zero : collarCore 0 = 1 := by norm_num [collarCore]

theorem collarCore_hasDerivAt (t : ℝ) :
    HasDerivAt collarCore (4 * t / collarCore t) t := by
  have hp : HasDerivAt (fun u : ℝ => 1 + 4 * u ^ 2) (8 * t) t := by
    convert (((hasDerivAt_id t).pow 2).const_mul 4).const_add 1 using 1 <;> first | rfl | (simp <;> ring)
  have harg : (1 + 4 * t ^ 2 : ℝ) ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg t])
  have hroot : Real.sqrt (1 + 4 * t ^ 2) ≠ 0 := ne_of_gt (collarCore_pos t)
  unfold collarCore
  convert hp.sqrt harg using 1 <;> first | rfl | (field_simp [hroot] <;> ring)

theorem collarCore_deriv (t : ℝ) : deriv collarCore t = 4 * t / collarCore t :=
  (collarCore_hasDerivAt t).deriv

theorem collarCore_deriv_hasDerivAt_zero : HasDerivAt (deriv collarCore) 4 0 := by
  have hg : deriv collarCore = fun t => 4 * t / collarCore t := funext collarCore_deriv
  rw [hg]
  have hden : collarCore (0 : ℝ) ≠ 0 := by rw [collarCore_zero]; norm_num
  convert (((hasDerivAt_id (0 : ℝ)).const_mul 4).div
    (collarCore_hasDerivAt 0) hden) using 1 <;> first | rfl | simp [collarCore_zero]

/-- Actual neighborhood, not only equality of function values at zero. -/
theorem collarWarp_eventually_core : collarWarp =ᶠ[𝓝 (0 : ℝ)] collarCore := by
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, t ^ 2 < 1 / 16 := by
    have hopen : IsOpen {t : ℝ | t ^ 2 < 1 / 16} :=
      isOpen_lt (continuous_id.pow 2) continuous_const
    exact hopen.mem_nhds (by norm_num)
  filter_upwards [hsmall] with t ht
  exact collarWarp_collar ht.le

theorem collarWarp_zero : collarWarp 0 = 1 := by
  simpa using (collarWarp_collar (t := 0) (by norm_num))

theorem collarWarp_hasDerivAt_zero : HasDerivAt collarWarp 0 0 := by
  have hcore : HasDerivAt collarCore 0 0 := by
    simpa [collarCore_zero] using collarCore_hasDerivAt 0
  exact hcore.congr_of_eventuallyEq collarWarp_eventually_core

theorem collarWarp_deriv_zero : deriv collarWarp 0 = 0 := collarWarp_hasDerivAt_zero.deriv

/-- Uses h.deriv as a germ equality before differentiating again. -/
theorem collarWarp_deriv_hasDerivAt_zero : HasDerivAt (deriv collarWarp) 4 0 :=
  collarCore_deriv_hasDerivAt_zero.congr_of_eventuallyEq collarWarp_eventually_core.deriv

theorem collarWarp_second_zero : deriv (deriv collarWarp) 0 = 4 :=
  collarWarp_deriv_hasDerivAt_zero.deriv

/-- Same actual unitSlice, with no separate witness or spacetime. -/
theorem collarWarp_unitSlice_jets {x : Carrier} (hx : x ∈ unitSlice) :
    warpValue collarWarp (x : E4) = 1 ∧ warpPrime collarWarp (x : E4) = 0 ∧
      warpSecond collarWarp (x : E4) = 4 := by
  simp [warpValue, warpPrime, warpSecond, unitSlice_cosmicTime hx,
    collarWarp_zero, collarWarp_deriv_zero, collarWarp_second_zero]

theorem collarMetric_ricci_unitSlice {x : Carrier} (hx : x ∈ unitSlice) (V W : E4) :
    collarMetric.ricci (x : E4) V W =
      6 * angularQ (x : E4) V W - 12 * radialU (x : E4) V * radialU (x : E4) W := by
  change (metric collarWarp collarWarp_contDiff collarWarp_pos).ricci (x : E4) V W = _
  rw [ricci_eq collarWarp_contDiff collarWarp_pos x.property V W]
  rcases collarWarp_unitSlice_jets hx with ⟨hA, hP, hB⟩
  simp [hA, hP, hB, acceleration] <;> ring

theorem collarMetric_g_unitSlice {x : Carrier} (hx : x ∈ unitSlice) (V W : E4) :
    g collarWarp (x : E4) V W =
      angularQ (x : E4) V W - radialU (x : E4) V * radialU (x : E4) W := by
  rw [g_eq_radial_angular, (collarWarp_unitSlice_jets hx).1]
  ring

/-- All nonzero causal vectors, without a future/past restriction. -/
theorem collarMetric_ricci_unitSlice_bound {x : Carrier} (hx : x ∈ unitSlice)
    {V : E4} (hV : V ≠ 0) (hc : g collarWarp (x : E4) V V ≤ 0) :
    collarMetric.ricci (x : E4) V V ≤ -6 * radialU (x : E4) V ^ 2 ∧
      -6 * radialU (x : E4) V ^ 2 < 0 := by
  have hq : angularQ (x : E4) V V ≤ radialU (x : E4) V ^ 2 := by
    rw [collarMetric_g_unitSlice hx] at hc
    nlinarith
  have hu : radialU (x : E4) V ≠ 0 := by
    intro hzero
    have hp : g collarWarp (x : E4) (timeVector (x : E4)) V = 0 := by
      rw [g_radial_left collarWarp (x : E4) x.property]
      change -radialU (x : E4) V = 0
      rw [hzero]
      norm_num
    have hstrict := g_pos_of_perp_radial collarWarp (x : E4) x.property
      (collarWarp_pos _) V hp hV
    linarith
  constructor
  · rw [collarMetric_ricci_unitSlice hx]
    nlinarith
  · have hsq : 0 < radialU (x : E4) V ^ 2 := sq_pos_of_ne_zero hu
    nlinarith

/-- Explicit consumption on the SAME actual spacetime and preferred chart. -/
theorem collarSpacetime_ricci_unitSlice_bound {x : Carrier} (hx : x ∈ unitSlice)
    {V : E4} (hV : V ≠ 0)
    (hc : (collarSpacetime.met x).g (chartAt E4 x x) V V ≤ 0) :
    (collarSpacetime.met x).ricci (chartAt E4 x x) V V ≤ -6 * radialU (x : E4) V ^ 2 ∧
      -6 * radialU (x : E4) V ^ 2 < 0 := by
  have hc' : g collarWarp (x : E4) V V ≤ 0 := by
    simpa only [collarSpacetime, spacetime_g] using hc
  change collarMetric.ricci (chartAt E4 x x) V V ≤ _ ∧ _
  rw [chartAt_apply]
  exact collarMetric_ricci_unitSlice_bound hx hV hc'

end SingularityLab.Geometry.RadialWarp
