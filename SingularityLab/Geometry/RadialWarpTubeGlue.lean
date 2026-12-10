import SingularityLab.Geometry.RadialWarpTubeScalar
import SingularityLab.Geometry.RadialWarpLocalQuadraticMetric

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.Tube
open Set Filter Topology ContinuousLinearMap
open Minkowski (E4)

noncomputable def metricField (a : ℝ → ℝ) (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (z : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  g a z + cutoff a Q L z •
    doubleCoframePerturbation (quadraticAmplitude a Q) (quadraticAmplitude a L)
      (doubleNullPlus a) (doubleNullMinus a) z

theorem ratio_eq_one_of_not_angular {z : E4} (hz : z ∈ domain) (hW : z ∉ angularDomain) :
    ratio z = 1 := by
  have hCW : circleSquare z = 0 := by
    have hle : circleSquare z ≤ 0 := le_of_not_gt hW
    have hge : 0 ≤ circleSquare z := by unfold circleSquare; positivity
    exact le_antisymm hle hge
  have hn : transverseSquare z = radiusSquare z := by linarith [radius_decomposition z]
  rw [ratio, hn, div_self (ne_of_gt hz)]

/-- This real germ is independent of coefficient regularity: only q continuity and universal rho bound. -/
theorem cutoff_eventually_zero_of_not_angular (a : ℝ → ℝ)
    (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) {z : E4}
    (hz : z ∈ domain) (hW : z ∉ angularDomain) :
    cutoff a Q L =ᶠ[𝓝 z] fun _ => 0 := by
  have hc := (ratio_contDiffOn.contDiffAt (isOpen_domain.mem_nhds hz)).continuousAt
  have hn := hc.preimage_mem_nhds (isOpen_Ioi.mem_nhds
    (show (1 / 2 : ℝ) < ratio z by rw [ratio_eq_one_of_not_angular hz hW]; norm_num))
  filter_upwards [hn] with y hy
  change (1 / 2 : ℝ) < ratio y at hy
  exact cutoff_zero_of_rhoSquare_le a Q L
    ((rhoSquare_le a Q L y).trans (by linarith))

theorem metricField_eq_g_of_cutoff_zero (a : ℝ → ℝ)
    (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) {z : E4} (hχ : cutoff a Q L z = 0) :
    metricField a Q L z = g a z := by
  ext U V
  change g a z U V + cutoff a Q L z *
    doubleCoframePerturbation (quadraticAmplitude a Q) (quadraticAmplitude a L)
      (doubleNullPlus a) (doubleNullMinus a) z U V = g a z U V
  rw [hχ]
  ring

theorem metricField_eventually_g_of_not_angular (a : ℝ → ℝ)
    (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) {z : E4}
    (hz : z ∈ domain) (hW : z ∉ angularDomain) :
    metricField a Q L =ᶠ[𝓝 z] g a := by
  filter_upwards [cutoff_eventually_zero_of_not_angular a Q L hz hW] with y hy
  exact metricField_eq_g_of_cutoff_zero a Q L hy

theorem metricField_eq_interpolation (a : ℝ → ℝ)
    (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z : E4) :
    metricField a Q L z = g a z + cutoff a Q L z • (quadraticMetricField a Q L z - g a z) := by
  ext U V
  simp only [metricField, quadraticMetricField, add_apply, sub_apply, smul_apply, smul_eq_mul]
  ring

theorem metricField_contDiffOn_angular {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
    (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (metricField a Q L) angularDomain := by
  have hg := (g_contDiffOn ha).mono angularDomain_subset_domain
  have hχ := (cutoff_contDiffOn ha hQ hL).mono angularDomain_subset_domain
  have hq := quadraticMetricField_contDiffOn ha hQ hL
  have he : metricField a Q L = fun z =>
      g a z + cutoff a Q L z • (quadraticMetricField a Q L z - g a z) :=
    funext (metricField_eq_interpolation a Q L)
  rw [he]
  exact hg.add (hχ.smul (hq.sub hg))

/-- Every point in the actual punctured domain is covered; no angular smoothness at a pole. -/
theorem metricField_contDiffOn {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
    (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (metricField a Q L) domain := by
  intro z hz
  by_cases hW : z ∈ angularDomain
  · exact ((metricField_contDiffOn_angular ha hQ hL).contDiffAt
      (isOpen_angularDomain.mem_nhds hW)).contDiffWithinAt
  · exact (((g_contDiffOn ha).contDiffAt (isOpen_domain.mem_nhds hz)).congr_of_eventuallyEq
      (metricField_eventually_g_of_not_angular a Q L hz hW)).contDiffWithinAt

/-- Full neighborhood contact with the uncut quadratic field at each actual central point. -/
theorem metricField_axis_germ {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
    (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j)) (t φ : ℝ) :
    metricField a Q L =ᶠ[𝓝 (nullCirclePoint t φ)] quadraticMetricField a Q L := by
  filter_upwards [cutoff_eventually_one ha hQ hL t φ] with z hz
  simp only [metricField, hz, one_smul, quadraticMetricField]

end SingularityLab.Geometry.RadialWarp.Tube
