import SingularityLab.Geometry.DoubleNullRicciEstimate
import SingularityLab.Geometry.RadialWarpLocalQuadraticMetric

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.RicciControl
open Set ContinuousLinearMap
open Minkowski (E4)

noncomputable def axisA (a : ℝ → ℝ) (t : ℝ) : ℝ := deriv (deriv a) t / a t
noncomputable def axisB (a : ℝ → ℝ) (t : ℝ) : ℝ := (1 + deriv a t ^ 2) / a t ^ 2
noncomputable def axisC (a : ℝ → ℝ) (t : ℝ) : ℝ := axisB a t - axisA a t
noncomputable def axisEta (a : ℝ → ℝ) (t : ℝ) : ℝ := -2 * axisA a t - axisB a t
noncomputable def axisCs (a : ℝ → ℝ) (t : ℝ) : ℝ := axisA a t + 2 * axisB a t
noncomputable def axisD (a : ℝ → ℝ) (t : ℝ) : ℝ := axisEta a t + axisCs a t ^ 2 + 1

/-- Actual Lorentz-orthogonal residual norm, not an arbitrary scalar field. -/
noncomputable def screenNorm (a : ℝ → ℝ) (z V : E4) : ℝ :=
  let W := DoubleNullUpdate.residual (g a z) (timeVector z) (angularSpaceVector a z) V
  g a z W W

theorem timeCoordinate_eq_radialU (a : ℝ → ℝ) {z : E4} (hz : z ∈ domain) (V : E4) :
    DoubleNullUpdate.timeCoordinate (g a z) (timeVector z) V = radialU z V := by
  simp [DoubleNullUpdate.timeCoordinate, g_radial_left a z hz, radialU]

theorem spaceCoordinate_eq_angularEta (a : ℝ → ℝ) {z : E4} (hz : z ∈ angularDomain)
    (hA : a (cosmicTime z) ≠ 0) (V : E4) :
    DoubleNullUpdate.spaceCoordinate (g a z) (angularSpaceVector a z) V = angularEta a z V :=
  angularSpaceVector_g a hz hA V

theorem screenNorm_nonneg (a : ℝ → ℝ) {z : E4} (hz : z ∈ domain)
    (hp : 0 < a (cosmicTime z)) (V : E4) : 0 ≤ screenNorm a z V :=
  DoubleNullUpdate.residual_nonneg (isLorentzian_g a z hz hp)
    (g_time_time a z hz) (angularSpaceVector_perp_time a hz) V

theorem screenNorm_eq (a : ℝ → ℝ) {z : E4} (hz : z ∈ angularDomain)
    (hA : a (cosmicTime z) ≠ 0) (V : E4) :
    screenNorm a z V = g a z V V + (radialU z V)^2 - (angularEta a z V)^2 := by
  have h := DoubleNullUpdate.residual_norm (g_symm a z)
    (g_time_time a z (angularDomain_subset_domain hz)) (angularSpaceVector_unit a hz hA)
    (angularSpaceVector_perp_time a (angularDomain_subset_domain hz)) V
  simpa only [screenNorm, timeCoordinate_eq_radialU a (angularDomain_subset_domain hz),
    spaceCoordinate_eq_angularEta a hz hA] using h

theorem doubleNullPlus_sq (a : ℝ → ℝ) {z : E4} (hz : z ∈ angularDomain)
    (hA : a (cosmicTime z) ≠ 0) (V : E4) :
    (doubleNullPlus a z V)^2 = (1/2 : ℝ) * (radialU z V + angularEta a z V)^2 := by
  have h := DoubleNullUpdate.plus_pair (g a z) (timeVector z) (angularSpaceVector a z) V V
  rw [← doubleNullPlus_eq_update a hz hA] at h
  rw [timeCoordinate_eq_radialU a (angularDomain_subset_domain hz),
    spaceCoordinate_eq_angularEta a hz hA] at h
  nlinarith [h]

theorem doubleNullMinus_sq (a : ℝ → ℝ) {z : E4} (hz : z ∈ angularDomain)
    (hA : a (cosmicTime z) ≠ 0) (V : E4) :
    (doubleNullMinus a z V)^2 = (1/2 : ℝ) * (radialU z V - angularEta a z V)^2 := by
  have h := DoubleNullUpdate.minus_pair (g a z) (timeVector z) (angularSpaceVector a z) V V
  rw [← doubleNullMinus_eq_update a hz hA] at h
  rw [timeCoordinate_eq_radialU a (angularDomain_subset_domain hz),
    spaceCoordinate_eq_angularEta a hz hA] at h
  nlinarith [h]

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hp : ∀ t, 0 < a t)
variable {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
  (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
  (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j))

theorem background_axis_ricci_screen (t φ : ℝ) (V : E4) :
    (RadialWarp.metric a ha hp).ricci (nullCirclePoint t φ) V V =
      -3 * axisA a t * (radialU (nullCirclePoint t φ) V)^2 +
        axisCs a t * ((angularEta a (nullCirclePoint t φ) V)^2 +
          screenNorm a (nullCirclePoint t φ) V) := by
  have hz := nullCirclePoint_mem_angularDomain t φ
  have hdom := nullCirclePoint_mem_domain t φ
  have hA : a (cosmicTime (nullCirclePoint t φ)) ≠ 0 := by
    rw [nullCirclePoint_cosmicTime]
    exact (hp t).ne'
  have hn := screenNorm_eq a hz hA V
  have hg := g_eq_radial_angular a (nullCirclePoint t φ) V V
  simp only [warpValue, nullCirclePoint_cosmicTime] at hg
  have hang : a t ^ 2 * angularQ (nullCirclePoint t φ) V V =
      (angularEta a (nullCirclePoint t φ) V)^2 + screenNorm a (nullCirclePoint t φ) V := by
    nlinarith [hn, hg]
  have hr := ricci_eq ha hp hdom V V
  simp only [acceleration, warpValue, warpPrime, warpSecond, nullCirclePoint_cosmicTime] at hr
  have hc : (a t * deriv (deriv a) t + 2 * (1 + deriv a t ^ 2)) *
      angularQ (nullCirclePoint t φ) V V =
      axisCs a t * ((angularEta a (nullCirclePoint t φ) V)^2 +
        screenNorm a (nullCirclePoint t φ) V) := by
    rw [← hang]
    unfold axisCs axisA axisB
    field_simp [(hp t).ne'] <;> ring
  rw [hc] at hr
  dsimp only [axisA]
  nlinarith [hr]

/-- Exact actual Ricci decomposition; hP is not needed for this identity. -/
theorem tube_axis_ricci_eq_star (t φ P : ℝ)
    (htrQ : (Q t).trace = -P - axisC a t)
    (htrL : (L t).trace = -(axisC a t ^ 2 + axisC a t + 2 + 2 * axisD a t ^ 2 / P))
    (V : E4) :
    (Tube.metric a ha hp Q L hQ hL).ricci (nullCirclePoint t φ) V V =
      starQuadratic P (axisC a t) (axisEta a t) (axisCs a t)
        (radialU (nullCirclePoint t φ) V + angularEta a (nullCirclePoint t φ) V)
        (radialU (nullCirclePoint t φ) V - angularEta a (nullCirclePoint t φ) V)
        (screenNorm a (nullCirclePoint t φ) V) := by
  have hz := nullCirclePoint_mem_angularDomain t φ
  have hA : a (cosmicTime (nullCirclePoint t φ)) ≠ 0 := by
    rw [nullCirclePoint_cosmicTime]
    exact (hp t).ne'
  have hr := Tube.metric_ricci_all ha hp hQ hL t φ V
  rw [background_axis_ricci_screen ha hp t φ V, doubleNullPlus_sq a hz hA V,
    doubleNullMinus_sq a hz hA V, htrQ, htrL] at hr
  dsimp only [starQuadratic, axisC, axisEta, axisCs, axisD] at *
  linear_combination hr

/-- All nonzero causal actual vectors, either time direction, on every axis point. -/
theorem tube_axis_ricci_neg_of_star_traces (t φ P : ℝ) (hP : 0 < P)
    (htrQ : (Q t).trace = -P - axisC a t)
    (htrL : (L t).trace = -(axisC a t ^ 2 + axisC a t + 2 + 2 * axisD a t ^ 2 / P))
    (V : E4) (hV : V ≠ 0)
    (hcausal : (Tube.metric a ha hp Q L hQ hL).g (nullCirclePoint t φ) V V ≤ 0) :
    (Tube.metric a ha hp Q L hQ hL).ricci (nullCirclePoint t φ) V V < 0 := by
  have hdom := nullCirclePoint_mem_domain t φ
  have hz := nullCirclePoint_mem_angularDomain t φ
  have hap : 0 < a (cosmicTime (nullCirclePoint t φ)) := by
    rw [nullCirclePoint_cosmicTime]
    exact hp t
  have hbase : g a (nullCirclePoint t φ) V V ≤ 0 := by
    rw [(Tube.metric_axis_firstJet ha hp hQ hL t φ).1] at hcausal
    exact hcausal
  have hn := screenNorm_nonneg a hdom hap V
  have hnorm := screenNorm_eq a hz hap.ne' V
  have hcone : screenNorm a (nullCirclePoint t φ) V ≤
      (radialU (nullCirclePoint t φ) V + angularEta a (nullCirclePoint t φ) V) *
        (radialU (nullCirclePoint t φ) V - angularEta a (nullCirclePoint t φ) V) := by
    nlinarith [hnorm, hbase]
  have hu : radialU (nullCirclePoint t φ) V ≠ 0 := by
    intro hu
    have hperp : g a (nullCirclePoint t φ) (timeVector (nullCirclePoint t φ)) V = 0 := by
      rw [g_radial_left a _ hdom]
      change -radialU (nullCirclePoint t φ) V = 0
      rw [hu, neg_zero]
    have hvpos := g_pos_of_perp_radial a _ hdom hap V hperp hV
    linarith
  have hxy :
      (radialU (nullCirclePoint t φ) V + angularEta a (nullCirclePoint t φ) V) ≠ 0 ∨
      (radialU (nullCirclePoint t φ) V - angularEta a (nullCirclePoint t φ) V) ≠ 0 := by
    by_cases hx : radialU (nullCirclePoint t φ) V + angularEta a (nullCirclePoint t φ) V = 0
    · right
      intro hy
      exact hu (by linarith)
    · exact Or.inl hx
  rw [tube_axis_ricci_eq_star ha hp hQ hL t φ P htrQ htrL V]
  exact starQuadratic_neg hP hn hcone hxy

end SingularityLab.Geometry.RadialWarp.RicciControl
