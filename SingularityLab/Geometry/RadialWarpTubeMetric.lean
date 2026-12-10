import SingularityLab.Geometry.RadialWarpTubeGlue
import SingularityLab.Geometry.RadialWarpTubeBound

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.Tube
open Set Filter Topology ContinuousLinearMap
open Minkowski (E4)

theorem weighted_amplitude_bounds (a : ℝ → ℝ) (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {z : E4} (hz : z ∈ domain) :
    (-2 < cutoff a Q L z * quadraticAmplitude a Q z + cutoff a Q L z * quadraticAmplitude a L z) ∧
      cutoff a Q L z * quadraticAmplitude a Q z + cutoff a Q L z * quadraticAmplitude a L z < 2 := by
  have h := abs_le.mp (cutoff_amplitude_bound a Q L hz)
  constructor <;> nlinarith [h.1, h.2]

theorem metricField_eq_updated (a : ℝ → ℝ) (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {z : E4} (hW : z ∈ angularDomain) (hA : a (cosmicTime z) ≠ 0) :
    metricField a Q L z = DoubleNullUpdate.updated (g a z) (timeVector z) (angularSpaceVector a z)
      (cutoff a Q L z * quadraticAmplitude a Q z) (cutoff a Q L z * quadraticAmplitude a L z) := by
  unfold metricField doubleCoframePerturbation weightedCoframeSquare
  rw [doubleNullPlus_eq_update a hW hA, doubleNullMinus_eq_update a hW hA]
  ext U V
  simp only [DoubleNullUpdate.updated, add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]
  ring

theorem metricField_eq_g_of_not_angular (a : ℝ → ℝ) (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {z : E4} (hz : z ∈ domain) (hW : z ∉ angularDomain) : metricField a Q L z = g a z :=
  (metricField_eventually_g_of_not_angular a Q L hz hW).self_of_nhds

/-- Lorentz signature is proved on both angular and non-angular points of the true domain. -/
theorem metricField_isLorentzian (a : ℝ → ℝ) (hp : ∀ t, 0 < a t)
    (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) {z : E4} (hz : z ∈ domain) :
    IsLorentzian (metricField a Q L z) := by
  by_cases hW : z ∈ angularDomain
  · have hs := weighted_amplitude_bounds a Q L hz
    rw [metricField_eq_updated a Q L hW (hp _).ne']
    exact DoubleNullUpdate.isLorentzian (isLorentzian_g a z hz (hp _)) (g_time_time a z hz)
      (angularSpaceVector_unit a hW (hp _).ne') (angularSpaceVector_perp_time a hz) hs.1 hs.2
  · rw [metricField_eq_g_of_not_angular a Q L hz hW]
    exact isLorentzian_g a z hz (hp _)

theorem metricField_time_timelike (a : ℝ → ℝ) (hp : ∀ t, 0 < a t)
    (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) {z : E4} (hz : z ∈ domain) :
    metricField a Q L z (timeVector z) (timeVector z) < 0 := by
  by_cases hW : z ∈ angularDomain
  · have hs := weighted_amplitude_bounds a Q L hz
    rw [metricField_eq_updated a Q L hW (hp _).ne',
      DoubleNullUpdate.updated_time_self (g_symm a z) (g_time_time a z hz)
        (angularSpaceVector_perp_time a hz)]
    linarith [hs.1]
  · rw [metricField_eq_g_of_not_angular a Q L hz hW, g_time_time a z hz]
    norm_num

/-- The same actual cosmic time covector determines the future causal cone everywhere in domain. -/
theorem metricField_future_iff (a : ℝ → ℝ) (hp : ∀ t, 0 < a t)
    (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) {z : E4} (hz : z ∈ domain)
    {V : E4} (hV : V ≠ 0) (hcausal : metricField a Q L z V V ≤ 0) :
    metricField a Q L z (timeVector z) V < 0 ↔ 0 < radialU z V := by
  by_cases hW : z ∈ angularDomain
  · have hs := weighted_amplitude_bounds a Q L hz
    rw [metricField_eq_updated a Q L hW (hp _).ne'] at hcausal ⊢
    have h := DoubleNullUpdate.future_iff_time_pos (isLorentzian_g a z hz (hp _))
      (g_time_time a z hz) (angularSpaceVector_unit a hW (hp _).ne')
      (angularSpaceVector_perp_time a hz) hs.1 hs.2 hV hcausal
    simpa only [g_radial_left a z hz, neg_neg, radialU] using h
  · rw [metricField_eq_g_of_not_angular a Q L hz hW, g_radial_left a z hz]
    change -radialU z V < 0 ↔ 0 < radialU z V
    exact neg_lt_zero

noncomputable def metric (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hp : ∀ t, 0 < a t)
    (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
    (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j)) : LorentzMetric E4 where
  U := domain
  isOpen_U := isOpen_domain
  g := metricField a Q L
  smooth := metricField_contDiffOn ha hQ hL
  lorentz := fun z hz => metricField_isLorentzian a hp Q L hz

theorem metric_axis_germ {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hp : ∀ t, 0 < a t)
    {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
    (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j)) (t φ : ℝ) :
    (metric a ha hp Q L hQ hL).g =ᶠ[𝓝 (nullCirclePoint t φ)] quadraticMetricField a Q L :=
  metricField_axis_germ ha hQ hL t φ

theorem metric_nonempty (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hp : ∀ t, 0 < a t)
    (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
    (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j)) :
    (metric a ha hp Q L hQ hL).U.Nonempty :=
  ⟨nullCirclePoint 0 0, nullCirclePoint_mem_domain 0 0⟩

theorem metric_time_cont (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hp : ∀ t, 0 < a t)
    (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
    (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j)) :
    ContinuousOn timeVector (metric a ha hp Q L hQ hL).U := continuous_id.continuousOn

end SingularityLab.Geometry.RadialWarp.Tube
