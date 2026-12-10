import SingularityLab.Geometry.DoubleNullMetric
import SingularityLab.Geometry.RadialWarpAngularVector
import SingularityLab.Geometry.RadialWarpQuadraticRicci

/-! A constructed actual Lorentz metric on an explicit open domain containing
the whole central circle family. This angular domain excludes the poles of the
compact S3 slice; it is not the final global G2 spacetime. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set Filter Topology ContinuousLinearMap
open Minkowski (E4)

theorem radialUForm_eq_neg_g_time (a : ℝ → ℝ) {z : E4} (hz : z ∈ domain) :
    radialUForm z = -g a z (timeVector z) := by
  ext V
  simp [radialUForm_apply, g_radial_left a z hz, radialU]

theorem doubleNullPlus_eq_update (a : ℝ → ℝ) {z : E4} (hz : z ∈ angularDomain)
    (hA : a (cosmicTime z) ≠ 0) :
    doubleNullPlus a z = DoubleNullUpdate.plus (g a z) (timeVector z) (angularSpaceVector a z) := by
  rw [DoubleNullUpdate.plus, ← radialUForm_eq_neg_g_time a (angularDomain_subset_domain hz),
    angularSpaceVector_g_form a hz hA]
  rfl

theorem doubleNullMinus_eq_update (a : ℝ → ℝ) {z : E4} (hz : z ∈ angularDomain)
    (hA : a (cosmicTime z) ≠ 0) :
    doubleNullMinus a z = DoubleNullUpdate.minus (g a z) (timeVector z) (angularSpaceVector a z) := by
  rw [DoubleNullUpdate.minus, ← radialUForm_eq_neg_g_time a (angularDomain_subset_domain hz),
    angularSpaceVector_g_form a hz hA]
  rfl

theorem quadraticMetricField_eq_updated (a : ℝ → ℝ)
    (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) {z : E4} (hz : z ∈ angularDomain)
    (hA : a (cosmicTime z) ≠ 0) :
    quadraticMetricField a Q L z = DoubleNullUpdate.updated (g a z) (timeVector z)
      (angularSpaceVector a z) (quadraticAmplitude a Q z) (quadraticAmplitude a L z) := by
  unfold quadraticMetricField doubleCoframePerturbation weightedCoframeSquare
  rw [doubleNullPlus_eq_update a hz hA, doubleNullMinus_eq_update a hz hA]
  unfold DoubleNullUpdate.updated
  abel

theorem isLorentzian_quadraticMetricField (a : ℝ → ℝ)
    (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) {z : E4} (hz : z ∈ angularDomain)
    (hp : 0 < a (cosmicTime z))
    (hlo : -2 < quadraticAmplitude a Q z + quadraticAmplitude a L z)
    (hhi : quadraticAmplitude a Q z + quadraticAmplitude a L z < 2) :
    IsLorentzian (quadraticMetricField a Q L z) := by
  rw [quadraticMetricField_eq_updated a Q L hz hp.ne']
  exact DoubleNullUpdate.isLorentzian (isLorentzian_g a z (angularDomain_subset_domain hz) hp)
    (g_time_time a z (angularDomain_subset_domain hz)) (angularSpaceVector_unit a hz hp.ne')
    (angularSpaceVector_perp_time a (angularDomain_subset_domain hz)) hlo hhi

theorem quadraticMetricField_future_iff (a : ℝ → ℝ)
    (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) {z : E4} (hz : z ∈ angularDomain)
    (hp : 0 < a (cosmicTime z))
    (hlo : -2 < quadraticAmplitude a Q z + quadraticAmplitude a L z)
    (hhi : quadraticAmplitude a Q z + quadraticAmplitude a L z < 2)
    {V : E4} (hV : V ≠ 0) (hcausal : quadraticMetricField a Q L z V V ≤ 0) :
    quadraticMetricField a Q L z (timeVector z) V < 0 ↔ 0 < radialU z V := by
  rw [quadraticMetricField_eq_updated a Q L hz hp.ne'] at hcausal ⊢
  have h := DoubleNullUpdate.future_iff_time_pos (isLorentzian_g a z (angularDomain_subset_domain hz) hp)
    (g_time_time a z (angularDomain_subset_domain hz)) (angularSpaceVector_unit a hz hp.ne')
    (angularSpaceVector_perp_time a (angularDomain_subset_domain hz)) hlo hhi hV hcausal
  simpa only [g_radial_left a z (angularDomain_subset_domain hz), neg_neg, radialU] using h

def quadraticDomain (a : ℝ → ℝ) (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) : Set E4 :=
  angularDomain ∩ (fun z => quadraticAmplitude a Q z + quadraticAmplitude a L z) ⁻¹' Ioo (-2) 2

theorem isOpen_quadraticDomain {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
    (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j)) : IsOpen (quadraticDomain a Q L) := by
  have hf : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => quadraticAmplitude a Q z + quadraticAmplitude a L z) angularDomain :=
    ((quadraticAmplitude_contDiffOn ha hQ).mono angularDomain_subset_domain).add
      ((quadraticAmplitude_contDiffOn ha hL).mono angularDomain_subset_domain)
  apply isOpen_iff_mem_nhds.2
  intro z hz
  exact inter_mem (isOpen_angularDomain.mem_nhds hz.1)
    ((hf.contDiffAt (isOpen_angularDomain.mem_nhds hz.1)).continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds hz.2))

theorem nullCirclePoint_mem_quadraticDomain (a : ℝ → ℝ)
    (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t φ : ℝ) :
    nullCirclePoint t φ ∈ quadraticDomain a Q L := by
  refine ⟨nullCirclePoint_mem_angularDomain t φ, ?_⟩
  change -2 < quadraticAmplitude a Q (nullCirclePoint t φ) + quadraticAmplitude a L (nullCirclePoint t φ) ∧
    quadraticAmplitude a Q (nullCirclePoint t φ) + quadraticAmplitude a L (nullCirclePoint t φ) < 2
  rw [quadraticAmplitude_zeroJet, quadraticAmplitude_zeroJet]
  norm_num

noncomputable def quadraticLocalMetric (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hp : ∀ t, 0 < a t) (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
    (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j)) : LorentzMetric E4 where
  U := quadraticDomain a Q L
  isOpen_U := isOpen_quadraticDomain ha hQ hL
  g := quadraticMetricField a Q L
  smooth := (quadraticMetricField_contDiffOn ha hQ hL).mono inter_subset_left
  lorentz := fun z hz => isLorentzian_quadraticMetricField a Q L hz.1 (hp _) hz.2.1 hz.2.2

theorem quadraticLocalMetric_tidal {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hp : ∀ t, 0 < a t) {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
    (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j)) (t φ : ℝ) :
    quadraticPointTidal (quadraticLocalMetric a ha hp Q L hQ hL) a t φ =
      nullPointTidalScalar a t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * a t ^ 2)⁻¹ • (Q t + (Q t).transpose) :=
  quadraticPointTidal_eq ha hp hQ hL _ t φ (nullCirclePoint_mem_quadraticDomain a Q L t φ)
    Filter.EventuallyEq.rfl

theorem quadraticLocalMetric_ricci_null {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hp : ∀ t, 0 < a t) {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
    (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j)) (t φ : ℝ) :
    (quadraticLocalMetric a ha hp Q L hQ hL).ricci (nullCirclePoint t φ)
      (nullPointK a t φ) (nullPointK a t φ) = 2 * nullPointTidalScalar a t + (Q t).trace / a t ^ 2 :=
  quadraticMetric_ricci_null ha hp hQ hL _ t φ (nullCirclePoint_mem_quadraticDomain a Q L t φ)
    Filter.EventuallyEq.rfl

end SingularityLab.Geometry.RadialWarp
