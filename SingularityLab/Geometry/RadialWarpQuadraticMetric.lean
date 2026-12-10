import SingularityLab.Geometry.RadialWarpNullCoframeValues
import SingularityLab.Geometry.RadialWarpQuadraticAmplitude

/-! An actual tensor field, its actual jets, and its conditional curvature consumer.
This file does not assert that the field is Lorentzian on the whole punctured domain.
The curvature theorems explicitly require an actual receiving LorentzMetric and its
defining germ, together with its real domain membership. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set Filter Topology ContinuousLinearMap
open Minkowski (E4)

noncomputable def quadraticMetricField (a : ℝ → ℝ)
    (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  g a z + doubleCoframePerturbation (quadraticAmplitude a Q) (quadraticAmplitude a L)
    (doubleNullPlus a) (doubleNullMinus a) z

theorem quadraticMetricField_contDiffOn {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
    (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (quadraticMetricField a Q L) angularDomain := by
  have hplus : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => coframeSquare (doubleNullPlus a z)) angularDomain := by
    convert (doubleNullPlus_contDiffOn ha).smulRight (doubleNullPlus_contDiffOn ha) using 1 <;> rfl
  have hminus : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => coframeSquare (doubleNullMinus a z)) angularDomain := by
    convert (doubleNullMinus_contDiffOn ha).smulRight (doubleNullMinus_contDiffOn ha) using 1 <;> rfl
  have hA := (quadraticAmplitude_contDiffOn ha hQ).mono angularDomain_subset_domain
  have hB := (quadraticAmplitude_contDiffOn ha hL).mono angularDomain_subset_domain
  unfold quadraticMetricField doubleCoframePerturbation weightedCoframeSquare
  convert ((g_contDiffOn ha).mono angularDomain_subset_domain).add
    ((hA.smul hplus).neg.sub (hB.smul hminus)) using 1 <;> rfl

theorem quadraticMetricField_zeroJet (a : ℝ → ℝ)
    (Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t φ : ℝ) :
    quadraticMetricField a Q L (nullCirclePoint t φ) = g a (nullCirclePoint t φ) := by
  rw [quadraticMetricField, doubleCoframe_zeroJet
    (quadraticAmplitude_zeroJet a Q t φ) (quadraticAmplitude_zeroJet a L t φ), add_zero]

private theorem c2_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E4 → F} {U : Set E4} {x : E4} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hU : IsOpen U) (hx : x ∈ U) : ContDiffAt ℝ 2 f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).of_le
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))

theorem quadraticMetric_firstJet {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hp : ∀ t, 0 < a t) {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
    (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j))
    (N : LorentzMetric E4) (t φ : ℝ)
    (hform : N.g =ᶠ[𝓝 (nullCirclePoint t φ)] quadraticMetricField a Q L) :
    N.g (nullCirclePoint t φ) = (metric a ha hp).g (nullCirclePoint t φ) ∧
      fderiv ℝ N.g (nullCirclePoint t φ) = fderiv ℝ (metric a ha hp).g (nullCirclePoint t φ) := by
  exact LorentzMetric.doubleCoframe_metric_firstJet
    (M := metric a ha hp) (N := N)
    (c2_at (quadraticAmplitude_contDiffOn ha hQ) isOpen_domain (nullCirclePoint_mem_domain t φ))
    (c2_at (quadraticAmplitude_contDiffOn ha hL) isOpen_domain (nullCirclePoint_mem_domain t φ))
    (c2_at (doubleNullPlus_contDiffOn ha) isOpen_angularDomain (nullCirclePoint_mem_angularDomain t φ))
    (c2_at (doubleNullMinus_contDiffOn ha) isOpen_angularDomain (nullCirclePoint_mem_angularDomain t φ))
    (quadraticAmplitude_zeroJet a Q t φ) (quadraticAmplitude_zeroJet a L t φ)
    (quadraticAmplitude_firstJet ha hQ t φ) (quadraticAmplitude_firstJet ha hL t φ)
    (nullCirclePoint_mem_domain t φ) hform

/-- All coframe regularity, actual amplitude Hessians and the canonical affine scale are proved here.
Only the actual receiving metric, its definition germ, and its domain membership remain inputs. -/
theorem quadraticMetric_Rm_screen {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hp : ∀ t, 0 < a t) {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
    (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j))
    (N : LorentzMetric E4) (t φ : ℝ) (hN : nullCirclePoint t φ ∈ N.U)
    (hform : N.g =ᶠ[𝓝 (nullCirclePoint t φ)] quadraticMetricField a Q L) (i j : Fin 2) :
    N.Rm (nullCirclePoint t φ) (nullPointScreen a t j) (nullPointK a t φ) (nullPointK a t φ)
      (nullPointScreen a t i) -
      (metric a ha hp).Rm (nullCirclePoint t φ) (nullPointScreen a t j) (nullPointK a t φ)
        (nullPointK a t φ) (nullPointScreen a t i) = (Q t i j + Q t j i) / (2 * a t ^ 2) := by
  have hA : a t ≠ 0 := (hp t).ne'
  have h := LorentzMetric.doubleCoframe_Rm_screen
    (M := metric a ha hp) (N := N)
    (c2_at (quadraticAmplitude_contDiffOn ha hQ) isOpen_domain (nullCirclePoint_mem_domain t φ))
    (c2_at (quadraticAmplitude_contDiffOn ha hL) isOpen_domain (nullCirclePoint_mem_domain t φ))
    (c2_at (doubleNullPlus_contDiffOn ha) isOpen_angularDomain (nullCirclePoint_mem_angularDomain t φ))
    (c2_at (doubleNullMinus_contDiffOn ha) isOpen_angularDomain (nullCirclePoint_mem_angularDomain t φ))
    (quadraticAmplitude_zeroJet a Q t φ) (quadraticAmplitude_zeroJet a L t φ)
    (quadraticAmplitude_firstJet ha hQ t φ) (quadraticAmplitude_firstJet ha hL t φ)
    (nullCirclePoint_mem_domain t φ) hform hN (nullPointK a t φ) (nullPointScreen a t i)
    (nullPointScreen a t j) (doubleNullPlus_nullPointScreen a t φ i)
    (doubleNullPlus_nullPointScreen a t φ j) (doubleNullMinus_nullPointScreen a t φ i)
    (doubleNullMinus_nullPointScreen a t φ j)
  rw [quadraticAmplitude_secondJet_screen ha hQ t φ hA,
    quadraticAmplitude_secondJet_screen ha hL t φ hA,
    doubleNullPlus_nullPointK a t φ hA, doubleNullMinus_nullPointK a t φ hA] at h
  convert h using 1 <;> field_simp [hA] <;> ring

/-- A pointwise matrix of the actual receiving metric and its constructed curvature. -/
noncomputable def quadraticPointTidal (N : LorentzMetric E4) (a : ℝ → ℝ)
    (t φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  N.g (nullCirclePoint t φ) (nullPointScreen a t i)
    (N.riem (nullCirclePoint t φ) (nullPointScreen a t j) (nullPointK a t φ) (nullPointK a t φ))

theorem quadraticPointTidal_eq {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hp : ∀ t, 0 < a t) {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
    (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j))
    (N : LorentzMetric E4) (t φ : ℝ) (hN : nullCirclePoint t φ ∈ N.U)
    (hform : N.g =ᶠ[𝓝 (nullCirclePoint t φ)] quadraticMetricField a Q L) :
    quadraticPointTidal N a t φ = nullPointTidalScalar a t • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (2 * a t ^ 2)⁻¹ • (Q t + (Q t).transpose) := by
  ext i j
  have hbase : (metric a ha hp).Rm (nullCirclePoint t φ) (nullPointScreen a t j)
      (nullPointK a t φ) (nullPointK a t φ) (nullPointScreen a t i) =
      nullPointTidalScalar a t * (if i = j then 1 else 0) := by
    rw [LorentzMetric.Rm, (metric a ha hp).symm (nullCirclePoint_mem_domain t φ)]
    have h := congrFun (congrFun (nullPointTidal_eq a ha hp t φ) i) j
    change g a (nullCirclePoint t φ) (nullPointScreen a t i)
      ((metric a ha hp).riem (nullCirclePoint t φ) (nullPointScreen a t j)
        (nullPointK a t φ) (nullPointK a t φ)) = _
    simpa only [nullPointTidal, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using h
  have h := quadraticMetric_Rm_screen ha hp hQ hL N t φ hN hform i j
  rw [hbase, div_eq_mul_inv] at h
  simp only [quadraticPointTidal, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.transpose_apply, smul_eq_mul]
  rw [N.symm hN]
  change N.Rm (nullCirclePoint t φ) (nullPointScreen a t j) (nullPointK a t φ)
    (nullPointK a t φ) (nullPointScreen a t i) = _
  nlinarith

/-- Symmetry of the chosen coefficient is a separate, explicit hypothesis. -/
theorem quadraticPointTidal_eq_of_symm {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hp : ∀ t, 0 < a t) {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
    (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j))
    (N : LorentzMetric E4) (t φ : ℝ) (hN : nullCirclePoint t φ ∈ N.U)
    (hform : N.g =ᶠ[𝓝 (nullCirclePoint t φ)] quadraticMetricField a Q L)
    (hQsym : (Q t).transpose = Q t) :
    quadraticPointTidal N a t φ = nullPointTidalScalar a t • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (a t ^ 2)⁻¹ • Q t := by
  rw [quadraticPointTidal_eq ha hp hQ hL N t φ hN hform, hQsym]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [(hp t).ne'] <;> ring

end SingularityLab.Geometry.RadialWarp
