import SingularityLab.Geometry.RadialWarpQuadraticMetric
import SingularityLab.Geometry.Frame

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set Filter Topology ContinuousLinearMap
open Minkowski (E4)

/-- Nullity of the already fixed actual affine point tangent, without resetting its scale. -/
theorem nullPointK_g_zero (a : ℝ → ℝ) (t φ : ℝ) (hA : a t ≠ 0) :
    g a (nullCirclePoint t φ) (nullPointK a t φ) (nullPointK a t φ) = 0 := by
  rw [nullPointK, nullCircleVector_g]
  simp only [div_pow]
  field_simp [hA] <;> ring

/-- The real constructed trace Ricci, with every point-frame pairing proved from the actual metric germ.
No Q symmetry is required, and no frame/curvature field is supplied externally. -/
theorem quadraticMetric_ricci_null_trace {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hp : ∀ t, 0 < a t) {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
    (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j))
    (N : LorentzMetric E4) (t φ : ℝ) (hN : nullCirclePoint t φ ∈ N.U)
    (hform : N.g =ᶠ[𝓝 (nullCirclePoint t φ)] quadraticMetricField a Q L) :
    N.ricci (nullCirclePoint t φ) (nullPointK a t φ) (nullPointK a t φ) =
      (quadraticPointTidal N a t φ).trace := by
  have hA : a t ≠ 0 := (hp t).ne'
  have h0 := (quadraticMetric_firstJet ha hp hQ hL N t φ hform).1
  change N.g (nullCirclePoint t φ) = g a (nullCirclePoint t φ) at h0
  have hk : N.g (nullCirclePoint t φ) (nullPointK a t φ) (nullPointK a t φ) = 0 := by
    rw [h0]
    exact nullPointK_g_zero a t φ hA
  have hl : N.g (nullCirclePoint t φ) (nullPointL a t φ) (nullPointL a t φ) = 0 := by
    rw [h0]
    exact nullPointL_g_self a t φ
  have hkl : N.g (nullCirclePoint t φ) (nullPointK a t φ) (nullPointL a t φ) = -1 := by
    rw [h0]
    exact nullPointK_g_l a t φ hA
  have hke : ∀ i : Fin 2,
      N.g (nullCirclePoint t φ) (nullPointK a t φ) (nullPointScreen a t i) = 0 := by
    intro i
    rw [h0, g_symm]
    exact nullPointScreen_g_k a t φ i
  have hle : ∀ i : Fin 2,
      N.g (nullCirclePoint t φ) (nullPointL a t φ) (nullPointScreen a t i) = 0 := by
    intro i
    rw [h0, g_symm]
    exact nullPointScreen_g_l a t φ i
  have hee : ∀ i j : Fin 2,
      N.g (nullCirclePoint t φ) (nullPointScreen a t i) (nullPointScreen a t j) =
        if i = j then 1 else 0 := by
    intro i j
    rw [h0]
    exact nullPointScreen_g a t φ hA i j
  have htrace := N.ricci_null (d := 2) hN hk hl hkl hke hle hee
    (by simpa using Minkowski.finrank_E4)
  simpa only [Matrix.trace, Matrix.diag_apply, quadraticPointTidal] using htrace

/-- Actual Ricci of the same receiving metric, not an assumed trace equality.
The antisymmetric part of Q disappears under the actual finite matrix trace. -/
theorem quadraticMetric_ricci_null {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hp : ∀ t, 0 < a t) {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
    (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j))
    (N : LorentzMetric E4) (t φ : ℝ) (hN : nullCirclePoint t φ ∈ N.U)
    (hform : N.g =ᶠ[𝓝 (nullCirclePoint t φ)] quadraticMetricField a Q L) :
    N.ricci (nullCirclePoint t φ) (nullPointK a t φ) (nullPointK a t φ) =
      2 * nullPointTidalScalar a t + (Q t).trace / a t ^ 2 := by
  rw [quadraticMetric_ricci_null_trace ha hp hQ hL N t φ hN hform,
    quadraticPointTidal_eq ha hp hQ hL N t φ hN hform]
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_transpose,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  norm_num <;> field_simp [(hp t).ne'] <;> ring

end SingularityLab.Geometry.RadialWarp
