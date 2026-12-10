import SingularityLab.Geometry.C2NullParallelFrameChange

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry
open Set Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

/-- Actual R kills the tangent in its input and pairs trivially with that tangent. -/
theorem tidal_matrix_congruence_of_expansion (M : LorentzMetricC2 E) (x k : E) (hx : x ∈ M.U)
    (e f : Fin 2 → E) (O : Matrix (Fin 2) (Fin 2) ℝ) (η : Fin 2 → ℝ)
    (hf : ∀ j, f j = ∑ n, O n j • e n + η j • k) :
    Matrix.of (fun i j => M.g x (f i) (M.riem x (f j) k k)) =
      Oᵀ * Matrix.of (fun i j => M.g x (e i) (M.riem x (e j) k k)) * O := by
  have hR (j : Fin 2) : M.riem x (f j) k k = ∑ n, O n j • M.riem x (e n) k k := by
    change M.riemOp x k k (f j) = _
    rw [hf j]
    simp [map_add, map_sum, map_smul, LorentzMetricC2.riemOp_apply, M.riem_self]
  have hRk (n : Fin 2) : M.g x k (M.riem x (e n) k k) = 0 :=
    M.g_riem_tangent hx (e n) k
  ext i j
  change M.g x (f i) (M.riem x (f j) k k) = _
  rw [hf i, hR j]
  simp only [map_add, map_sum, map_smul, _root_.add_apply, _root_.smul_apply,
    FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, hRk, mul_zero,
    Finset.sum_const_zero, add_zero]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  ring

end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X} {γ : ℝ → X} {D : Set ℝ}
  {l l' : ℝ → E} {e f : Fin 2 → ℝ → E} {t₀ : ℝ}

/-- K_new=O^T K_old O on the same actual D, with the same legal anchor. -/
theorem tidalA_nullFrame_const_covariance (hF : S.IsNullFrameAlong γ l e D)
    (hF' : S.IsNullFrameAlong γ l' f D) (hdim : Module.finrank ℝ E = 4)
    (ht₀ : t₀ ∈ D) {t : ℝ} (ht : t ∈ D) :
    S.tidalA γ f t = (S.nullFrameOverlap γ e f t₀)ᵀ * S.tidalA γ e t *
      S.nullFrameOverlap γ e f t₀ := by
  have h := (S.met (γ t)).tidal_matrix_congruence_of_expansion
    (chartAt E (γ t) (γ t)) (vel γ t) (S.met_mem_U (γ t))
    (fun i => e i t) (fun j => f j t) (S.nullFrameOverlap γ e f t₀)
    (S.nullFrameTangential γ l f t₀)
    (fun j => nullFrame_expand_const hF hF' hdim ht₀ ht j)
  ext i j
  simpa only [tidalA, gA, riemA, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    using congrFun (congrFun h i) j


end LorentzSpacetimeC2
end SingularityLab.Geometry
