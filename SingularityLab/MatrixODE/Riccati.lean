import SingularityLab.MatrixODE.Calculus

/-!
# SG-02 C (matrix layer): Riccati, Wronskian, shear and the traced Raychaudhuri identity

**Matrix layer only.**  `K` here is an arbitrary symmetric matrix function; the geometric
instantiation (`K_{ij} = g(E_i, R(E_j,T)T)`, `A` from genuine Jacobi fields in a parallel frame) is
done in `SingularityLab.Geometry.Frame` / `SingularityLab.Geometry.Raychaudhuri`.

For `A' = P`, `P' = −K A` (entrywise genuine derivatives) on the branch `det A ≠ 0`:

* `riccati`: `B = P A⁻¹` satisfies `B' = −K − B²`;
* `wronskian_hasMDerivAt`: `Wr = Aᵀ P − Pᵀ A` has derivative `0` (uses `Kᵀ = K`);
  `B_symm`: `Wr = 0 ⇒ Bᵀ = B` (no irrotationality is assumed for general Jacobi tensors);
* `trace_sq_eq`: `tr(B²) = θ²/d + ‖Σ‖²_F` with `θ = tr B`, `Σ = B − (θ/d) I`, `tr Σ = 0`;
* `raychaudhuri`: `θ' = −θ²/d − ‖Σ‖²_F − tr K` for any `d ≠ 0` (no fixed coefficient).
* `frame_change`: replacing `A, P, K` by `O A, O P, O K Oᵀ` for a constant orthogonal `O` leaves
  `θ`, `‖Σ‖²_F` and `det A(t)/det A(t₀)` unchanged.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology

variable {d : ℕ}

/-- Expansion tensor `B = P A⁻¹`. -/
noncomputable def expTensor (A P : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := P * A⁻¹

/-- Expansion `θ = tr B`. -/
noncomputable def theta (A P : Matrix (Fin d) (Fin d) ℝ) : ℝ := (expTensor A P).trace

/-- Shear `Σ = B − (θ/d) I`. -/
noncomputable def shear (A P : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  expTensor A P - (theta A P / d) • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Squared Frobenius norm. -/
def frobSq (S : Matrix (Fin d) (Fin d) ℝ) : ℝ := ∑ i, ∑ j, S i j ^ 2

theorem frobSq_nonneg (S : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ frobSq S :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Wronskian `Aᵀ P − Pᵀ A`. -/
def wronskian (A P : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := Aᵀ * P - Pᵀ * A

variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ}

theorem _root_.SingularityLab.MatrixODE.HasMDerivAt.congr_deriv {n : Type*} [Fintype n]
    [DecidableEq n] {A : ℝ → Matrix n n ℝ} {X Y : Matrix n n ℝ} (h : HasMDerivAt A X t)
    (e : X = Y) : HasMDerivAt A Y t := e ▸ h

theorem orth_comm {O : Matrix (Fin d) (Fin d) ℝ} (hO : Oᵀ * O = 1) : O * Oᵀ = 1 :=
  (mul_eq_one_comm_of_card_eq (Fin d) (Fin d) ℝ rfl).mp hO

/-- **Matrix Riccati equation** on the branch `det A ≠ 0`. -/
theorem riccati (hA : HasMDerivAt A (P t) t) (hP : HasMDerivAt P (-(K t * A t)) t)
    (hdet : (A t).det ≠ 0) :
    HasMDerivAt (fun s => expTensor (A s) (P s))
      (-K t - expTensor (A t) (P t) * expTensor (A t) (P t)) t := by
  have h := hP.mul (hA.inv hdet)
  have hAA : A t * (A t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)
  refine h.congr_deriv ?_
  simp only [expTensor, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, hAA, Matrix.mul_one]
  abel

/-- The Wronskian has zero derivative when `K` is symmetric. -/
theorem wronskian_hasMDerivAt (hA : HasMDerivAt A (P t) t) (hP : HasMDerivAt P (-(K t * A t)) t)
    (hK : (K t)ᵀ = K t) :
    HasMDerivAt (fun s => wronskian (A s) (P s)) 0 t := by
  have h := (hA.transpose.mul hP).sub (hP.transpose.mul hA)
  refine h.congr_deriv ?_
  simp only [Matrix.transpose_neg, Matrix.transpose_mul, hK, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]
  abel

/-- **Wronskian conservation** on an open connected parameter set. -/
theorem wronskian_const {S : Set ℝ} (hSo : IsOpen S) (hSc : IsPreconnected S)
    (hA : ∀ t ∈ S, HasMDerivAt A (P t) t) (hP : ∀ t ∈ S, HasMDerivAt P (-(K t * A t)) t)
    (hK : ∀ t ∈ S, (K t)ᵀ = K t) {s u : ℝ} (hs : s ∈ S) (hu : u ∈ S) :
    wronskian (A s) (P s) = wronskian (A u) (P u) := by
  ext i j
  have hd : ∀ r ∈ S, HasDerivAt (fun r => wronskian (A r) (P r) i j) 0 r := fun r hr => by
    simpa using wronskian_hasMDerivAt (hA r hr) (hP r hr) (hK r hr) i j
  exact hSo.is_const_of_deriv_eq_zero hSc
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) hs hu

/-- Zero Wronskian makes the expansion tensor symmetric. -/
theorem B_symm {A₀ P₀ : Matrix (Fin d) (Fin d) ℝ} (hW : wronskian A₀ P₀ = 0) (hdet : A₀.det ≠ 0) :
    (expTensor A₀ P₀)ᵀ = expTensor A₀ P₀ := by
  have hu : IsUnit A₀.det := isUnit_iff_ne_zero.2 hdet
  have h1 : A₀ᵀ * P₀ = P₀ᵀ * A₀ := sub_eq_zero.1 hW
  have h2 : P₀ᵀ = A₀ᵀ * P₀ * A₀⁻¹ := by
    rw [h1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  have hu' : IsUnit A₀ᵀ.det := by rwa [Matrix.det_transpose]
  simp only [expTensor, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  rw [h2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu', Matrix.one_mul]

/-- `tr Σ = 0`. -/
theorem trace_shear (hd : (d : ℝ) ≠ 0) (A₀ P₀ : Matrix (Fin d) (Fin d) ℝ) :
    (shear A₀ P₀).trace = 0 := by
  simp only [shear, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, theta]
  field_simp
  ring

/-- **Shear decomposition** `tr(B²) = θ²/d + ‖Σ‖²_F` for symmetric `B`. -/
theorem trace_sq_eq (hd : (d : ℝ) ≠ 0) {A₀ P₀ : Matrix (Fin d) (Fin d) ℝ}
    (hB : (expTensor A₀ P₀)ᵀ = expTensor A₀ P₀) :
    (expTensor A₀ P₀ * expTensor A₀ P₀).trace =
      theta A₀ P₀ ^ 2 / d + frobSq (shear A₀ P₀) := by
  set B := expTensor A₀ P₀ with hBdef
  set θ := theta A₀ P₀ with hθ
  have hθ' : θ = ∑ i, B i i := rfl
  have hsymm : ∀ i j, B j i = B i j := fun i j => by
    have := congrFun (congrFun hB i) j
    simpa [Matrix.transpose_apply] using this
  have hl : (B * B).trace = ∑ i, ∑ j, B i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsymm i j]; ring
  have hr : frobSq (shear A₀ P₀) = ∑ i, ∑ j, B i j ^ 2 - θ ^ 2 / d := by
    simp only [frobSq, shear, ← hBdef, ← hθ, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    have : ∀ i j : Fin d, (B i j - θ / d * (if i = j then 1 else 0)) ^ 2 =
        B i j ^ 2 - 2 * (θ / d) * (if i = j then B i j else 0) +
          (θ / d) ^ 2 * (if i = j then 1 else 0) := by
      intro i j; split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← hθ']
    field_simp
    ring
  rw [hl, hr]
  ring

/-- **Raychaudhuri identity (matrix layer)**: on the branch `det A ≠ 0` with `Bᵀ = B`,
`θ' = −θ²/d − ‖Σ‖²_F − tr K`. -/
theorem raychaudhuri (hd : (d : ℝ) ≠ 0) (hA : HasMDerivAt A (P t) t)
    (hP : HasMDerivAt P (-(K t * A t)) t) (hdet : (A t).det ≠ 0)
    (hB : (expTensor (A t) (P t))ᵀ = expTensor (A t) (P t)) :
    HasDerivAt (fun s => theta (A s) (P s))
      (-(theta (A t) (P t) ^ 2 / d) - frobSq (shear (A t) (P t)) - (K t).trace) t := by
  have h : HasDerivAt (fun s => theta (A s) (P s))
      (-K t - expTensor (A t) (P t) * expTensor (A t) (P t)).trace t := (riccati hA hP hdet).trace
  refine h.congr_deriv ?_
  rw [Matrix.trace_sub, Matrix.trace_neg, trace_sq_eq hd hB]
  ring

/-- Expansion tensor under a constant orthogonal change of frame: `B ↦ O B Oᵀ`. -/
theorem expTensor_frame_change {O A₀ P₀ : Matrix (Fin d) (Fin d) ℝ} (hO : Oᵀ * O = 1)
    (_hdet : A₀.det ≠ 0) :
    expTensor (O * A₀) (O * P₀) = O * expTensor A₀ P₀ * Oᵀ := by
  have hO' : O * Oᵀ = 1 := orth_comm hO
  have hinv : (O * A₀)⁻¹ = A₀⁻¹ * Oᵀ := by
    rw [Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hO]
  simp only [expTensor, hinv, Matrix.mul_assoc]

/-- `θ`, `‖Σ‖²_F` are invariant under a constant orthogonal change of frame. -/
theorem theta_frame_change {O A₀ P₀ : Matrix (Fin d) (Fin d) ℝ} (hO : Oᵀ * O = 1)
    (hdet : A₀.det ≠ 0) : theta (O * A₀) (O * P₀) = theta A₀ P₀ := by
  simp only [theta, expTensor_frame_change hO hdet]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hO, Matrix.one_mul]

theorem frobSq_eq_trace (S : Matrix (Fin d) (Fin d) ℝ) : frobSq S = (S * Sᵀ).trace := by
  simp only [frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

theorem shear_frame_change {O A₀ P₀ : Matrix (Fin d) (Fin d) ℝ} (hO : Oᵀ * O = 1)
    (hdet : A₀.det ≠ 0) :
    frobSq (shear (O * A₀) (O * P₀)) = frobSq (shear A₀ P₀) := by
  have hO' : O * Oᵀ = 1 := orth_comm hO
  have hs : shear (O * A₀) (O * P₀) = O * shear A₀ P₀ * Oᵀ := by
    simp only [shear, expTensor_frame_change hO hdet, theta_frame_change hO hdet,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hO']
  rw [frobSq_eq_trace, frobSq_eq_trace, hs]
  set S := shear A₀ P₀
  calc (O * S * Oᵀ * (O * S * Oᵀ)ᵀ).trace = (O * (S * Sᵀ) * Oᵀ).trace := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Oᵀ O, hO, Matrix.one_mul]
    _ = (S * Sᵀ).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hO, Matrix.one_mul]

end SingularityLab.MatrixODE
