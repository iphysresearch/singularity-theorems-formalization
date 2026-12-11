import Mathlib

/-!
# SG-02 C (matrix layer): entrywise calculus of matrix-valued functions

`HasMDerivAt A A' t` means every entry `s ↦ A s i j` has derivative `A' i j` at `t` (a genuine
`HasDerivAt`; no norm on matrices is chosen).  Proved: sums, products, transpose, trace,
**Jacobi's formula** `(det A)' = tr (adj A · A')` (`HasMDerivAt.det`, from the Leibniz expansion and
Cramer's rule), and the derivative of the inverse on the open set `det A ≠ 0`
(`HasMDerivAt.inv`), `(A⁻¹)' = −A⁻¹ A' A⁻¹` — no value of `A⁻¹` at a singular point is used.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Entrywise derivative of a matrix-valued function. -/
def HasMDerivAt (A : ℝ → Matrix n n ℝ) (A' : Matrix n n ℝ) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t

namespace HasMDerivAt

variable {A B : ℝ → Matrix n n ℝ} {A' B' : Matrix n n ℝ} {t : ℝ}

theorem unique {X : Matrix n n ℝ} (h1 : HasMDerivAt A A' t) (h2 : HasMDerivAt A X t) :
    A' = X := by
  ext i j
  exact (h1 i j).unique (h2 i j)

theorem const (C : Matrix n n ℝ) (t : ℝ) : HasMDerivAt (fun _ => C) 0 t := fun i j => by
  simpa using hasDerivAt_const t (C i j)

theorem add (hA : HasMDerivAt A A' t) (hB : HasMDerivAt B B' t) :
    HasMDerivAt (fun s => A s + B s) (A' + B') t := fun i j => by
  exact (hA i j).fun_add (hB i j)

theorem sub (hA : HasMDerivAt A A' t) (hB : HasMDerivAt B B' t) :
    HasMDerivAt (fun s => A s - B s) (A' - B') t := fun i j => by
  exact (hA i j).fun_sub (hB i j)

theorem neg (hA : HasMDerivAt A A' t) : HasMDerivAt (fun s => -A s) (-A') t := fun i j => by
  exact (hA i j).fun_neg

theorem mul (hA : HasMDerivAt A A' t) (hB : HasMDerivAt B B' t) :
    HasMDerivAt (fun s => A s * B s) (A' * B t + A t * B') t := fun i j => by
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => by
    convert (hA i k).fun_mul (hB k j) using 1

theorem transpose (hA : HasMDerivAt A A' t) : HasMDerivAt (fun s => (A s)ᵀ) A'ᵀ t :=
  fun i j => hA j i

theorem trace (hA : HasMDerivAt A A' t) : HasDerivAt (fun s => (A s).trace) A'.trace t := by
  simp only [Matrix.trace, Matrix.diag]
  exact HasDerivAt.fun_sum fun i _ => hA i i

theorem continuousAt (hA : HasMDerivAt A A' t) (i j : n) : ContinuousAt (fun s => A s i j) t :=
  (hA i j).continuousAt

theorem congr_of_eventuallyEq (hA : HasMDerivAt A A' t) (h : B =ᶠ[𝓝 t] A) :
    HasMDerivAt B A' t := fun i j =>
  (hA i j).congr_of_eventuallyEq (h.mono fun s hs => by show B s i j = A s i j; rw [hs])

/-- Derivative of a single Leibniz term. -/
theorem hasDerivAt_prod_perm (hA : HasMDerivAt A A' t) (σ : Equiv.Perm n) :
    HasDerivAt (fun s => ∏ i, A s (σ i) i)
      (∑ i, (∏ j ∈ univ.erase i, A t (σ j) j) * A' (σ i) i) t := by
  have h := HasDerivAt.fun_finsetProd (u := univ) (f := fun i s => A s (σ i) i)
    (f' := fun i => A' (σ i) i) (x := t) fun i _ => hA (σ i) i
  simpa [Finset.prod_apply, smul_eq_mul] using h

/-- Expansion of `det (updateCol A i c)` along the replaced column. -/
theorem det_updateCol_eq (M : Matrix n n ℝ) (i : n) (c : n → ℝ) :
    (M.updateCol i c).det =
      ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (c (σ i) * ∏ j ∈ univ.erase i, M (σ j) j) := by
  rw [Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
  simp only [Matrix.updateCol_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)]

/-- **Jacobi's formula** `(det A)' = tr (adj A · A')`. -/
theorem det (hA : HasMDerivAt A A' t) :
    HasDerivAt (fun s => (A s).det) ((A t).adjugate * A').trace t := by
  have h : HasDerivAt (fun s => ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i, A s (σ i) i)
      (∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ i, (∏ j ∈ univ.erase i, A t (σ j) j) * A' (σ i) i) t :=
    HasDerivAt.fun_sum fun σ _ => (hA.hasDerivAt_prod_perm σ).const_mul _
  have hfun : (fun s => (A s).det) = fun s => ∑ σ : Equiv.Perm n,
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A s (σ i) i := by
    funext s; rw [Matrix.det_apply']
  rw [hfun]
  convert h using 1
  -- identify the derivative with `tr (adj A · A')`
  have htr : ((A t).adjugate * A').trace =
      ∑ i, ((A t).updateCol i (fun k => A' k i)).det := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    simp [Matrix.mulVec, dotProduct]
  rw [htr]
  simp only [det_updateCol_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Entrywise derivative of `s ↦ (A s).updateRow j c` for a constant row `c`. -/
theorem updateRow_const (hA : HasMDerivAt A A' t) (j : n) (c : n → ℝ) :
    HasMDerivAt (fun s => (A s).updateRow j c) (A'.updateRow j 0) t := fun i k => by
  by_cases hij : i = j
  · subst hij
    simpa using hasDerivAt_const t (c k)
  · simpa [Matrix.updateRow_ne hij] using hA i k

/-- Derivative of the inverse at a point where `det A ≠ 0`:
`(A⁻¹)' = −A⁻¹ A' A⁻¹`. -/
theorem inv (hA : HasMDerivAt A A' t) (hdet : (A t).det ≠ 0) :
    HasMDerivAt (fun s => (A s)⁻¹) (-((A t)⁻¹ * A' * (A t)⁻¹)) t := by
  -- entries of `A⁻¹` are differentiable at `t`
  have hdetd : HasDerivAt (fun s => (A s).det) ((A t).adjugate * A').trace t := hA.det
  have hentry : ∀ i j, DifferentiableAt ℝ (fun s => (A s)⁻¹ i j) t := by
    intro i j
    have hadj : DifferentiableAt ℝ (fun s => (A s).adjugate i j) t := by
      simp only [Matrix.adjugate_apply]
      exact (hA.updateRow_const j (Pi.single i 1)).det.differentiableAt
    have : (fun s => (A s)⁻¹ i j) = fun s => ((A s).det)⁻¹ * (A s).adjugate i j := by
      funext s
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
      simp [smul_eq_mul]
    rw [this]
    exact (hdetd.differentiableAt.inv hdet).mul hadj
  set X : Matrix n n ℝ := fun i j => deriv (fun s => (A s)⁻¹ i j) t
  have hX : HasMDerivAt (fun s => (A s)⁻¹) X t := fun i j => (hentry i j).hasDerivAt
  -- `A⁻¹ A = 1` near `t`
  have hev : (fun s => (A s)⁻¹ * A s) =ᶠ[𝓝 t] fun _ => (1 : Matrix n n ℝ) := by
    have hc : ContinuousAt (fun s => (A s).det) t := hdetd.continuousAt
    filter_upwards [hc.eventually_ne hdet] with s hs
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hs)
  have h1 := (hX.mul hA).unique ((const 1 t).congr_of_eventuallyEq hev)
  have hAA : A t * (A t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)
  have hXeq : X = -((A t)⁻¹ * A' * (A t)⁻¹) := by
    have h2 : X * A t * (A t)⁻¹ = -((A t)⁻¹ * A') * (A t)⁻¹ := by
      rw [eq_neg_of_add_eq_zero_left h1]
    rw [Matrix.mul_assoc, hAA, Matrix.mul_one] at h2
    rw [h2, Matrix.neg_mul]
  rw [← hXeq]
  exact hX

end HasMDerivAt

end SingularityLab.MatrixODE
