import SingularityLab.MatrixODE.Riccati
import SingularityLab.Scalar.LocalBudget

/-!
# SG-02 D1/D2 (matrix layer): volume amplitude on the no-focal branch and budget focusing

On the branch where `r(t) = det A(t) / det A(t₀) > 0`, the amplitude
`W = exp (log r / d) = r^{1/d}` (`amplitude_eq_rpow`) satisfies

* `W > 0`, `W(t₀) = 1`, `W' = W θ / d` (`hasDerivAt_amplitude`, via Jacobi's formula), i.e.
  `θ = d W'/W`;
* `(W θ/d)' = −(tr K + ‖Σ‖²_F) W / d` (`hasDerivAt_amplitude_deriv`, from the Riccati equation).

Every derivative is taken at a point of the branch (`r > 0`, hence `det A ≠ 0`); no value of a
total inverse / logarithm at a singular point is used.

`matrix_budget_focusing`: if `A(t₀)` is invertible with zero Wronskian, `θ(t₀) = −dκ`,
`tr K ≥ −d a` on `[t₀,t₁]` and the budget conditions hold, then `det A` vanishes somewhere in
`(t₀,t₁]`.  The proof argues by contradiction: if `det A ≠ 0` on `(t₀,t₁]`, then `W` and `W' = Wθ/d` have
genuine two-sided derivatives at every point of `[t₀,t₁]` and `W''` is continuous on `[t₀,t₁]`
(this closed-interval regularity is all that the interval-local budget theorem
`budget_no_positive` needs) — no `C²` extension across a focal point is required.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set

variable {d : ℕ}

/-- `det A(t) / det A(t₀)`. -/
noncomputable def detRatio (A : ℝ → Matrix (Fin d) (Fin d) ℝ) (t₀ t : ℝ) : ℝ :=
  (A t).det / (A t₀).det

/-- Volume amplitude `W = exp(log r / d)` (equal to `r^{1/d}` on the branch `r > 0`). -/
noncomputable def amplitude (d : ℕ) (A : ℝ → Matrix (Fin d) (Fin d) ℝ) (t₀ t : ℝ) : ℝ :=
  Real.exp (Real.log (detRatio A t₀ t) / d)

variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ t : ℝ}

theorem amplitude_pos : 0 < amplitude d A t₀ t := Real.exp_pos _

theorem amplitude_self (h0 : (A t₀).det ≠ 0) : amplitude d A t₀ t₀ = 1 := by
  simp [amplitude, detRatio, div_self h0]

theorem amplitude_eq_rpow (hr : 0 < detRatio A t₀ t) :
    amplitude d A t₀ t = detRatio A t₀ t ^ ((1 : ℝ) / d) := by
  rw [Real.rpow_def_of_pos hr, amplitude]
  congr 1
  ring

/-- `W^d = r` on the branch. -/
theorem amplitude_pow (hd : d ≠ 0) (hr : 0 < detRatio A t₀ t) :
    amplitude d A t₀ t ^ d = detRatio A t₀ t := by
  rw [amplitude, ← Real.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hd), Real.exp_log hr]

/-- `(det A)' = det A · θ` (Jacobi's formula on the branch `det A ≠ 0`). -/
theorem hasDerivAt_det_theta (hA : HasMDerivAt A (P t) t) (hdet : (A t).det ≠ 0) :
    HasDerivAt (fun s => (A s).det) ((A t).det * theta (A t) (P t)) t := by
  refine hA.det.congr_deriv ?_
  have hadj : (A t).adjugate = (A t).det • (A t)⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hdet, one_smul]
  rw [hadj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, theta, expTensor,
    Matrix.trace_mul_comm]

/-- **`W' = W θ / d`** on the branch `r > 0`. -/
theorem hasDerivAt_amplitude (hA : HasMDerivAt A (P t) t) (h0 : (A t₀).det ≠ 0)
    (hr : 0 < detRatio A t₀ t) :
    HasDerivAt (amplitude d A t₀) (amplitude d A t₀ t * theta (A t) (P t) / d) t := by
  have hdet : (A t).det ≠ 0 := by
    intro h; simp [detRatio, h] at hr
  have hratio : HasDerivAt (fun s => detRatio A t₀ s)
      ((A t).det * theta (A t) (P t) / (A t₀).det) t :=
    (hasDerivAt_det_theta hA hdet).div_const _
  have hlog := hratio.log hr.ne'
  have hexp := (hlog.div_const (d : ℝ)).exp
  refine hexp.congr_deriv ?_
  simp only [amplitude, detRatio] at *
  field_simp

/-- **`θ = d W' / W`**. -/
theorem theta_eq_amplitude (hd : d ≠ 0) (hA : HasMDerivAt A (P t) t) (h0 : (A t₀).det ≠ 0)
    (hr : 0 < detRatio A t₀ t) :
    theta (A t) (P t) = d * deriv (amplitude d A t₀) t / amplitude d A t₀ t := by
  rw [(hasDerivAt_amplitude hA h0 hr).deriv]
  have := (amplitude_pos (d := d) (A := A) (t₀ := t₀) (t := t)).ne'
  field_simp

/-- **Second derivative of the amplitude**: `(W θ/d)' = −(tr K + ‖Σ‖²_F) W / d`. -/
theorem hasDerivAt_amplitude_deriv (hd : d ≠ 0) (hA : HasMDerivAt A (P t) t)
    (hP : HasMDerivAt P (-(K t * A t)) t) (h0 : (A t₀).det ≠ 0) (hr : 0 < detRatio A t₀ t)
    (hB : (expTensor (A t) (P t))ᵀ = expTensor (A t) (P t)) :
    HasDerivAt (fun s => amplitude d A t₀ s * theta (A s) (P s) / d)
      (-((K t).trace + frobSq (shear (A t) (P t))) * amplitude d A t₀ t / d) t := by
  have hdet : (A t).det ≠ 0 := by
    intro h; simp [detRatio, h] at hr
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have h1 := hasDerivAt_amplitude (d := d) hA h0 hr
  have h2 := raychaudhuri hd' hA hP hdet hB
  refine ((h1.mul h2).div_const (d : ℝ)).congr_deriv ?_
  field_simp
  ring

/-- Continuity of `‖Σ‖²_F` along the branch (from the Riccati derivative of `B`). -/
theorem continuousAt_frobSq_shear {X : Matrix (Fin d) (Fin d) ℝ}
    (hB : HasMDerivAt (fun s => expTensor (A s) (P s)) X t) :
    ContinuousAt (fun s => frobSq (shear (A s) (P s))) t := by
  have hBc : ∀ i j, ContinuousAt (fun s => expTensor (A s) (P s) i j) t := hB.continuousAt
  have hθc : ContinuousAt (fun s => theta (A s) (P s)) t := hB.trace.continuousAt
  simp only [frobSq, shear, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact ((hBc i j).sub ((hθc.div_const _).mul continuousAt_const)).pow 2

/-- **Budget focusing for Jacobi matrix systems** (matrix layer; `K` symmetric, arbitrary).
If `A(t₀)` is invertible with zero Wronskian, `θ(t₀) = −dκ`, `tr K ≥ −d a` on `[t₀,t₁]` and the
budget conditions hold, then `det A` vanishes somewhere in `(t₀, t₁]`. -/
theorem matrix_budget_focusing {S : Set ℝ} (hSo : IsOpen S) (hSc : IsPreconnected S)
    {t₁ κ : ℝ} {a : ℝ → ℝ} (hd : 0 < d) (hsub : Icc t₀ t₁ ⊆ S)
    (hA : ∀ t ∈ S, HasMDerivAt A (P t) t) (hP : ∀ t ∈ S, HasMDerivAt P (-(K t * A t)) t)
    (hK : ∀ t ∈ S, (K t)ᵀ = K t) (hKc : ContinuousOn (fun t => (K t).trace) (Icc t₀ t₁))
    (h0 : (A t₀).det ≠ 0) (hW0 : wronskian (A t₀) (P t₀) = 0)
    (hθ0 : theta (A t₀) (P t₀) = -(d * κ))
    (ha_cont : ContinuousOn a (Icc t₀ t₁)) (ha_nonneg : ∀ t ∈ Icc t₀ t₁, 0 ≤ a t)
    (hRic : ∀ t ∈ Icc t₀ t₁, -(d * a t) ≤ (K t).trace)
    (hbudget : ∫ t in t₀..t₁, a t < κ) (hlen : 1 ≤ (κ - ∫ t in t₀..t₁, a t) * (t₁ - t₀)) :
    ∃ t ∈ Ioc t₀ t₁, (A t).det = 0 := by
  by_contra hno
  push Not at hno
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hT : t₀ < t₁ := by
    by_contra h
    push Not at h
    have : (κ - ∫ t in t₀..t₁, a t) * (t₁ - t₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have ht₀ : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl, hT.le⟩
  have hdet : ∀ t ∈ Icc t₀ t₁, (A t).det ≠ 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; exact h0
    · exact hno t ⟨h, ht.2⟩
  -- the determinant ratio stays positive (intermediate value theorem)
  have hrc : ContinuousOn (fun t => detRatio A t₀ t) (Icc t₀ t₁) := fun t ht =>
    ((hA t (hsub ht)).det.continuousAt.div_const _).continuousWithinAt
  have hr : ∀ t ∈ Icc t₀ t₁, 0 < detRatio A t₀ t := by
    intro t ht
    by_contra hle
    push Not at hle
    obtain ⟨c, hc, hc0⟩ : (0 : ℝ) ∈ (fun t => detRatio A t₀ t) '' Icc t₀ t :=
      intermediate_value_Icc' ht.1 (hrc.mono (Icc_subset_Icc le_rfl ht.2))
        ⟨hle, by simp [detRatio, div_self h0]⟩
    have hcI : c ∈ Icc t₀ t₁ := ⟨hc.1, hc.2.trans ht.2⟩
    exact hdet c hcI (by simpa [detRatio, h0] using hc0)
  -- zero Wronskian everywhere, hence symmetric `B`
  have hWr : ∀ t ∈ Icc t₀ t₁, wronskian (A t) (P t) = 0 := fun t ht => by
    rw [wronskian_const hSo hSc hA hP hK (hsub ht) (hsub ht₀), hW0]
  have hB : ∀ t ∈ Icc t₀ t₁, (expTensor (A t) (P t))ᵀ = expTensor (A t) (P t) :=
    fun t ht => B_symm (hWr t ht) (hdet t ht)
  set W := amplitude d A t₀
  set W' : ℝ → ℝ := fun s => amplitude d A t₀ s * theta (A s) (P s) / d
  set W'' : ℝ → ℝ := fun s =>
    -((K s).trace + frobSq (shear (A s) (P s))) * amplitude d A t₀ s / d
  have hWd : ∀ t ∈ Icc t₀ t₁, HasDerivAt W (W' t) t := fun t ht =>
    hasDerivAt_amplitude (hA t (hsub ht)) h0 (hr t ht)
  have hW'd : ∀ t ∈ Icc t₀ t₁, HasDerivAt W' (W'' t) t := fun t ht =>
    hasDerivAt_amplitude_deriv hd.ne' (hA t (hsub ht)) (hP t (hsub ht)) h0 (hr t ht) (hB t ht)
  have hW''c : ContinuousOn W'' (Icc t₀ t₁) := by
    intro t ht
    have hσ := continuousAt_frobSq_shear (riccati (hA t (hsub ht)) (hP t (hsub ht)) (hdet t ht))
    refine ContinuousWithinAt.div_const ?_ _
    exact ((hKc t ht).add hσ.continuousWithinAt).neg.mul (hWd t ht).continuousAt.continuousWithinAt
  have hcmp : ∀ t ∈ Icc t₀ t₁, W'' t ≤ a t * W t := by
    intro t ht
    have hσ := frobSq_nonneg (shear (A t) (P t))
    have hWp : 0 < W t := amplitude_pos
    have h1 : -((K t).trace + frobSq (shear (A t) (P t))) ≤ d * a t := by
      linarith [hRic t ht]
    show -((K t).trace + frobSq (shear (A t) (P t))) * W t / d ≤ a t * W t
    rw [div_le_iff₀ hdpos]
    nlinarith
  refine Scalar.budget_no_positive (W := W) (W' := W') (W'' := W'')
    (fun t ht => (hWd t ht).hasDerivWithinAt) (fun t ht => (hW'd t ht).hasDerivWithinAt) hW''c
    ha_cont ha_nonneg (amplitude_self h0) ?_ hcmp hbudget hlen (fun _ _ => amplitude_pos)
  show amplitude d A t₀ t₀ * theta (A t₀) (P t₀) / d = -κ
  rw [amplitude_self h0, hθ0]
  field_simp

end SingularityLab.MatrixODE
