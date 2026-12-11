import SingularityLab.MatrixODE.PlateauBudget
import SingularityLab.MatrixODE.AverageControls

/-!
# SG-08 D: real-ODE controls for the finite-window budget

All matrices are `2 × 2`, the start is `a = 0`, and the tidal matrix is the constant `K ≡ −I₂`
(`budgetK t = (-1 : Matrix (Fin 2) (Fin 2) ℝ)`), so the actual Jacobi matrix ODE `A' = P`,
`P' = −K A` is the scalar equation `f'' = f` entry by entry.

* `budgetA t = (cosh t − λ sinh t) • 1`, `budgetP t = (sinh t − λ cosh t) • 1`, with
  `budgetLambda = E(0,1) + 3` (`E(0,1) = ∫_0^2 plateau'²`, the genuine plateau energy).
  Proved below: `A' = P`, `P' = −K A`, `A(0) = 1`, `P(0) = −λ • 1`, zero Wronskian,
  `θ₀ = −2λ < 0`, and `det A(b) = 0` for some `0 < b ≤ 2`, since the budget inequality
  `J₂(tr K,0,1) ≤ 2E(0,1) + 4 < 2λ = −θ₀` holds.
* `not_forwardHalf_neg_two`: the constant trace `−2` does **not** satisfy the forward half-line
  condition (`Q⁺(−2,0,R) ≤ −R`), hence not the two-sided one.  So the same trace/ODE satisfies the
  finite budget and fails the SG-06 half-line condition: the budget is strictly weaker here.
* `flatA t = exp(−t) • 1`, `flatP t = −exp(−t) • 1`: the same ODE with `det A(t) = exp(−2t) > 0`
  for every `t`, `θ₀ = −2 < 0`, zero Wronskian; it satisfies **no** budget
  (`not_plateauFocusingBudget_flat`), proved through the finite criterion.

The strictness obtained here is at the scalar/matrix ODE level only.  It is **not** a strictness
witness for the actual space-time layer 2b or for the complete HP hypothesis package (layer 3),
and SG-07's plane wave is not used as such a witness either.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

/-- The constant tidal matrix `K ≡ −I₂`. -/
noncomputable def budgetK : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ => -1

/-- `λ = E(0,1) + 3`, where `E(0,1) = ∫_0^2 plateau'² ≥ 0`. -/
noncomputable def budgetLambda : ℝ := plateauEnergy 0 1 + 3

/-- `A(t) = (cosh t − λ sinh t) • I₂`. -/
noncomputable def budgetA : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
  fun t => (Real.cosh t - budgetLambda * Real.sinh t) • 1

/-- `P(t) = (sinh t − λ cosh t) • I₂`. -/
noncomputable def budgetP : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
  fun t => (Real.sinh t - budgetLambda * Real.cosh t) • 1

theorem budgetLambda_ge_three : 3 ≤ budgetLambda := by
  unfold budgetLambda
  linarith [plateauEnergy_nonneg 0 (R := 1) (by norm_num : (0 : ℝ) ≤ 1)]

theorem budgetK_symm (t : ℝ) : (budgetK t)ᵀ = budgetK t := by
  unfold budgetK; simp

theorem budgetK_continuous : Continuous budgetK := continuous_const

theorem budgetK_trace (t : ℝ) : (budgetK t).trace = -2 := by
  unfold budgetK
  simp [Matrix.trace_neg, Matrix.trace_one]

/-- `A' = P` for the control system (entry by entry in the actual matrix sense). -/
theorem hasMDerivAt_budgetA (t : ℝ) : HasMDerivAt budgetA (budgetP t) t := by
  intro i j
  have hc : HasDerivAt (fun s : ℝ => Real.cosh s - budgetLambda * Real.sinh s)
      (Real.sinh t - budgetLambda * Real.cosh t) t := by
    have h1 : HasDerivAt Real.cosh (Real.sinh t) t := Real.hasDerivAt_cosh t
    have h2 : HasDerivAt (fun s : ℝ => budgetLambda * Real.sinh s)
        (budgetLambda * Real.cosh t) t := (Real.hasDerivAt_sinh t).const_mul budgetLambda
    exact h1.sub h2
  have := hc.smul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
  simpa only [budgetA, budgetP, Matrix.smul_apply] using this

/-- `P' = −K A` for the control system: `−K A = A`, since `K = −I₂`. -/
theorem neg_budgetK_mul_budgetA (t : ℝ) : -(budgetK t * budgetA t) = budgetA t := by
  unfold budgetK
  rw [Matrix.neg_mul, Matrix.one_mul, neg_neg]

theorem hasMDerivAt_budgetP (t : ℝ) : HasMDerivAt budgetP (-(budgetK t * budgetA t)) t := by
  rw [neg_budgetK_mul_budgetA]
  intro i j
  have hc : HasDerivAt (fun s : ℝ => Real.sinh s - budgetLambda * Real.cosh s)
      (Real.cosh t - budgetLambda * Real.sinh t) t := by
    have h1 : HasDerivAt Real.sinh (Real.cosh t) t := Real.hasDerivAt_sinh t
    have h2 : HasDerivAt (fun s : ℝ => budgetLambda * Real.cosh s)
        (budgetLambda * Real.sinh t) t := (Real.hasDerivAt_cosh t).const_mul budgetLambda
    exact h1.sub h2
  have := hc.smul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
  simpa only [budgetP, budgetA, Matrix.smul_apply] using this

/-- `K` is `C^∞` entrywise (it is constant). -/
theorem contDiff_budgetK (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) fun t => budgetK t i j :=
  contDiff_const

/-- `A(t) = (cosh t − λ sinh t) • 1` is `C^∞` entrywise. -/
theorem contDiff_budgetA (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) fun t => budgetA t i j := by
  have h : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ => Real.cosh t - budgetLambda * Real.sinh t :=
    Real.contDiff_cosh.sub (contDiff_const.mul Real.contDiff_sinh)
  have hc : ContDiff ℝ (⊤ : ℕ∞) fun _ : ℝ => ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j) :=
    contDiff_const
  have := h.mul hc
  simpa only [budgetA, Matrix.smul_apply, smul_eq_mul] using this

/-- `P(t) = (sinh t − λ cosh t) • 1` is `C^∞` entrywise. -/
theorem contDiff_budgetP (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) fun t => budgetP t i j := by
  have h : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ => Real.sinh t - budgetLambda * Real.cosh t :=
    Real.contDiff_sinh.sub (contDiff_const.mul Real.contDiff_cosh)
  have hc : ContDiff ℝ (⊤ : ℕ∞) fun _ : ℝ => ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j) :=
    contDiff_const
  have := h.mul hc
  simpa only [budgetP, Matrix.smul_apply, smul_eq_mul] using this

theorem budgetA_zero : budgetA 0 = 1 := by
  simp [budgetA]

theorem budgetP_zero : budgetP 0 = -budgetLambda • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  simp [budgetP]

/-- `P(0) = −λ • 1` is symmetric, so the Wronskian at `0` vanishes. -/
theorem wronskian_budget_zero : wronskian (budgetA 0) (budgetP 0) = 0 := by
  rw [budgetA_zero, budgetP_zero]
  ext i j
  simp [wronskian, Matrix.sub_apply, Matrix.transpose_smul, Matrix.transpose_one]

theorem det_budgetA_zero : (budgetA 0).det ≠ 0 := by
  rw [budgetA_zero]; simp

theorem theta_budget_zero : theta (budgetA 0) (budgetP 0) = -(2 * budgetLambda) := by
  have hinv : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 := inv_eq_left_inv (by simp)
  rw [budgetA_zero, budgetP_zero, theta, expTensor, hinv, Matrix.mul_one,
    Matrix.trace_smul, Matrix.trace_one]
  norm_num
  ring

theorem theta_budget_zero_neg : theta (budgetA 0) (budgetP 0) < 0 := by
  rw [theta_budget_zero]
  linarith [budgetLambda_ge_three]

/-! ### The budget inequality at `R = 1` and the forced degeneration -/

/-- The plateau is `1` on `[0,R]`: `Q⁺(−2,0,R) = −2∫f² ≤ −2R` for `R > 0`. -/
theorem halfQ_neg_two_le {R : ℝ} (hR : 0 < R) : halfQ (fun _ => (-2 : ℝ)) 0 R ≤ -2 * R := by
  set f : ℝ → ℝ := fun t => bumpAt 0 R t ^ 2 with hf
  have hcont : Continuous f := (continuous_bumpAt 0 R).pow 2
  have hi2 : IntervalIntegrable f volume R (0 + 2 * R) := hcont.intervalIntegrable _ _
  have hconst : ∫ t in (0 : ℝ)..R, f t = R := by
    have : ∀ t ∈ Icc (0 : ℝ) R, f t = 1 := by
      intro t ht
      have h1 : |t - 0| ≤ R := by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
      rw [hf]; simp only; rw [bumpAt_eq_one hR h1, one_pow]
    calc ∫ t in (0 : ℝ)..R, f t = ∫ t in (0 : ℝ)..R, (1 : ℝ) := by
          exact intervalIntegral.integral_congr fun t ht => by
            rw [Set.uIcc_of_le hR.le] at ht; exact this t ht
      _ = R := by simp
  have hadj : (∫ t in (0 : ℝ)..R, f t) + (∫ t in R..(0 + 2 * R), f t) =
      ∫ t in (0 : ℝ)..(0 + 2 * R), f t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (0 : ℝ) R) hi2
  have hsplit : ∫ t in (0 : ℝ)..(0 + 2 * R), f t =
      R + ∫ t in R..(0 + 2 * R), f t := by
    rw [← hadj, hconst]
  have h2 : 0 ≤ ∫ t in R..(0 + 2 * R), f t :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => by
      rw [hf]; simp only; exact sq_nonneg _
  have hQ : halfQ (fun _ => (-2 : ℝ)) 0 R = -2 * ∫ t in (0 : ℝ)..(0 + 2 * R), f t := by
    unfold halfQ
    rw [intervalIntegral.integral_mul_const]
    ring
  rw [hQ, hsplit]
  linarith

/-- `0 ≤ f² ≤ 1` on the window: `Q⁺(−2,0,R) ≥ −4R` for `R > 0`. -/
theorem halfQ_neg_two_ge {R : ℝ} (hR : 0 ≤ R) : -4 * R ≤ halfQ (fun _ => (-2 : ℝ)) 0 R := by
  set f : ℝ → ℝ := fun t => bumpAt 0 R t ^ 2 with hf
  have hcont : Continuous f := (continuous_bumpAt 0 R).pow 2
  have h01 : (0 : ℝ) ≤ 0 + 2 * R := by linarith
  have hle : ∫ t in (0 : ℝ)..(0 + 2 * R), f t ≤ 2 * R := by
    calc ∫ t in (0 : ℝ)..(0 + 2 * R), f t ≤ ∫ t in (0 : ℝ)..(0 + 2 * R), (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on h01 (hcont.intervalIntegrable _ _)
            intervalIntegrable_const fun t _ => ?_
          rw [hf]; simp only
          have hb : bumpAt 0 R t ^ 2 ≤ 1 := by
            have h1 : bumpAt 0 R t ≤ 1 := plateau_le_one _
            have h0 : 0 ≤ bumpAt 0 R t := plateau_nonneg _
            nlinarith
          exact hb
      _ = 2 * R := by
          rw [intervalIntegral.integral_const]
          simp
  have hQ : halfQ (fun _ => (-2 : ℝ)) 0 R = -2 * ∫ t in (0 : ℝ)..(0 + 2 * R), f t := by
    unfold halfQ
    rw [intervalIntegral.integral_mul_const]
    ring
  rw [hQ]
  linarith

/-- **The budget inequality at `R = 1`**: `J₂(tr K,0,1) ≤ 2E(0,1) + 4 < 2λ = −θ₀`. -/
theorem indexCost_budgetK_le :
    indexCost 2 (fun t => (budgetK t).trace) 0 1 ≤ 2 * plateauEnergy 0 1 + 4 := by
  have htr : indexCost 2 (fun t => (budgetK t).trace) 0 1 =
      indexCost 2 (fun _ => (-2 : ℝ)) 0 1 :=
    indexCost_congr (by norm_num : (0 : ℝ) ≤ 1) fun t _ => budgetK_trace t
  rw [htr, indexCost_two]
  linarith [halfQ_neg_two_ge (R := 1) (by norm_num : (0 : ℝ) ≤ 1)]

/-- **The finite budget holds for the control system** with `R = 1`. -/
theorem plateauFocusingBudget_budgetK :
    PlateauFocusingBudget 2 (fun t => (budgetK t).trace) 0
      (theta (budgetA 0) (budgetP 0)) := by
  refine ⟨1, one_pos, ?_⟩
  rw [theta_budget_zero]
  simp only [neg_neg]
  unfold budgetLambda
  linarith [indexCost_budgetK_le]

/-- **The control system has a genuine degeneration in `(0,2]`**: the real `C^∞` matrices
`budgetA`, `budgetP` solve `A' = P`, `P' = −K A` with `K = −I₂` symmetric and continuous,
`A(0) = 1`, `det A(0) = 1`, zero Wronskian, `θ₀ = −2λ < 0`; the finite budget gives
`det A(b) = 0`. -/
theorem exists_det_zero_budgetA :
    ∃ b, 0 < b ∧ b ≤ 2 ∧ (budgetA b).det = 0 := by
  have hJ : indexCost 2 (fun t => (budgetK t).trace) 0 1 < -theta (budgetA 0) (budgetP 0) := by
    rw [theta_budget_zero]
    simp only [neg_neg]
    unfold budgetLambda
    linarith [indexCost_budgetK_le]
  obtain ⟨b, hb0, hb2, hdet⟩ := exists_det_zero_of_indexCost
    (S := univ) isOpen_univ isPreconnected_univ (A := budgetA) (P := budgetP) (K := budgetK)
    (R := 1) one_pos (subset_univ _) (fun t _ => hasMDerivAt_budgetA t)
    (fun t _ => hasMDerivAt_budgetP t) (fun t _ => budgetK_symm t)
    (fun t _ => budgetK_continuous.continuousAt) det_budgetA_zero wronskian_budget_zero hJ
  exact ⟨b, hb0, by linarith, hdet⟩

/-! ### The constant trace `−2` fails the half-line condition -/

/-- **The control trace does not satisfy the forward half-line condition**: `Q⁺(−2,0,R) ≤ −R`
diverges to `−∞`, so for every threshold `R₀` some `R ≥ R₀` has `Q⁺(−2,0,R) < −1`. -/
theorem not_forwardHalf_neg_two : ¬ ForwardHalfPlateauAverage (fun _ => (-2 : ℝ)) := by
  intro h
  obtain ⟨R₀, hR₀, hR⟩ := h 0 1 one_pos
  have := hR (max R₀ 2) (le_max_left _ _)
  have hle := halfQ_neg_two_le (R := max R₀ 2) (by linarith [le_max_right R₀ (2 : ℝ)])
  have hge2 : (2 : ℝ) ≤ max R₀ 2 := le_max_right _ _
  linarith

/-- Hence the control trace does not satisfy the two-sided half-line condition. -/
theorem not_twoSidedHalf_neg_two : ¬ TwoSidedHalfPlateauAverage (fun _ => (-2 : ℝ)) :=
  fun h => not_forwardHalf_neg_two h.1

/-! ### A negative control: negative initial expansion without a focal point -/

/-- `A₋(t) = exp(−t) • I₂`, a genuine solution of the same Jacobi matrix ODE. -/
noncomputable def flatA : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => Real.exp (-t) • 1

/-- `P₋(t) = −exp(−t) • I₂`. -/
noncomputable def flatP : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => -Real.exp (-t) • 1

theorem hasMDerivAt_flatA (t : ℝ) : HasMDerivAt flatA (flatP t) t := by
  intro i j
  have hc : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    have h1 : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
    have hcomp := (Real.hasDerivAt_exp (-t)).comp t h1
    have hv : Real.exp (-t) * (-1) = -Real.exp (-t) := by ring
    rw [hv] at hcomp
    exact hcomp
  have := hc.smul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
  simpa only [flatA, flatP, Matrix.smul_apply] using this

theorem hasMDerivAt_flatP (t : ℝ) : HasMDerivAt flatP (-(budgetK t * flatA t)) t := by
  have hneg : -(budgetK t * flatA t) = flatA t := by
    unfold budgetK
    rw [Matrix.neg_mul, Matrix.one_mul, neg_neg]
  rw [hneg]
  have hA := hasMDerivAt_flatA t
  have h := hA.neg
  -- `fun s => -flatA s = flatP` and `-flatP t = flatA t`
  have hfun : (fun s => -flatA s) = flatP := by
    funext s
    simp only [flatA, flatP, neg_smul]
  have hval : -flatP t = flatA t := by
    simp only [flatA, flatP, neg_smul, neg_neg]
  rw [hfun, hval] at h
  exact h

/-- `A₋(t) = exp(−t) • 1` is `C^∞` entrywise. -/
theorem contDiff_flatA (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) fun t => flatA t i j := by
  have h : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ => Real.exp (-t) :=
    Real.contDiff_exp.comp contDiff_id.neg
  have hc : ContDiff ℝ (⊤ : ℕ∞) fun _ : ℝ => ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j) :=
    contDiff_const
  have := h.mul hc
  simpa only [flatA, Matrix.smul_apply, smul_eq_mul] using this

theorem flatA_zero : flatA 0 = 1 := by
  simp [flatA]

theorem det_flatA (t : ℝ) : (flatA t).det = Real.exp (-t) ^ 2 := by
  unfold flatA
  rw [Matrix.det_smul, Matrix.det_one, mul_one]
  norm_num

theorem det_flatA_ne_zero (t : ℝ) : (flatA t).det ≠ 0 := by
  rw [det_flatA]
  exact pow_ne_zero 2 (Real.exp_ne_zero _)

theorem wronskian_flat_zero : wronskian (flatA 0) (flatP 0) = 0 := by
  rw [flatA_zero]
  ext i j
  simp [wronskian, flatP, Matrix.sub_apply, Matrix.transpose_one]

theorem flatP_zero : flatP 0 = -1 := by
  simp [flatP]

theorem theta_flat_zero : theta (flatA 0) (flatP 0) = -2 := by
  have hinv : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 := inv_eq_left_inv (by simp)
  rw [flatA_zero, flatP_zero, theta, expTensor, hinv, Matrix.mul_one,
    Matrix.trace_neg, Matrix.trace_one]
  norm_num

/-- **The flat control satisfies no budget**: with `θ₀ = −2 < 0` and `tr K ≡ −2`, the budget
`J₂(Ric,0,R) < 2` would force `det A₋(b) = 0` by the finite criterion, but
`det A₋(t) = exp(−2t) > 0` everywhere. -/
theorem not_plateauFocusingBudget_flat :
    ¬ PlateauFocusingBudget 2 (fun _ => (-2 : ℝ)) 0 (-2) := by
  rintro ⟨R, hR, hJ⟩
  have htr : indexCost 2 (fun t => (budgetK t).trace) 0 R = indexCost 2 (fun _ => (-2 : ℝ)) 0 R :=
    indexCost_congr hR.le fun t _ => budgetK_trace t
  have hJ' : indexCost 2 (fun t => (budgetK t).trace) 0 R < -theta (flatA 0) (flatP 0) := by
    rw [htr, theta_flat_zero]; linarith
  obtain ⟨b, -, -, hdet⟩ := exists_det_zero_of_indexCost
    (S := univ) isOpen_univ isPreconnected_univ (A := flatA) (P := flatP) (K := budgetK)
    (R := R) hR (subset_univ _) (fun t _ => hasMDerivAt_flatA t)
    (fun t _ => hasMDerivAt_flatP t) (fun t _ => budgetK_symm t)
    (fun t _ => budgetK_continuous.continuousAt) (by rw [flatA_zero]; simp)
    wronskian_flat_zero hJ'
  exact det_flatA_ne_zero b hdet
