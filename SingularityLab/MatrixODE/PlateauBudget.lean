import SingularityLab.MatrixODE.HalfLineAverage

/-!
# SG-08 A (matrix layer): the exact finite-window index cost and finite-window focusing

For `a ∈ ℝ`, `R > 0` let `f_{a,R} = bumpAt a R` (`= 1` on `|t − a| ≤ R`, `= 0` for
`|t − a| ≥ 2R`), `f'_{a,R} = bumpAt' a R` its derivative, and

* `plateauEnergy a R = E(a,R) = ∫_a^{a+2R} f'_{a,R}(t)² dt` (a genuine interval integral of the
  fixed smooth plateau; no numerical value is assumed);
* `indexCost d r a R = J_d(r,a,R) = d · E(a,R) − Q⁺_r(a,R)` (`Q⁺ = halfQ`, SG-06);
* `PlateauFocusingBudget d r a θ := ∃ R, 0 < R ∧ J_d(r,a,R) < −θ` (one finite window whose index
  cost beats the initial contraction; strict inequality).

Results.

* `plateauEnergy_nonneg`, `plateauEnergy_eq` (`E(a,R) = E(0,1)/R` for `R > 0`, a real change of
  variables), `plateauEnergy_le` (`E(a,R) ≤ 2M²/R` for a bound `M` of `plateau'`).
* `sum_indexForm_half_eq_indexCost`: the **exact** trace identity
  `Σ_k I_{[a,a+2R]}(f_{a,R} e_k) = J_d(tr K,a,R)` (only `K` continuous on the closed window).
* `exists_det_zero_of_indexCost` (main): on an open preconnected `S ⊇ [a,a+2R]`, `A' = P`,
  `P' = −K A`, `K` symmetric on `S` and continuous on the window, `det A(a) ≠ 0`, zero Wronskian
  and `J_d(tr K,a,R) < −θ(a)` give `det A(b) = 0` for some `a < b ≤ a + 2R`.  **No sign of
  `θ(a)` and no half-line condition** is assumed; only the closed window lies in `S`.
  Proof: if `det A ≠ 0` on the window then `B = P A⁻¹` is symmetric there (Wronskian), and the
  Picone identity with the boundary term at `a` kept (`index_eq_picone`) gives
  `−θ(a) ≤ Σ_k I(f_{a,R} e_k) = J_d(tr K,a,R)`.
* `exists_det_zero_of_plateauBudget`: the same with the window supplied by the budget.
* `plateauFocusingBudget_of_halfAvg`: the SG-06 half-line lower bound at the start `a` and
  `θ < 0` imply the budget (comparison; `ε = −θ/4`, then `R` large).
* `indexCost_comp_affine_pos`, `plateauFocusingBudget_comp_pos_iff`: with `r_c(s) = c² r(c s + b)`,
  `c > 0`, `J_d(r_c,s₀,R) = c · J_d(r,c s₀ + b,c R)`; the budget for `(r_c,s₀,cθ)` is the budget for
  `(r,c s₀ + b,θ)` (widths `R ↔ c R`).  Orientation reversal is not a budget symmetry and is not
  claimed here (the past geometry is handled through `S.rev`).
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ}

/-! ### The plateau energy and the index cost -/

/-- `E(a,R) = ∫_a^{a+2R} f'_{a,R}(t)² dt`, the derivative energy of the right half of the plateau
`bumpAt a R`. -/
noncomputable def plateauEnergy (a R : ℝ) : ℝ :=
  ∫ t in a..(a + 2 * R), bumpAt' a R t ^ 2

/-- `J_d(r,a,R) = d · E(a,R) − Q⁺_r(a,R)`: the index cost of the `d` test fields `f_{a,R} e_k`
when the tidal trace is `r`. -/
noncomputable def indexCost (d : ℕ) (r : ℝ → ℝ) (a R : ℝ) : ℝ :=
  d * plateauEnergy a R - halfQ r a R

/-- **Finite plateau focusing budget** (SG-08 contract §1): some window `[a,a+2R]`, `R > 0`, has
index cost strictly below `−θ`. -/
def PlateauFocusingBudget (d : ℕ) (r : ℝ → ℝ) (a θ : ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ indexCost d r a R < -θ

theorem continuous_bumpAt'_sq (a R : ℝ) : Continuous fun t => bumpAt' a R t ^ 2 :=
  (continuous_bumpAt' a R).pow 2

theorem intervalIntegrable_bumpAt'_sq (a R s t : ℝ) :
    IntervalIntegrable (fun t => bumpAt' a R t ^ 2) volume s t :=
  (continuous_bumpAt'_sq a R).intervalIntegrable s t

/-- The integrand of `Q⁺_r(a,R)` is integrable on the window when `r` is continuous there. -/
theorem intervalIntegrable_halfQ_integrand {r : ℝ → ℝ} {a R : ℝ} (hR : 0 ≤ R)
    (hr : ContinuousOn r (Icc a (a + 2 * R))) :
    IntervalIntegrable (fun t => bumpAt a R t ^ 2 * r t) volume a (a + 2 * R) :=
  (((continuous_bumpAt a R).pow 2).continuousOn.mul hr).intervalIntegrable_of_Icc (by linarith)

theorem plateauEnergy_nonneg (a : ℝ) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ plateauEnergy a R :=
  intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _

/-- `E(0,1) = ∫_0^2 plateau'(u)² du`. -/
theorem plateauEnergy_zero_one : plateauEnergy 0 1 = ∫ u in (0 : ℝ)..2, deriv plateau u ^ 2 := by
  simp only [plateauEnergy, bumpAt', sub_zero, div_one]
  norm_num

/-- **Scaling of the energy**: `E(a,R) = E(0,1)/R` for `R > 0`. -/
theorem plateauEnergy_eq (a : ℝ) {R : ℝ} (hR : 0 < R) :
    plateauEnergy a R = plateauEnergy 0 1 / R := by
  have h2 : plateauEnergy a R = (R ^ 2)⁻¹ *
      ∫ t in a..(a + 2 * R), (fun u => deriv plateau u ^ 2) (R⁻¹ * t + -(a / R)) := by
    rw [plateauEnergy, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [bumpAt']
    rw [show R⁻¹ * t + -(a / R) = (t - a) / R by ring, div_pow]
    ring
  rw [h2, intervalIntegral.integral_comp_mul_add (fun u => deriv plateau u ^ 2)
    (inv_ne_zero hR.ne') (-(a / R)), smul_eq_mul,
    show R⁻¹ * a + -(a / R) = 0 by ring,
    show R⁻¹ * (a + 2 * R) + -(a / R) = 2 by field_simp; ring, ← plateauEnergy_zero_one, inv_inv]
  field_simp

/-- **Energy upper bound**: `E(a,R) ≤ 2M²/R` when `|plateau'| ≤ M`. -/
theorem plateauEnergy_le (a : ℝ) {R M : ℝ} (hR : 0 < R) (hM : ∀ u, |deriv plateau u| ≤ M) :
    plateauEnergy a R ≤ 2 * M ^ 2 / R := by
  have hab : a ≤ a + 2 * R := by linarith
  calc plateauEnergy a R
      ≤ ∫ t in a..(a + 2 * R), (M / R) ^ 2 := by
        refine intervalIntegral.integral_mono_on hab (intervalIntegrable_bumpAt'_sq a R _ _)
          intervalIntegrable_const fun t _ => ?_
        have : |bumpAt' a R t| ≤ M / R := by
          simp only [bumpAt', abs_div, abs_of_pos hR]
          exact div_le_div_of_nonneg_right (hM _) hR.le
        exact sq_le_sq' (by linarith [neg_abs_le (bumpAt' a R t)])
          (le_trans (le_abs_self _) this)
    _ = 2 * M ^ 2 / R := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        field_simp
        ring

/-- `Q⁺` only sees the closed window. -/
theorem halfQ_congr {r r' : ℝ → ℝ} {a R : ℝ} (hR : 0 ≤ R)
    (h : ∀ t ∈ Icc a (a + 2 * R), r t = r' t) : halfQ r a R = halfQ r' a R := by
  unfold halfQ
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (by linarith)] at ht
  simp only [h t ht]

/-- The index cost only sees the closed window. -/
theorem indexCost_congr {r r' : ℝ → ℝ} {a R : ℝ} (hR : 0 ≤ R)
    (h : ∀ t ∈ Icc a (a + 2 * R), r t = r' t) : indexCost d r a R = indexCost d r' a R := by
  rw [indexCost, indexCost, halfQ_congr hR h]

/-- The screen case `d = 2` written out: `J₂(r,a,R) = 2 E(a,R) − Q⁺_r(a,R)`. -/
theorem indexCost_two (r : ℝ → ℝ) (a R : ℝ) :
    indexCost 2 r a R = 2 * plateauEnergy a R - halfQ r a R := by
  simp only [indexCost, Nat.cast_ofNat]

/-! ### The exact finite-window trace identity -/

/-- **Exact trace identity on the window** (boundary at `a` free): for `K` continuous on
`[a,a+2R]`, `Σ_k I_{[a,a+2R]}(f_{a,R} e_k) = J_d(tr K,a,R)`. -/
theorem sum_indexForm_half_eq_indexCost {K : ℝ → Matrix (Fin d) (Fin d) ℝ} {a R : ℝ}
    (hR : 0 ≤ R) (hKc : ContinuousOn K (Icc a (a + 2 * R))) :
    ∑ k : Fin d, indexForm K (fun t => bumpAt a R t • Pi.single k 1)
      (fun t => bumpAt' a R t • Pi.single k 1) a (a + 2 * R) =
      indexCost d (fun t => (K t).trace) a R := by
  classical
  have hab : a ≤ a + 2 * R := by linarith
  have hKe : ∀ k : Fin d, ContinuousOn (fun t => K t k k) (Icc a (a + 2 * R)) := fun k =>
    (continuous_apply k).comp_continuousOn ((continuous_apply k).comp_continuousOn hKc)
  have hKtr : ContinuousOn (fun t => (K t).trace) (Icc a (a + 2 * R)) := by
    simp only [Matrix.trace, Matrix.diag]
    exact continuousOn_finsetSum _ fun k _ => hKe k
  have hint : ∀ k : Fin d, IntervalIntegrable (fun t => indexIntegrand (K t)
      (bumpAt a R t • Pi.single k 1) (bumpAt' a R t • Pi.single k 1)) volume a (a + 2 * R) := by
    intro k
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    simp only [indexIntegrand_smul_single]
    exact ((continuous_bumpAt' a R).pow 2).continuousOn.sub
      (((continuous_bumpAt a R).pow 2).continuousOn.mul (hKe k))
  unfold indexForm
  rw [← intervalIntegral.integral_finsetSum fun k _ => hint k]
  have hpt : ∀ t, ∑ k : Fin d, indexIntegrand (K t) (bumpAt a R t • Pi.single k 1)
      (bumpAt' a R t • Pi.single k 1) =
        d * bumpAt' a R t ^ 2 - bumpAt a R t ^ 2 * (K t).trace := by
    intro t
    simp only [indexIntegrand_smul_single, Finset.sum_sub_distrib, Matrix.trace,
      Matrix.diag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
  simp_rw [hpt]
  have hc1 : Continuous fun t => (d : ℝ) * bumpAt' a R t ^ 2 :=
    continuous_const.mul (continuous_bumpAt'_sq a R)
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
    (intervalIntegrable_halfQ_integrand hR hKtr), intervalIntegral.integral_const_mul,
    indexCost, plateauEnergy, halfQ]

/-! ### Finite-window focusing -/

variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ}

/-- **Picone lower bound on a window with no degeneracy**: if `det A ≠ 0` on `[a,a+2R]` then
`−θ(a) ≤ J_d(tr K,a,R)`. -/
theorem neg_theta_le_indexCost {S : Set ℝ} (hSo : IsOpen S) (hSc : IsPreconnected S)
    {a R : ℝ} (hR : 0 < R) (hsub : Icc a (a + 2 * R) ⊆ S)
    (hA : ∀ t ∈ S, HasMDerivAt A (P t) t) (hP : ∀ t ∈ S, HasMDerivAt P (-(K t * A t)) t)
    (hK : ∀ t ∈ S, (K t)ᵀ = K t) (hKc : ∀ t ∈ Icc a (a + 2 * R), ContinuousAt K t)
    (hW0 : wronskian (A a) (P a) = 0) (hdet : ∀ t ∈ Icc a (a + 2 * R), (A t).det ≠ 0) :
    -theta (A a) (P a) ≤ indexCost d (fun t => (K t).trace) a R := by
  classical
  have hab : a ≤ a + 2 * R := by linarith
  have haI : a ∈ Icc a (a + 2 * R) := ⟨le_rfl, hab⟩
  have ha : a ∈ S := hsub haI
  have hB : ∀ t ∈ Icc a (a + 2 * R), (expTensor (A t) (P t))ᵀ = expTensor (A t) (P t) :=
    fun t ht => B_symm (by rw [wronskian_const hSo hSc hA hP hK (hsub ht) ha, hW0]) (hdet t ht)
  have hfa : bumpAt a R a = 1 := bumpAt_eq_one hR (by simp [hR.le])
  have hfb : bumpAt a R (a + 2 * R) = 0 := bumpAt_eq_zero hR
    (by rw [show a + 2 * R - a = 2 * R by ring, abs_of_pos (by linarith)])
  have hlow : ∀ k : Fin d, -(expTensor (A a) (P a) k k) ≤
      indexForm K (fun t => bumpAt a R t • Pi.single k 1)
        (fun t => bumpAt' a R t • Pi.single k 1) a (a + 2 * R) := by
    intro k
    have hpic := index_eq_picone (V := fun t => bumpAt a R t • Pi.single k 1)
      (V' := fun t => bumpAt' a R t • Pi.single k 1) hab hsub hA hP hKc hB hdet
      (fun t _ => hasVDerivAt_smul_const (hasDerivAt_bumpAt a R t) _)
      (fun t _ => ((continuous_bumpAt' a R).smul continuous_const).continuousAt)
    have e1 : (expTensor (A a) (P a) *ᵥ (bumpAt a R a • Pi.single k 1)) ⬝ᵥ
        (bumpAt a R a • Pi.single k 1) = expTensor (A a) (P a) k k := by
      rw [mulVec_smul_single_dot, hfa]; ring
    have e2 : (expTensor (A (a + 2 * R)) (P (a + 2 * R)) *ᵥ
        (bumpAt a R (a + 2 * R) • Pi.single k 1)) ⬝ᵥ
        (bumpAt a R (a + 2 * R) • Pi.single k 1) = 0 := by
      rw [mulVec_smul_single_dot, hfb]; ring
    rw [hpic, e1, e2]
    have hpos : 0 ≤ ∫ t in a..(a + 2 * R),
        (bumpAt' a R t • Pi.single k 1 - expTensor (A t) (P t) *ᵥ
          (bumpAt a R t • Pi.single k 1)) ⬝ᵥ
        (bumpAt' a R t • Pi.single k 1 - expTensor (A t) (P t) *ᵥ
          (bumpAt a R t • Pi.single k 1)) :=
      intervalIntegral.integral_nonneg hab fun t _ => dot_self_nonneg _
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin d))) => hlow k
  have htheta : ∑ k : Fin d, -(expTensor (A a) (P a) k k) = -theta (A a) (P a) := by
    simp only [theta, Matrix.trace, Matrix.diag, Finset.sum_neg_distrib]
  rw [htheta, sum_indexForm_half_eq_indexCost hR.le
    (fun t ht => (hKc t ht).continuousWithinAt)] at hsum
  exact hsum

/-- **SG-08 A: finite-window focusing for Jacobi matrix systems.**  `S` open preconnected,
`[a,a+2R] ⊆ S` with `R > 0`, `A' = P`, `P' = −K A` on `S`, `K` symmetric on `S` and continuous on
the closed window, `det A(a) ≠ 0`, zero Wronskian at `a`, and `J_d(tr K,a,R) < −θ(a)`: then
`det A(b) = 0` for some `a < b ≤ a + 2R`.  No sign of `θ(a)` and no half-line condition. -/
theorem exists_det_zero_of_indexCost {S : Set ℝ} (hSo : IsOpen S) (hSc : IsPreconnected S)
    {a R : ℝ} (hR : 0 < R) (hsub : Icc a (a + 2 * R) ⊆ S)
    (hA : ∀ t ∈ S, HasMDerivAt A (P t) t) (hP : ∀ t ∈ S, HasMDerivAt P (-(K t * A t)) t)
    (hK : ∀ t ∈ S, (K t)ᵀ = K t) (hKc : ∀ t ∈ Icc a (a + 2 * R), ContinuousAt K t)
    (h0 : (A a).det ≠ 0) (hW0 : wronskian (A a) (P a) = 0)
    (hJ : indexCost d (fun t => (K t).trace) a R < -theta (A a) (P a)) :
    ∃ b, a < b ∧ b ≤ a + 2 * R ∧ (A b).det = 0 := by
  by_contra hno
  push Not at hno
  have hdet : ∀ t ∈ Icc a (a + 2 * R), (A t).det ≠ 0 := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; exact h0
    · exact hno t h ht.2
  have := neg_theta_le_indexCost hSo hSc hR hsub hA hP hK hKc hW0 hdet
  linarith

/-- Finite-window focusing with the window supplied by `PlateauFocusingBudget`.  The closed
window of the budget must lie in `S`; here this is guaranteed by `Ici a ⊆ S`. -/
theorem exists_det_zero_of_plateauBudget {S : Set ℝ} (hSo : IsOpen S) (hSc : IsPreconnected S)
    {a : ℝ} (hsub : Ici a ⊆ S)
    (hA : ∀ t ∈ S, HasMDerivAt A (P t) t) (hP : ∀ t ∈ S, HasMDerivAt P (-(K t * A t)) t)
    (hK : ∀ t ∈ S, (K t)ᵀ = K t) (hKc : ∀ t ∈ Ici a, ContinuousAt K t)
    (h0 : (A a).det ≠ 0) (hW0 : wronskian (A a) (P a) = 0)
    (hbud : PlateauFocusingBudget d (fun t => (K t).trace) a (theta (A a) (P a))) :
    ∃ R, 0 < R ∧ ∃ b, a < b ∧ b ≤ a + 2 * R ∧ (A b).det = 0 := by
  obtain ⟨R, hR, hJ⟩ := hbud
  exact ⟨R, hR, exists_det_zero_of_indexCost hSo hSc hR (fun t ht => hsub ht.1) hA hP hK
    (fun t ht => hKc t ht.1) h0 hW0 hJ⟩

/-! ### Comparison: the SG-06 half-line lower bound implies the budget -/

/-- **Comparison** (not used by the SG-08 roots): the SG-06 half-line lower bound for `r` at the
start `a` (thresholds `R₀ ≥ 1`) and `θ < 0` imply `PlateauFocusingBudget d r a θ`.  First
`ε = −θ/4` and its threshold, then `R` so large that `d E(a,R) ≤ 2dM²/R ≤ −θ/4`. -/
theorem plateauFocusingBudget_of_halfAvg {r : ℝ → ℝ} {a θ : ℝ} (hθ : θ < 0)
    (hav : ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → -ε ≤ halfQ r a R) :
    PlateauFocusingBudget d r a θ := by
  obtain ⟨M, -, hM⟩ := exists_bound_deriv_plateau
  set c : ℝ := -θ with hcdef
  have hc : 0 < c := by linarith
  obtain ⟨R₀, hR₀1, hR₀⟩ := hav (c / 4) (by linarith)
  set R : ℝ := max R₀ (8 * d * M ^ 2 / c + 1)
  have hRpos : 0 < R := by linarith [hR₀1.trans (le_max_left R₀ (8 * d * M ^ 2 / c + 1))]
  have hQ := hR₀ R (le_max_left _ _)
  have hsmall : 2 * d * M ^ 2 / R ≤ c / 4 := by
    rw [div_le_iff₀ hRpos]
    have : 8 * d * M ^ 2 / c + 1 ≤ R := le_max_right _ _
    have h2 : 8 * d * M ^ 2 ≤ (R - 1) * c := by rw [← div_le_iff₀ hc]; linarith
    nlinarith
  have hE : (d : ℝ) * plateauEnergy a R ≤ 2 * d * M ^ 2 / R := by
    have := mul_le_mul_of_nonneg_left (plateauEnergy_le a hRpos hM) (Nat.cast_nonneg d)
    rw [show (d : ℝ) * (2 * M ^ 2 / R) = 2 * d * M ^ 2 / R by ring] at this
    exact this
  refine ⟨R, hRpos, ?_⟩
  rw [indexCost]
  linarith

/-- The forward half-line condition (all starts) and `θ < 0` imply the budget at every start. -/
theorem ForwardHalfPlateauAverage.plateauFocusingBudget {r : ℝ → ℝ}
    (h : ForwardHalfPlateauAverage r) (a : ℝ) {θ : ℝ} (hθ : θ < 0) :
    PlateauFocusingBudget d r a θ :=
  plateauFocusingBudget_of_halfAvg hθ (h a)

/-! ### Orientation-preserving affine changes of parameter -/

/-- **Affine covariance of the index cost** (`c > 0`, `R > 0`): with `r_c(s) = c² r(c s + b)`,
`J_d(r_c,s₀,R) = c · J_d(r,c s₀ + b,c R)`. -/
theorem indexCost_comp_affine_pos (r : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (b s₀ : ℝ) {R : ℝ}
    (hR : 0 < R) :
    indexCost d (fun s => c ^ 2 * r (c * s + b)) s₀ R =
      c * indexCost d r (c * s₀ + b) (c * R) := by
  rw [indexCost, indexCost, halfQ_comp_affine_pos r hc, plateauEnergy_eq s₀ hR,
    plateauEnergy_eq (c * s₀ + b) (mul_pos hc hR)]
  field_simp

/-- **Affine covariance of the budget** (`c > 0`): the budget for `(r_c, s₀, c θ)` is the budget for
`(r, c s₀ + b, θ)`; a window of width `R` for `r_c` corresponds to width `c R` for `r`. -/
theorem plateauFocusingBudget_comp_pos_iff (r : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (b s₀ θ : ℝ) :
    PlateauFocusingBudget d (fun s => c ^ 2 * r (c * s + b)) s₀ (c * θ) ↔
      PlateauFocusingBudget d r (c * s₀ + b) θ := by
  constructor
  · rintro ⟨R, hR, hJ⟩
    refine ⟨c * R, mul_pos hc hR, ?_⟩
    rw [indexCost_comp_affine_pos r hc b s₀ hR] at hJ
    by_contra hge
    push Not at hge
    nlinarith
  · rintro ⟨R', hR', hJ⟩
    refine ⟨R' / c, div_pos hR' hc, ?_⟩
    rw [indexCost_comp_affine_pos r hc b s₀ (div_pos hR' hc), mul_div_cancel₀ R' hc.ne']
    nlinarith
