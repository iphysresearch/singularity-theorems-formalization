import SingularityLab.MatrixODE.PlateauAverage

/-!
# SG-06 A (matrix layer): half-line plateau averages and half-line focusing

For `a ∈ ℝ`, `R > 0` let `f_{a,R}(t) = plateau((t − a)/R)` (`bumpAt a R`; `= 1` for
`|t − a| ≤ R`, `= 0` for `|t − a| ≥ 2R`) and

`Q⁺_r(a,R) = ∫_a^{a+2R} f_{a,R}(t)² r(t) dt`  (`halfQ`),

the plateau-weighted integral of `r` over the **future half-line** starting at `a` (only the
right half of the plateau is used; `f_{a,R}(a) = 1`, `f_{a,R}(a + 2R) = 0`).

* `ForwardHalfPlateauAverage r`: `∀ a, ∀ ε > 0, ∃ R₀ ≥ 1, ∀ R ≥ R₀, Q⁺_r(a,R) ≥ −ε`
  (every starting point, its own threshold, all large `R`; nothing is divided by `R`).
* `TwoSidedHalfPlateauAverage r`: the forward condition for `r` and for the reversed
  `t ↦ r(−t)` (the backward half-lines, parametrised forwards from `0`; no extra sign).
* `twoSidedHalfPlateauAverage_of_nonneg`: pointwise `r ≥ 0` implies the two-sided condition.
* `plateauQ_eq_halfQ_add`, `TwoSidedHalfPlateauAverage.plateauAverageNonneg`: for locally
  integrable `r`, `Q_r(a,R) = Q⁺_r(a,R) + Q⁺_{r(−·)}(−a,R)` (genuine additivity of interval
  integrals and the reflection `t ↦ −t`), so the two-sided condition implies the SG-05 full-line
  condition `PlateauAverageNonneg`.
* `halfQ_comp_affine_pos`, `halfQ_comp_affine_neg`, `forwardHalfPlateauAverage_comp_pos_iff`,
  `forwardHalfPlateauAverage_comp_neg_iff`, `twoSidedHalfPlateauAverage_comp_affine_iff`: with
  `r̃(s) = c² r(c s + b)`, `c > 0` preserves the direction and `c < 0` exchanges the two
  directions (`Q⁺` is multiplied by `|c|`, start and width transported); the two-sided condition
  is invariant for every `c ≠ 0`.
* `exists_det_zero_of_halfAvg` (main): `K` symmetric, continuous on `[a,∞)`, `A' = P`,
  `P' = −K A`, `det A(a) ≠ 0`, zero Wronskian, `θ(a) = tr(P A⁻¹)(a) < 0`, and the half-line
  condition for `tr K` **at the start `a`** imply `det A(b) = 0` for some finite `b > a`.
  No pointwise sign of `tr K` is used and no bound on `b` is claimed.

Proof of the main theorem: if `det A ≠ 0` on `[a,∞)` then `B = P A⁻¹` is symmetric there, and
the Picone identity (`index_eq_picone`, boundary term at `a` kept) for `V_k = f_{a,R} e_k` gives
`−B_kk(a) ≤ I(V_k)`; summing, `−θ(a) ≤ d ∫_a^{a+2R} f'² − Q⁺_{tr K}(a,R) ≤ 2dM²/R − Q⁺_{tr K}(a,R)`.
With `c = −θ(a) > 0`, first `ε = c/4` and its threshold `R₀`, then `R ≥ R₀` with `2dM²/R ≤ c/4`:
`c ≤ c/2`, a contradiction.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ}

/-! ### The half-line weighted integral and the half-line conditions -/

/-- `Q⁺_r(a,R) = ∫_a^{a+2R} plateau((t − a)/R)² r(t) dt`: the plateau-weighted integral of `r` over
the future half-line from `a` (not divided by `R`). -/
noncomputable def halfQ (r : ℝ → ℝ) (a R : ℝ) : ℝ :=
  ∫ t in a..(a + 2 * R), bumpAt a R t ^ 2 * r t

/-- **Forward half-line plateau average** (SG-06 contract §1): for every starting point `a` and
every `ε > 0` there is `R₀ ≥ 1` such that `Q⁺_r(a,R) ≥ −ε` for **all** `R ≥ R₀`. -/
def ForwardHalfPlateauAverage (r : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → -ε ≤ halfQ r a R

/-- **Two-sided half-line plateau average**: the forward condition for `r` and for the reversed
function `t ↦ r(−t)`. -/
def TwoSidedHalfPlateauAverage (r : ℝ → ℝ) : Prop :=
  ForwardHalfPlateauAverage r ∧ ForwardHalfPlateauAverage fun t => r (-t)

/-- Pointwise non-negativity implies the forward condition. -/
theorem forwardHalfPlateauAverage_of_nonneg {r : ℝ → ℝ} (h : ∀ t, 0 ≤ r t) :
    ForwardHalfPlateauAverage r := fun a ε hε =>
  ⟨1, le_rfl, fun R hR => (neg_nonpos.2 hε.le).trans
    (intervalIntegral.integral_nonneg (by linarith) fun t _ => mul_nonneg (sq_nonneg _) (h t))⟩

/-- Pointwise non-negativity implies the two-sided condition. -/
theorem twoSidedHalfPlateauAverage_of_nonneg {r : ℝ → ℝ} (h : ∀ t, 0 ≤ r t) :
    TwoSidedHalfPlateauAverage r :=
  ⟨forwardHalfPlateauAverage_of_nonneg h, forwardHalfPlateauAverage_of_nonneg fun t => h (-t)⟩

/-! ### Two-sided half-line ⇒ full line -/

theorem bumpAt_neg (a R x : ℝ) : bumpAt a R (-x) = bumpAt (-a) R x := by
  simp only [bumpAt]
  rw [← plateau_neg]
  congr 1
  ring

/-- **Splitting the full plateau integral at the centre**: for locally integrable `r`,
`Q_r(a,R) = Q⁺_r(a,R) + Q⁺_{r(−·)}(−a,R)`. -/
theorem plateauQ_eq_halfQ_add {r : ℝ → ℝ} (hr : ∀ s t : ℝ, IntervalIntegrable r volume s t)
    (a R : ℝ) : plateauQ r a R = halfQ r a R + halfQ (fun t => r (-t)) (-a) R := by
  have hc : Continuous fun t => bumpAt a R t ^ 2 := (continuous_bumpAt a R).pow 2
  have hi : ∀ s t : ℝ, IntervalIntegrable (fun t => bumpAt a R t ^ 2 * r t) volume s t :=
    fun s t => (hr s t).continuousOn_mul hc.continuousOn
  rw [plateauQ, ← intervalIntegral.integral_add_adjacent_intervals (hi _ a) (hi a _), add_comm,
    halfQ, halfQ]
  congr 1
  have h := intervalIntegral.integral_comp_neg (a := -a) (b := -a + 2 * R)
    (fun t => bumpAt a R t ^ 2 * r t)
  rw [show -(-a + 2 * R) = a - 2 * R by ring, neg_neg] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [bumpAt_neg]

/-- **The two-sided half-line condition implies the SG-05 full-line condition** (locally
integrable `r`): split at the centre, use `ε/2` on each side and the larger threshold. -/
theorem TwoSidedHalfPlateauAverage.plateauAverageNonneg {r : ℝ → ℝ}
    (hr : ∀ s t : ℝ, IntervalIntegrable r volume s t) (h : TwoSidedHalfPlateauAverage r) :
    PlateauAverageNonneg r := by
  intro a ε hε
  obtain ⟨R₁, hR₁, h₁⟩ := h.1 a (ε / 2) (by linarith)
  obtain ⟨R₂, -, h₂⟩ := h.2 (-a) (ε / 2) (by linarith)
  refine ⟨max R₁ R₂, hR₁.trans (le_max_left _ _), fun R hR => ?_⟩
  rw [plateauQ_eq_halfQ_add hr]
  have e1 := h₁ R ((le_max_left _ _).trans hR)
  have e2 := h₂ R ((le_max_right _ _).trans hR)
  linarith

/-- Continuous version of `TwoSidedHalfPlateauAverage.plateauAverageNonneg`. -/
theorem TwoSidedHalfPlateauAverage.plateauAverageNonneg_of_continuous {r : ℝ → ℝ}
    (hr : Continuous r) (h : TwoSidedHalfPlateauAverage r) : PlateauAverageNonneg r :=
  h.plateauAverageNonneg fun s t => hr.intervalIntegrable s t

/-! ### Affine changes of parameter -/

/-- **Orientation-preserving affine change of parameter** (`c > 0`): with `r̃(s) = c² r(c s + b)`,
`Q⁺_{r̃}(s₀,R) = c · Q⁺_r(c s₀ + b, c R)`. -/
theorem halfQ_comp_affine_pos (r : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (b s₀ R : ℝ) :
    halfQ (fun s => c ^ 2 * r (c * s + b)) s₀ R = c * halfQ r (c * s₀ + b) (c * R) := by
  have hb : ∀ s, bumpAt s₀ R s = bumpAt (c * s₀ + b) (c * R) (c * s + b) := by
    intro s
    simp only [bumpAt]
    rw [show c * s + b - (c * s₀ + b) = c * (s - s₀) by ring, mul_div_mul_left _ _ hc.ne']
  have hL : halfQ (fun s => c ^ 2 * r (c * s + b)) s₀ R =
      c ^ 2 * ∫ s in s₀..(s₀ + 2 * R),
        (fun t => bumpAt (c * s₀ + b) (c * R) t ^ 2 * r t) (c * s + b) := by
    rw [halfQ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hb s]; ring
  rw [hL, intervalIntegral.integral_comp_mul_add
    (fun t => bumpAt (c * s₀ + b) (c * R) t ^ 2 * r t) hc.ne' b, smul_eq_mul, halfQ,
    show c * (s₀ + 2 * R) + b = c * s₀ + b + 2 * (c * R) by ring]
  field_simp

/-- The forward condition survives an orientation-preserving affine change of parameter. -/
theorem ForwardHalfPlateauAverage.comp_pos {r : ℝ → ℝ} (hr : ForwardHalfPlateauAverage r)
    {c : ℝ} (hc : 0 < c) (b : ℝ) : ForwardHalfPlateauAverage fun s => c ^ 2 * r (c * s + b) := by
  intro s₀ ε hε
  obtain ⟨R₀, -, hR₀⟩ := hr (c * s₀ + b) (ε / c) (div_pos hε hc)
  refine ⟨max 1 (R₀ / c), le_max_left _ _, fun R hR => ?_⟩
  have hR' : R₀ ≤ c * R := by
    have := (le_max_right _ _).trans hR
    rw [div_le_iff₀ hc] at this; linarith
  have h := hR₀ _ hR'
  rw [halfQ_comp_affine_pos r hc]
  have : c * (-(ε / c)) = -ε := by field_simp
  nlinarith

/-- **Invariance of the forward condition under orientation-preserving affine changes of
parameter** (`c > 0`: positive rescaling plus translation). -/
theorem forwardHalfPlateauAverage_comp_pos_iff (r : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (b : ℝ) :
    ForwardHalfPlateauAverage (fun s => c ^ 2 * r (c * s + b)) ↔ ForwardHalfPlateauAverage r := by
  refine ⟨fun h => ?_, fun h => h.comp_pos hc b⟩
  have h2 := h.comp_pos (inv_pos.2 hc) (-(b / c))
  convert h2 using 2 with s
  rw [show c * (c⁻¹ * s + -(b / c)) + b = s by field_simp; ring]
  field_simp

/-- **Orientation-reversing affine changes exchange the directions** (`c < 0`): the forward
condition for `s ↦ c² r(c s + b)` is the forward condition for the reversed `t ↦ r(−t)`. -/
theorem forwardHalfPlateauAverage_comp_neg_iff (r : ℝ → ℝ) {c : ℝ} (hc : c < 0) (b : ℝ) :
    ForwardHalfPlateauAverage (fun s => c ^ 2 * r (c * s + b)) ↔
      ForwardHalfPlateauAverage fun t => r (-t) := by
  have e : (fun s => c ^ 2 * r (c * s + b)) =
      fun s => (-c) ^ 2 * (fun t => r (-t)) ((-c) * s + -b) := by
    funext s
    simp only [neg_sq]
    congr 2
    ring
  rw [e]
  exact forwardHalfPlateauAverage_comp_pos_iff (fun t => r (-t)) (neg_pos.2 hc) (-b)

/-- **Orientation-reversing affine change of parameter** (`c < 0`): with `r̃(s) = c² r(c s + b)`,
`Q⁺_{r̃}(s₀,R) = |c| · Q⁺_{r(−·)}(−(c s₀ + b), |c| R)` — a forward half-line of `r̃` is a backward
half-line of `r`, the weighted integral is scaled by `|c|`, start and width transported. -/
theorem halfQ_comp_affine_neg (r : ℝ → ℝ) {c : ℝ} (hc : c < 0) (b s₀ R : ℝ) :
    halfQ (fun s => c ^ 2 * r (c * s + b)) s₀ R =
      |c| * halfQ (fun t => r (-t)) (-(c * s₀ + b)) (|c| * R) := by
  have e : (fun s => c ^ 2 * r (c * s + b)) =
      fun s => (-c) ^ 2 * (fun t => r (-t)) ((-c) * s + -b) := by
    funext s
    simp only [neg_sq]
    congr 2
    ring
  rw [e, halfQ_comp_affine_pos (fun t => r (-t)) (neg_pos.2 hc) (-b) s₀ R, abs_of_neg hc,
    show -c * s₀ + -b = -(c * s₀ + b) by ring]

/-- **Invariance of the two-sided condition under every affine change of parameter**
(`c ≠ 0`; `c > 0` keeps the two directions, `c < 0` exchanges them). -/
theorem twoSidedHalfPlateauAverage_comp_affine_iff (r : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (b : ℝ) :
    TwoSidedHalfPlateauAverage (fun s => c ^ 2 * r (c * s + b)) ↔
      TwoSidedHalfPlateauAverage r := by
  have hrev : (fun t => c ^ 2 * r (c * -t + b)) = fun s => (-c) ^ 2 * r ((-c) * s + b) := by
    funext t
    simp only [neg_sq]
    congr 2
    ring
  show (ForwardHalfPlateauAverage (fun s => c ^ 2 * r (c * s + b)) ∧
      ForwardHalfPlateauAverage (fun t => c ^ 2 * r (c * -t + b))) ↔ _
  rw [hrev]
  rcases hc.lt_or_gt with h | h
  · rw [forwardHalfPlateauAverage_comp_neg_iff r h,
      forwardHalfPlateauAverage_comp_pos_iff r (neg_pos.2 h)]
    exact and_comm
  · rw [forwardHalfPlateauAverage_comp_pos_iff r h,
      forwardHalfPlateauAverage_comp_neg_iff r (neg_lt_zero.2 h)]
    rfl

/-- Time reversal: the two-sided condition for `r` and for `t ↦ r(−t)` are equivalent. -/
theorem twoSidedHalfPlateauAverage_neg_iff (r : ℝ → ℝ) :
    TwoSidedHalfPlateauAverage (fun t => r (-t)) ↔ TwoSidedHalfPlateauAverage r := by
  have h := twoSidedHalfPlateauAverage_comp_affine_iff r (c := -1) (by norm_num) 0
  have e : (fun s => (-1 : ℝ) ^ 2 * r ((-1) * s + 0)) = fun t => r (-t) := by
    funext t; ring_nf
  rwa [e] at h

/-! ### The half-line wide-plateau estimate -/

/-- **Trace identity on the half-line with the boundary at `a` free**:
`Σ_k I_{[a,a+2R]}(f_{a,R} e_k) = d ∫_a^{a+2R} f'² − Q⁺_{tr K}(a,R) ≤ 2dM²/R − Q⁺_{tr K}(a,R)`. -/
theorem sum_indexForm_half_le {K : ℝ → Matrix (Fin d) (Fin d) ℝ} {a R M : ℝ} (hR : 0 < R)
    (hKc : ContinuousOn K (Icc a (a + 2 * R))) (hM : ∀ u, |deriv plateau u| ≤ M) :
    ∑ k : Fin d, indexForm K (fun t => bumpAt a R t • Pi.single k 1)
      (fun t => bumpAt' a R t • Pi.single k 1) a (a + 2 * R) ≤
      2 * d * M ^ 2 / R - halfQ (fun t => (K t).trace) a R := by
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
    continuous_const.mul ((continuous_bumpAt' a R).pow 2)
  have hc2 : ContinuousOn (fun t => bumpAt a R t ^ 2 * (K t).trace) (Icc a (a + 2 * R)) :=
    ((continuous_bumpAt a R).pow 2).continuousOn.mul hKtr
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
    (hc2.intervalIntegrable_of_Icc hab)]
  have hle : ∫ t in a..(a + 2 * R), (d : ℝ) * bumpAt' a R t ^ 2 ≤ 2 * d * M ^ 2 / R := by
    calc ∫ t in a..(a + 2 * R), (d : ℝ) * bumpAt' a R t ^ 2
        ≤ ∫ t in a..(a + 2 * R), (d : ℝ) * (M / R) ^ 2 := by
          refine intervalIntegral.integral_mono_on hab (hc1.intervalIntegrable _ _)
            intervalIntegrable_const fun t _ => ?_
          have h1 : bumpAt' a R t ^ 2 ≤ (M / R) ^ 2 := by
            have : |bumpAt' a R t| ≤ M / R := by
              simp only [bumpAt', abs_div, abs_of_pos hR]
              exact div_le_div_of_nonneg_right (hM _) hR.le
            exact sq_le_sq' (by linarith [neg_abs_le (bumpAt' a R t)])
              (le_trans (le_abs_self _) this)
          exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
      _ = 2 * d * M ^ 2 / R := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          field_simp
          ring
  rw [halfQ]
  linarith

/-! ### Half-line focusing -/

variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ}

/-- **SG-06 A: half-line focusing for Jacobi matrix systems.**  `K` symmetric (on the open
connected parameter set `S ⊇ [a,∞)`) and continuous on `[a,∞)`, `A' = P`, `P' = −K A`,
`det A(a) ≠ 0`, zero Wronskian, negative initial expansion `θ(a) < 0`, and the half-line
plateau condition for `tr K` at the start `a`: then `det A(b) = 0` for some finite `b > a`.
No pointwise sign of `tr K` is assumed and no bound on `b` is asserted. -/
theorem exists_det_zero_of_halfAvg {S : Set ℝ} (hSo : IsOpen S) (hSc : IsPreconnected S)
    {a : ℝ} (hsub : Ici a ⊆ S)
    (hA : ∀ t ∈ S, HasMDerivAt A (P t) t) (hP : ∀ t ∈ S, HasMDerivAt P (-(K t * A t)) t)
    (hK : ∀ t ∈ S, (K t)ᵀ = K t) (hKc : ∀ t ∈ Ici a, ContinuousAt K t)
    (h0 : (A a).det ≠ 0) (hW0 : wronskian (A a) (P a) = 0) (hθ : theta (A a) (P a) < 0)
    (hav : ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      -ε ≤ halfQ (fun t => (K t).trace) a R) :
    ∃ b, a < b ∧ (A b).det = 0 := by
  classical
  by_contra hno
  push Not at hno
  have hdet : ∀ t ∈ Ici a, (A t).det ≠ 0 := fun t ht => by
    rcases eq_or_lt_of_le (show a ≤ t from ht) with h | h
    · rw [← h]; exact h0
    · exact hno t h
  have ha : a ∈ S := hsub self_mem_Ici
  have hB : ∀ t ∈ Ici a, (expTensor (A t) (P t))ᵀ = expTensor (A t) (P t) := fun t ht =>
    B_symm (by rw [wronskian_const hSo hSc hA hP hK (hsub ht) ha, hW0]) (hdet t ht)
  obtain ⟨M, -, hM⟩ := exists_bound_deriv_plateau
  set c : ℝ := -theta (A a) (P a) with hcdef
  have hc : 0 < c := by linarith
  -- for every `R > 0`: `c ≤ Σ_k I(f_R e_k) ≤ 2dM²/R − Q⁺(R)`
  have hkey : ∀ R, 0 < R → c ≤ 2 * d * M ^ 2 / R - halfQ (fun t => (K t).trace) a R := by
    intro R hR
    have hab : a ≤ a + 2 * R := by linarith
    have hIcc : Icc a (a + 2 * R) ⊆ Ici a := fun t ht => ht.1
    have hfa : bumpAt a R a = 1 := bumpAt_eq_one hR (by simp [hR.le])
    have hfb : bumpAt a R (a + 2 * R) = 0 := bumpAt_eq_zero hR
      (by rw [show a + 2 * R - a = 2 * R by ring, abs_of_pos (by linarith)])
    have hlow : ∀ k : Fin d, -(expTensor (A a) (P a) k k) ≤
        indexForm K (fun t => bumpAt a R t • Pi.single k 1)
          (fun t => bumpAt' a R t • Pi.single k 1) a (a + 2 * R) := by
      intro k
      have hpic := index_eq_picone (V := fun t => bumpAt a R t • Pi.single k 1)
        (V' := fun t => bumpAt' a R t • Pi.single k 1) hab (hIcc.trans hsub) hA hP
        (fun t ht => hKc t (hIcc ht)) (fun t ht => hB t (hIcc ht))
        (fun t ht => hdet t (hIcc ht))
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
    have htheta : ∑ k : Fin d, -(expTensor (A a) (P a) k k) = c := by
      simp only [hcdef, theta, Matrix.trace, Matrix.diag, Finset.sum_neg_distrib]
    rw [htheta] at hsum
    exact hsum.trans (sum_indexForm_half_le hR (fun t ht => (hKc t ht.1).continuousWithinAt) hM)
  -- first `ε = c/4`, then `R` beyond `R₀(ε)` with `2dM²/R ≤ c/4`
  obtain ⟨R₀, hR₀1, hR₀⟩ := hav (c / 4) (by linarith)
  set R : ℝ := max R₀ (8 * d * M ^ 2 / c + 1)
  have hR1 : 1 ≤ R := hR₀1.trans (le_max_left _ _)
  have hRpos : 0 < R := by linarith
  have hQ := hR₀ R (le_max_left _ _)
  have hsmall : 2 * d * M ^ 2 / R ≤ c / 4 := by
    rw [div_le_iff₀ hRpos]
    have : 8 * d * M ^ 2 / c + 1 ≤ R := le_max_right _ _
    have h2 : 8 * d * M ^ 2 ≤ (R - 1) * c := by rw [← div_le_iff₀ hc]; linarith
    nlinarith
  have := hkey R hRpos
  linarith

/-- Half-line focusing from the forward half-line condition for `tr K` (all starting points). -/
theorem exists_det_zero_of_forwardHalf {S : Set ℝ} (hSo : IsOpen S) (hSc : IsPreconnected S)
    {a : ℝ} (hsub : Ici a ⊆ S)
    (hA : ∀ t ∈ S, HasMDerivAt A (P t) t) (hP : ∀ t ∈ S, HasMDerivAt P (-(K t * A t)) t)
    (hK : ∀ t ∈ S, (K t)ᵀ = K t) (hKc : ∀ t ∈ Ici a, ContinuousAt K t)
    (h0 : (A a).det ≠ 0) (hW0 : wronskian (A a) (P a) = 0) (hθ : theta (A a) (P a) < 0)
    (hav : ForwardHalfPlateauAverage fun t => (K t).trace) :
    ∃ b, a < b ∧ (A b).det = 0 :=
  exists_det_zero_of_halfAvg hSo hSc hsub hA hP hK hKc h0 hW0 hθ (hav a)

/-- **Full-line tidal vanishing under the two-sided half-line condition** (SG-05
`tidal_eq_zero_of_index_avg` via `TwoSidedHalfPlateauAverage.plateauAverageNonneg`). -/
theorem tidal_eq_zero_of_index_twoSided {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hKc : Continuous K)
    (hKs : ∀ t, (K t)ᵀ = K t) (hav : TwoSidedHalfPlateauAverage fun t => (K t).trace)
    (hidx : ∀ a b : ℝ, a ≤ b → ∀ V V' : ℝ → Fin d → ℝ, (∀ t ∈ Icc a b, HasVDerivAt V (V' t) t) →
      (∀ t ∈ Icc a b, ContinuousAt V' t) → V a = 0 → V b = 0 → 0 ≤ indexForm K V V' a b)
    (t₀ : ℝ) : K t₀ = 0 := by
  have hKtr : Continuous fun t => (K t).trace := by
    simp only [Matrix.trace, Matrix.diag]
    exact continuous_finsetSum _ fun k _ =>
      (continuous_apply k).comp ((continuous_apply k).comp hKc)
  exact tidal_eq_zero_of_index_avg hKc hKs (hav.plateauAverageNonneg_of_continuous hKtr) hidx t₀

end SingularityLab.MatrixODE
