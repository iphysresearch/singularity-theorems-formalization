import SingularityLab.MatrixODE.IndexForm
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# SG-04 A (matrix layer): vanishing of a tidal matrix with non-negative index forms

Let `K : ℝ → Mat_d(ℝ)` be continuous and symmetric with `tr K ≥ 0`, and suppose the index form
`I_{[a,b]}(V) = ∫_a^b (|V'|² − ⟨K V,V⟩)` is non-negative for **every** interval `[a,b]` and every
`C¹` test field with `V(a) = V(b) = 0` (this is what the absence of conjugate points along a
complete geodesic gives, `index_nonneg_point_source`).  Then `K ≡ 0` (`tidal_eq_zero_of_index_nonneg`).

This module provides the plateau test functions, the polarisation and the localisation lemmas,
and the SG-04 proof of `tidal_eq_zero_of_index_nonneg` (restored here in SG-06 so that importing
this module alone exposes it again, as in SG-04).  The plateau-averaged generalisation
`tidal_eq_zero_of_index_avg` (SG-05, `MatrixODE/PlateauAverage`, `tr K ≥ 0` replaced by a weighted
integral lower bound) has its own proof that does not use this theorem; the pointwise statement
re-derived from it is `tidal_eq_zero_of_index_nonneg_via_avg`.

Proof (no Riccati equation, no initial expansion):
* wide plateaus `f_R(t) = plateau((t − t₀)/R)` (`= 1` on `[t₀ − R, t₀ + R]`) along the constant frame
  vectors `e_i`: `Σ_i I(f_R e_i) = ∫ (d f_R'² − f_R² tr K) ≤ d ∫ f_R'² = O(1/R)`, and each
  `I(f_R e_i) ≥ 0`, so `I(f_R e_i) → 0`;
* a fixed narrow plateau `φ` around `t₀` along `e_j`: `f_R = 1`, `f_R' = 0` on the support of `φ`,
  so `I(f_R e_i + λ φ e_j) = I(f_R e_i) − 2λ ∫ φ K_{ji} + λ² I(φ e_j) ≥ 0` for all `λ`; letting
  `R → ∞` forces `∫ φ K_{ji} = 0`;
* narrow plateaus of every width then give `K_{ji}(t₀) = 0` by continuity.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ}

/-! ### A smooth plateau -/

/-- Smooth plateau: `1` on `[-1,1]`, `0` outside `(-2,2)`, values in `[0,1]`. -/
noncomputable def plateau (u : ℝ) : ℝ :=
  Real.smoothTransition (u + 2) * Real.smoothTransition (2 - u)

theorem contDiff_plateau : ContDiff ℝ 1 plateau := by
  unfold plateau
  have h := Real.smoothTransition.contDiff (n := 1)
  exact (h.comp (contDiff_id.add contDiff_const)).mul (h.comp (contDiff_const.sub contDiff_id))

theorem differentiable_plateau : Differentiable ℝ plateau :=
  contDiff_plateau.differentiable one_ne_zero

theorem continuous_deriv_plateau : Continuous (deriv plateau) :=
  contDiff_plateau.continuous_deriv le_rfl

theorem plateau_nonneg (u : ℝ) : 0 ≤ plateau u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem plateau_le_one (u : ℝ) : plateau u ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

theorem plateau_eq_one {u : ℝ} (hu : |u| ≤ 1) : plateau u = 1 := by
  rw [abs_le] at hu
  unfold plateau
  rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le
    (by linarith), one_mul]

theorem plateau_eq_zero {u : ℝ} (hu : 2 ≤ |u|) : plateau u = 0 := by
  unfold plateau
  rcases le_abs'.1 hu with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (show 2 - u ≤ 0 by linarith), mul_zero]

theorem deriv_plateau_eq_zero {u : ℝ} (hu : |u| ≤ 1 ∨ 2 ≤ |u|) : deriv plateau u = 0 := by
  rcases hu with hu | hu
  · refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun v => ?_)
    rw [plateau_eq_one hu]; exact plateau_le_one v
  · refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun v => ?_)
    rw [plateau_eq_zero hu]; exact plateau_nonneg v

theorem exists_bound_deriv_plateau : ∃ M, 0 ≤ M ∧ ∀ u, |deriv plateau u| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    continuous_deriv_plateau.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun u => ?_⟩
  by_cases hu : 2 ≤ |u|
  · rw [deriv_plateau_eq_zero (Or.inr hu), abs_zero]; exact le_max_right _ _
  · push Not at hu
    have := hM u (by rw [Set.mem_Icc, ← abs_le]; exact hu.le)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)

/-- Rescaled plateau around `t₀` of half-width `r`. -/
noncomputable def bumpAt (t₀ r t : ℝ) : ℝ := plateau ((t - t₀) / r)

/-- Derivative of the rescaled plateau. -/
noncomputable def bumpAt' (t₀ r t : ℝ) : ℝ := deriv plateau ((t - t₀) / r) / r

theorem hasDerivAt_bumpAt (t₀ r t : ℝ) : HasDerivAt (bumpAt t₀ r) (bumpAt' t₀ r t) t := by
  have h1 : HasDerivAt (fun t => (t - t₀) / r) (1 / r) t :=
    ((hasDerivAt_id t).sub_const t₀).div_const r
  have := (differentiable_plateau ((t - t₀) / r)).hasDerivAt.comp t h1
  rw [show bumpAt' t₀ r t = deriv plateau ((t - t₀) / r) * (1 / r) by simp only [bumpAt']; ring]
  exact this

@[fun_prop]
theorem continuous_bumpAt (t₀ r : ℝ) : Continuous (bumpAt t₀ r) :=
  differentiable_plateau.continuous.comp ((continuous_id.sub continuous_const).div_const r)

@[fun_prop]
theorem continuous_bumpAt' (t₀ r : ℝ) : Continuous (bumpAt' t₀ r) :=
  (continuous_deriv_plateau.comp ((continuous_id.sub continuous_const).div_const r)).div_const r

theorem bumpAt_eq_zero {t₀ r t : ℝ} (hr : 0 < r) (ht : 2 * r ≤ |t - t₀|) : bumpAt t₀ r t = 0 :=
  plateau_eq_zero (by rw [abs_div, abs_of_pos hr, le_div_iff₀ hr]; linarith)

theorem bumpAt'_eq_zero {t₀ r t : ℝ} (hr : 0 < r) (ht : 2 * r ≤ |t - t₀|) : bumpAt' t₀ r t = 0 := by
  simp only [bumpAt']
  rw [deriv_plateau_eq_zero (Or.inr (by rw [abs_div, abs_of_pos hr, le_div_iff₀ hr]; linarith)),
    zero_div]

theorem bumpAt_eq_one {t₀ r t : ℝ} (hr : 0 < r) (ht : |t - t₀| ≤ r) : bumpAt t₀ r t = 1 :=
  plateau_eq_one (by rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; linarith)

theorem bumpAt'_eq_zero_of_le {t₀ r t : ℝ} (hr : 0 < r) (ht : |t - t₀| ≤ r) : bumpAt' t₀ r t = 0 := by
  simp only [bumpAt']
  rw [deriv_plateau_eq_zero (Or.inl (by rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; linarith)),
    zero_div]

/-! ### Test fields along constant frame vectors -/

theorem hasVDerivAt_smul_const {f : ℝ → ℝ} {f' : ℝ} {t : ℝ} (hf : HasDerivAt f f' t)
    (c : Fin d → ℝ) : HasVDerivAt (fun s => f s • c) (f' • c) t := fun i => by
  simpa [Pi.smul_apply, smul_eq_mul] using hf.mul_const (c i)

theorem indexIntegrand_smul_single (K : Matrix (Fin d) (Fin d) ℝ) (f f' : ℝ) (k : Fin d) :
    indexIntegrand K (f • Pi.single k 1) (f' • Pi.single k 1) = f' ^ 2 - f ^ 2 * K k k := by
  simp [indexIntegrand, Matrix.mulVec_smul, dotProduct_single]
  ring

theorem smul_single_dot (a b : ℝ) (i j : Fin d) :
    (a • (Pi.single i 1 : Fin d → ℝ)) ⬝ᵥ (b • Pi.single j 1) = a * b * (Pi.single i (1 : ℝ) : Fin d → ℝ) j := by
  simp [dotProduct_single]
  ring

theorem mulVec_smul_single_dot (K : Matrix (Fin d) (Fin d) ℝ) (a b : ℝ) (i j : Fin d) :
    (K *ᵥ (a • Pi.single i 1)) ⬝ᵥ (b • Pi.single j 1) = a * b * K j i := by
  simp [Matrix.mulVec_smul, dotProduct_single]
  ring

/-- Polarisation of the index integrand (symmetric `K`). -/
theorem indexIntegrand_add_smul {K : Matrix (Fin d) (Fin d) ℝ} (hK : Kᵀ = K)
    (x x' y y' : Fin d → ℝ) (lam : ℝ) :
    indexIntegrand K (x + lam • y) (x' + lam • y') = indexIntegrand K x x' +
      2 * lam * (x' ⬝ᵥ y' - (K *ᵥ x) ⬝ᵥ y) + lam ^ 2 * indexIntegrand K y y' := by
  have hs : (K *ᵥ y) ⬝ᵥ x = (K *ᵥ x) ⬝ᵥ y := by
    rw [symm_dot hK, dotProduct_comm]
  have hs' : y' ⬝ᵥ x' = x' ⬝ᵥ y' := dotProduct_comm _ _
  simp only [indexIntegrand, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [hs, hs']
  ring

/-- A continuous function vanishing outside `[t₀ − 1, t₀ + 1]` has the same integral over any
larger symmetric interval. -/
theorem integral_eq_of_support {g : ℝ → ℝ} (hg : Continuous g) {t₀ R : ℝ} (hR : 1 ≤ R)
    (hzero : ∀ t, 1 ≤ |t - t₀| → g t = 0) :
    ∫ t in (t₀ - 2 * R)..(t₀ + 2 * R), g t = ∫ t in (t₀ - 1)..(t₀ + 1), g t := by
  have hi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (t₀ - 1)) (hi (t₀ - 1) _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (t₀ - 1) (t₀ + 1)) (hi (t₀ + 1) _)]
  have h1 : ∫ t in (t₀ - 2 * R)..(t₀ - 1), g t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]; · simp
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact hzero t (by rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]; linarith [ht.2])
  have h2 : ∫ t in (t₀ + 1)..(t₀ + 2 * R), g t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]; · simp
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact hzero t (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1])
  rw [h1, h2, zero_add, add_zero]

/-- Narrow plateau test: a continuous `g` with `∫ bumpAt t₀ δ · g = 0` for all small `δ` vanishes
at `t₀`. -/
theorem eq_zero_of_bump_integral {g : ℝ → ℝ} (hg : Continuous g) {t₀ : ℝ}
    (h : ∀ δ, 0 < δ → δ ≤ 1 / 2 → ∫ t in (t₀ - 1)..(t₀ + 1), bumpAt t₀ δ t * g t = 0) :
    g t₀ = 0 := by
  -- the positive case, applied to `g` and `-g`
  have key : ∀ g : ℝ → ℝ, Continuous g →
      (∀ δ, 0 < δ → δ ≤ 1 / 2 → ∫ t in (t₀ - 1)..(t₀ + 1), bumpAt t₀ δ t * g t = 0) →
      ¬ 0 < g t₀ := by
    intro g hg h hpos
    obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.1 hg.continuousAt (g t₀ / 2) (by linarith)
    set δ : ℝ := min (ε / 4) (1 / 4)
    have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ2 : δ ≤ 1 / 2 := (min_le_right _ _).trans (by norm_num)
    have hpos_near : ∀ t, |t - t₀| < 2 * δ → 0 < g t := by
      intro t ht
      have hd : dist t t₀ < ε := by
        rw [Real.dist_eq]; exact ht.trans_le (by linarith [min_le_left (ε / 4) (1 / 4)])
      have := hball hd
      rw [Real.dist_eq, abs_lt] at this
      linarith [this.1]
    have hnn : ∀ t, 0 ≤ bumpAt t₀ δ t * g t := by
      intro t
      by_cases ht : |t - t₀| < 2 * δ
      · exact mul_nonneg (plateau_nonneg _) (hpos_near t ht).le
      · rw [bumpAt_eq_zero hδ (not_lt.1 ht), zero_mul]
    have hcont : Continuous fun t => bumpAt t₀ δ t * g t := (continuous_bumpAt t₀ δ).mul hg
    have hi : ∀ a b : ℝ, IntervalIntegrable (fun t => bumpAt t₀ δ t * g t) volume a b :=
      fun a b => hcont.intervalIntegrable a b
    have hmid : 0 < ∫ t in (t₀ - δ)..(t₀ + δ), bumpAt t₀ δ t * g t := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (hi _ _) (fun t ht => ?_)
        (by linarith)
      have habs : |t - t₀| ≤ δ := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      rw [bumpAt_eq_one hδ habs, one_mul]
      exact hpos_near t (by linarith)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hi (t₀ - 1) (t₀ - δ))
      (hi (t₀ - δ) (t₀ + 1))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hi (t₀ - δ) (t₀ + δ))
      (hi (t₀ + δ) (t₀ + 1))
    have h1 : 0 ≤ ∫ t in (t₀ - 1)..(t₀ - δ), bumpAt t₀ δ t * g t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ => hnn t
    have h3 : 0 ≤ ∫ t in (t₀ + δ)..(t₀ + 1), bumpAt t₀ δ t * g t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ => hnn t
    have := h δ hδ hδ2
    linarith
  rcases lt_trichotomy (g t₀) 0 with hlt | heq | hgt
  · exfalso
    refine key (fun t => -g t) hg.neg (fun δ hδ hδ2 => ?_) (by linarith)
    have := h δ hδ hδ2
    simp only [mul_neg, intervalIntegral.integral_neg, this, neg_zero]
  · exact heq
  · exact absurd hgt (key g hg h)


/-- **A tidal matrix with non-negative trace whose index forms are non-negative on every interval
vanishes identically.** -/
theorem tidal_eq_zero_of_index_nonneg {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hKc : Continuous K)
    (hKs : ∀ t, (K t)ᵀ = K t) (htr : ∀ t, 0 ≤ (K t).trace)
    (hidx : ∀ a b : ℝ, a ≤ b → ∀ V V' : ℝ → Fin d → ℝ, (∀ t ∈ Icc a b, HasVDerivAt V (V' t) t) →
      (∀ t ∈ Icc a b, ContinuousAt V' t) → V a = 0 → V b = 0 → 0 ≤ indexForm K V V' a b)
    (t₀ : ℝ) : K t₀ = 0 := by
  classical
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_plateau
  have hKe : ∀ i j, Continuous fun t => K t i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp hKc)
  ext j i
  simp only [Matrix.zero_apply]
  set e : Fin d → Fin d → ℝ := fun k => Pi.single k 1
  -- the wide field `f_R e_i`
  set V : ℝ → ℝ → Fin d → ℝ := fun R t => bumpAt t₀ R t • e i
  set V' : ℝ → ℝ → Fin d → ℝ := fun R t => bumpAt' t₀ R t • e i
  have hfa : ∀ R, 0 < R → bumpAt t₀ R (t₀ - 2 * R) = 0 := fun R hR =>
    bumpAt_eq_zero hR (by rw [show t₀ - 2 * R - t₀ = -(2 * R) by ring, abs_neg,
      abs_of_pos (by linarith)])
  have hfb : ∀ R, 0 < R → bumpAt t₀ R (t₀ + 2 * R) = 0 := fun R hR =>
    bumpAt_eq_zero hR (by rw [show t₀ + 2 * R - t₀ = 2 * R by ring, abs_of_pos (by linarith)])
  -- `I(f_R e_k) ≥ 0` and their sum is `≤ d ∫ f_R'²`
  have hint_cont : ∀ (R : ℝ) (k : Fin d), Continuous fun t =>
      indexIntegrand (K t) (bumpAt t₀ R t • e k) (bumpAt' t₀ R t • e k) := by
    intro R k
    unfold indexIntegrand
    refine (((continuous_bumpAt' t₀ R).smul continuous_const).dotProduct
      ((continuous_bumpAt' t₀ R).smul continuous_const)).sub ?_
    exact (hKc.matrix_mulVec ((continuous_bumpAt t₀ R).smul continuous_const)).dotProduct
      ((continuous_bumpAt t₀ R).smul continuous_const)
  have hwide : ∀ R, 1 ≤ R → indexForm K (V R) (V' R) (t₀ - 2 * R) (t₀ + 2 * R) ≤
      4 * d * M ^ 2 / R := by
    intro R hR
    have hR0 : 0 < R := by linarith
    have hnonneg : ∀ k : Fin d, 0 ≤ indexForm K (fun t => bumpAt t₀ R t • e k)
        (fun t => bumpAt' t₀ R t • e k) (t₀ - 2 * R) (t₀ + 2 * R) := fun k =>
      hidx _ _ (by linarith) _ _ (fun t _ => hasVDerivAt_smul_const (hasDerivAt_bumpAt t₀ R t) _)
        (fun t _ => ((continuous_bumpAt' t₀ R).smul continuous_const).continuousAt)
        (by simp [hfa R hR0]) (by simp [hfb R hR0])
    have hsum : ∑ k : Fin d, indexForm K (fun t => bumpAt t₀ R t • e k)
        (fun t => bumpAt' t₀ R t • e k) (t₀ - 2 * R) (t₀ + 2 * R) ≤ 4 * d * M ^ 2 / R := by
      unfold indexForm
      rw [← intervalIntegral.integral_finsetSum fun k _ => (hint_cont R k).intervalIntegrable _ _]
      have hpt : ∀ t, ∑ k : Fin d, indexIntegrand (K t) (bumpAt t₀ R t • e k)
          (bumpAt' t₀ R t • e k) = d * bumpAt' t₀ R t ^ 2 - bumpAt t₀ R t ^ 2 * (K t).trace := by
        intro t
        simp only [e, indexIntegrand_smul_single, Finset.sum_sub_distrib, Matrix.trace,
          Matrix.diag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
      have hle : ∀ t ∈ Icc (t₀ - 2 * R) (t₀ + 2 * R), ∑ k : Fin d, indexIntegrand (K t)
          (bumpAt t₀ R t • e k) (bumpAt' t₀ R t • e k) ≤ d * (M / R) ^ 2 := by
        intro t _
        rw [hpt t]
        have h1 : bumpAt' t₀ R t ^ 2 ≤ (M / R) ^ 2 := by
          have : |bumpAt' t₀ R t| ≤ M / R := by
            simp only [bumpAt', abs_div, abs_of_pos hR0]
            exact div_le_div_of_nonneg_right (hM _) hR0.le
          exact sq_le_sq' (by linarith [neg_abs_le (bumpAt' t₀ R t)]) (le_trans (le_abs_self _) this)
        have h2 : 0 ≤ bumpAt t₀ R t ^ 2 * (K t).trace := mul_nonneg (sq_nonneg _) (htr t)
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        nlinarith
      calc ∫ t in (t₀ - 2 * R)..(t₀ + 2 * R), ∑ k : Fin d, indexIntegrand (K t)
            (bumpAt t₀ R t • e k) (bumpAt' t₀ R t • e k)
          ≤ ∫ t in (t₀ - 2 * R)..(t₀ + 2 * R), d * (M / R) ^ 2 :=
            intervalIntegral.integral_mono_on (by linarith)
              ((continuous_finsetSum _ fun k _ => hint_cont R k).intervalIntegrable _ _)
              intervalIntegrable_const hle
        _ = 4 * d * M ^ 2 / R := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            field_simp
            ring
    calc indexForm K (V R) (V' R) (t₀ - 2 * R) (t₀ + 2 * R)
        ≤ ∑ k : Fin d, indexForm K (fun t => bumpAt t₀ R t • e k)
            (fun t => bumpAt' t₀ R t • e k) (t₀ - 2 * R) (t₀ + 2 * R) :=
          Finset.single_le_sum (f := fun k => indexForm K (fun t => bumpAt t₀ R t • e k)
            (fun t => bumpAt' t₀ R t • e k) (t₀ - 2 * R) (t₀ + 2 * R))
            (fun k _ => hnonneg k) (Finset.mem_univ i)
      _ ≤ _ := hsum
  -- the narrow test: `∫ φ_δ K_{ji} = 0`
  refine eq_zero_of_bump_integral (hKe j i) fun δ hδ hδ2 => ?_
  set φ : ℝ → ℝ := bumpAt t₀ δ
  set φ' : ℝ → ℝ := bumpAt' t₀ δ
  set B : ℝ := ∫ t in (t₀ - 1)..(t₀ + 1), φ t * K t j i
  set C : ℝ := ∫ t in (t₀ - 1)..(t₀ + 1), indexIntegrand (K t) (φ t • e j) (φ' t • e j)
  have hφ0 : ∀ t, 1 ≤ |t - t₀| → φ t = 0 := fun t ht => bumpAt_eq_zero hδ (by linarith)
  have hφ'0 : ∀ t, 1 ≤ |t - t₀| → φ' t = 0 := fun t ht => bumpAt'_eq_zero hδ (by linarith)
  -- the quadratic inequality
  have hquad : ∀ R, 1 ≤ R → ∀ lam : ℝ, 0 ≤ 4 * d * M ^ 2 / R - 2 * lam * B + lam ^ 2 * C := by
    intro R hR lam
    have hR0 : 0 < R := by linarith
    -- pointwise structure on the support of `φ`
    have hff : ∀ t, bumpAt' t₀ R t * φ' t = 0 ∧ bumpAt t₀ R t * φ t = φ t := by
      intro t
      by_cases ht : |t - t₀| < 1
      · have hle : |t - t₀| ≤ R := by linarith
        rw [bumpAt'_eq_zero_of_le hR0 hle, bumpAt_eq_one hR0 hle]; simp
      · push Not at ht
        rw [hφ'0 t ht, hφ0 t ht]; simp
    have hfa1 : 1 ≤ |t₀ - 2 * R - t₀| := by
      rw [show t₀ - 2 * R - t₀ = -(2 * R) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
    have hfb1 : 1 ≤ |t₀ + 2 * R - t₀| := by
      rw [show t₀ + 2 * R - t₀ = 2 * R by ring, abs_of_pos (by linarith)]; linarith
    set U : ℝ → Fin d → ℝ := fun t => V R t + lam • (φ t • e j)
    set U' : ℝ → Fin d → ℝ := fun t => V' R t + lam • (φ' t • e j)
    have hU := hidx (t₀ - 2 * R) (t₀ + 2 * R) (by linarith) U U'
      (fun t _ => fun k => by
        have h1 := hasVDerivAt_smul_const (hasDerivAt_bumpAt t₀ R t) (e i) k
        have h2 := hasVDerivAt_smul_const (hasDerivAt_bumpAt t₀ δ t) (e j) k
        have h3 := h1.fun_add (h2.const_mul lam)
        simpa [U, U', V, V', φ, φ', Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h3)
      (fun t _ => by
        have hc : Continuous U' := by simp only [U', V', φ']; fun_prop
        exact hc.continuousAt)
      (by simp only [U, V, φ, hfa R hR0, hφ0 _ hfa1]; simp)
      (by simp only [U, V, φ, hfb R hR0, hφ0 _ hfb1]; simp)
    have hpt : ∀ t, indexIntegrand (K t) (U t) (U' t) =
        indexIntegrand (K t) (V R t) (V' R t) + 2 * lam * (-(φ t * K t j i)) +
          lam ^ 2 * indexIntegrand (K t) (φ t • e j) (φ' t • e j) := by
      intro t
      rw [indexIntegrand_add_smul (hKs t)]
      congr 2
      obtain ⟨h1, h2⟩ := hff t
      simp only [V, V', e]
      rw [smul_single_dot, mulVec_smul_single_dot, h1, h2]
      ring
    have hcV := (hint_cont R i)
    have hcB : Continuous fun t => φ t * K t j i := (continuous_bumpAt t₀ δ).mul (hKe j i)
    have hcC : Continuous fun t => indexIntegrand (K t) (φ t • e j) (φ' t • e j) := by
      unfold indexIntegrand
      refine (((continuous_bumpAt' t₀ δ).smul continuous_const).dotProduct
        ((continuous_bumpAt' t₀ δ).smul continuous_const)).sub ?_
      exact (hKc.matrix_mulVec ((continuous_bumpAt t₀ δ).smul continuous_const)).dotProduct
        ((continuous_bumpAt t₀ δ).smul continuous_const)
    have hexp : indexForm K U U' (t₀ - 2 * R) (t₀ + 2 * R) =
        indexForm K (V R) (V' R) (t₀ - 2 * R) (t₀ + 2 * R) - 2 * lam * B + lam ^ 2 * C := by
      unfold indexForm
      simp_rw [hpt]
      have hA : IntervalIntegrable (fun t => indexIntegrand (K t) (V R t) (V' R t)) volume
          (t₀ - 2 * R) (t₀ + 2 * R) := hcV.intervalIntegrable _ _
      have hB' : IntervalIntegrable (fun t => 2 * lam * -(φ t * K t j i)) volume
          (t₀ - 2 * R) (t₀ + 2 * R) := (continuous_const.mul hcB.neg).intervalIntegrable _ _
      have hC' : IntervalIntegrable (fun t => lam ^ 2 * indexIntegrand (K t) (φ t • e j) (φ' t • e j))
          volume (t₀ - 2 * R) (t₀ + 2 * R) := (continuous_const.mul hcC).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hA.add hB') hC', intervalIntegral.integral_add hA hB',
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_neg,
        integral_eq_of_support hcB hR fun t ht => by simp [hφ0 t ht],
        integral_eq_of_support hcC hR fun t ht => by
          simp [indexIntegrand, hφ0 t ht, hφ'0 t ht]]
      ring
    have := hwide R hR
    linarith
  -- `B = 0`
  by_contra hB
  set c : ℝ := |C| + 1
  have hc : 0 < c := by positivity
  set lam : ℝ := B / (2 * c)
  have hneg : -2 * lam * B + lam ^ 2 * C ≤ -(3 * B ^ 2 / (4 * c)) := by
    have hC : C ≤ c := by simp only [c]; linarith [le_abs_self C]
    have hlam2 : lam ^ 2 * C ≤ lam ^ 2 * c := mul_le_mul_of_nonneg_left hC (sq_nonneg _)
    have e1 : -2 * lam * B = -(B ^ 2 / c) := by simp only [lam]; field_simp
    have e2 : lam ^ 2 * c = B ^ 2 / (4 * c) := by simp only [lam]; field_simp; ring
    have e3 : -(B ^ 2 / c) + B ^ 2 / (4 * c) = -(3 * B ^ 2 / (4 * c)) := by field_simp; ring
    linarith
  have hBpos : 0 < 3 * B ^ 2 / (4 * c) := by
    have : 0 < B ^ 2 := by positivity
    positivity
  set R : ℝ := max 1 (2 * (4 * d * M ^ 2) / (3 * B ^ 2 / (4 * c)) + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := by linarith
  have hsmall : 4 * d * M ^ 2 / R < 3 * B ^ 2 / (4 * c) := by
    have hnum : 0 ≤ 4 * (d : ℝ) * M ^ 2 := by positivity
    rw [div_lt_iff₀ hRpos]
    have : 2 * (4 * d * M ^ 2) / (3 * B ^ 2 / (4 * c)) + 1 ≤ R := le_max_right _ _
    have h2 : 2 * (4 * d * M ^ 2) ≤ (R - 1) * (3 * B ^ 2 / (4 * c)) := by
      rw [← div_le_iff₀ hBpos]; linarith
    nlinarith
  have := hquad R hR1 lam
  linarith

end SingularityLab.MatrixODE
