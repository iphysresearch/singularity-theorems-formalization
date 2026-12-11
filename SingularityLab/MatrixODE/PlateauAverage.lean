import SingularityLab.MatrixODE.TidalVanish

/-!
# SG-05 A (matrix layer): plateau-weighted average convergence and full-line tidal vanishing

For `t₀ ∈ ℝ`, `R > 0` let `f_{t₀,R}(t) = plateau((t − t₀)/R)` (`bumpAt t₀ R`; `= 1` for
`|t − t₀| ≤ R`, `= 0` for `|t − t₀| ≥ 2R`) and

`Q_r(t₀,R) = ∫_{t₀−2R}^{t₀+2R} f_{t₀,R}(t)² r(t) dt`  (`plateauQ`).

`PlateauAverageNonneg r` is the exact quantified statement

`∀ t₀, ∀ ε > 0, ∃ R₀ ≥ 1, ∀ R ≥ R₀, Q_r(t₀,R) ≥ −ε`,

i.e. `liminf_{R→∞} Q_r(t₀,R) ≥ 0` for every centre `t₀`.  It is a lower bound on a **weighted
curvature integral**; nothing is divided by `R` (it is not a Cesàro mean), and `r` need not be
integrable on `ℝ`.

* `plateauAverageNonneg_of_nonneg`: pointwise `r ≥ 0` implies the condition.
* `plateauQ_comp_affine`, `plateauAverageNonneg_comp_affine_iff`: under an affine change of the
  parameter `s ↦ a s + b` (`a ≠ 0`, including reversal) with the quadratic weight `a²` of a
  rescaled velocity, `Q` is multiplied by `|a|` and the centre/width are transported; the
  condition is invariant.
* `tidal_eq_zero_of_index_avg` (main): `K` continuous and symmetric, every index form on every
  finite interval non-negative, and `PlateauAverageNonneg (tr K)` imply `K ≡ 0`.  No pointwise
  `tr K ≥ 0` is assumed.
* `tidal_eq_zero_of_index_nonneg_via_avg`: the SG-04 pointwise statement as a corollary (the
  SG-04 theorem `tidal_eq_zero_of_index_nonneg` itself keeps its own proof in `TidalVanish`).

Proof of the main theorem (the SG-04 argument with the trace term kept):
`Σ_i I(f_R e_i) = d ∫ f_R'² − Q_{tr K}(t₀,R) ≤ 4dM²/R − Q_{tr K}(t₀,R)` (`sum_indexForm_wide_le`),
each `I(f_R e_i) ≥ 0`; for a fixed narrow plateau `φ` around `t₀` along `e_j` the wide plateau is
`1` on its support, so `0 ≤ I(f_R e_i + λ φ e_j) ≤ 4dM²/R − Q − 2λ ∫ φ K_{ji} + λ² I(φ e_j)`.  If
`B = ∫ φ K_{ji} ≠ 0`, choose `λ` so that the `λ`-terms are `≤ −η < 0`, then `ε = η/2` and `R`
beyond both `R₀(ε)` and the size making `4dM²/R < η/2`: contradiction.  Hence `B = 0` for every
narrow width, and `K_{ji}(t₀) = 0` by continuity (`eq_zero_of_bump_integral`).
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ}

/-! ### The weighted plateau integral and the averaged condition -/

/-- `Q_r(t₀,R) = ∫_{t₀−2R}^{t₀+2R} plateau((t − t₀)/R)² r(t) dt`: the plateau-weighted integral
of `r` (not divided by `R`). -/
noncomputable def plateauQ (r : ℝ → ℝ) (t₀ R : ℝ) : ℝ :=
  ∫ t in (t₀ - 2 * R)..(t₀ + 2 * R), bumpAt t₀ R t ^ 2 * r t

/-- **Plateau-average non-negativity** (SG-05 contract §1): for every centre `t₀` and every
`ε > 0` there is `R₀ ≥ 1` such that `Q_r(t₀,R) ≥ −ε` for **all** `R ≥ R₀`. -/
def PlateauAverageNonneg (r : ℝ → ℝ) : Prop :=
  ∀ t₀ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → -ε ≤ plateauQ r t₀ R

/-- Pointwise non-negativity implies the averaged condition (no integrability on `ℝ` needed). -/
theorem plateauAverageNonneg_of_nonneg {r : ℝ → ℝ} (h : ∀ t, 0 ≤ r t) :
    PlateauAverageNonneg r := fun t₀ ε hε =>
  ⟨1, le_rfl, fun R hR => (neg_nonpos.2 hε.le).trans
    (intervalIntegral.integral_nonneg (by linarith) fun t _ => mul_nonneg (sq_nonneg _) (h t))⟩

theorem plateau_neg (u : ℝ) : plateau (-u) = plateau u := by
  unfold plateau
  rw [mul_comm]
  congr 1 <;> ring_nf

/-- **Affine change of parameter.**  For `a ≠ 0`, with `r̃(s) = a² r(a s + b)` (the Ricci term of
the velocity of `s ↦ γ(a s + b)`), `Q_{r̃}(s₀,R) = |a| Q_r(a s₀ + b, |a| R)`. -/
theorem plateauQ_comp_affine (r : ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) (b s₀ R : ℝ) :
    plateauQ (fun s => a ^ 2 * r (a * s + b)) s₀ R =
      |a| * plateauQ r (a * s₀ + b) (|a| * R) := by
  have hb : ∀ s, bumpAt s₀ R s = bumpAt (a * s₀ + b) (|a| * R) (a * s + b) := by
    intro s
    simp only [bumpAt]
    rcases ha.lt_or_gt with h | h
    · rw [abs_of_neg h, show a * s + b - (a * s₀ + b) = (-a) * (-(s - s₀)) by ring,
        mul_div_mul_left _ _ (neg_ne_zero.2 ha), neg_div, plateau_neg]
    · rw [abs_of_pos h, show a * s + b - (a * s₀ + b) = a * (s - s₀) by ring,
        mul_div_mul_left _ _ ha]
  have hL : plateauQ (fun s => a ^ 2 * r (a * s + b)) s₀ R =
      a ^ 2 * ∫ s in (s₀ - 2 * R)..(s₀ + 2 * R),
        (fun t => bumpAt (a * s₀ + b) (|a| * R) t ^ 2 * r t) (a * s + b) := by
    rw [plateauQ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hb s]; ring
  rw [hL, intervalIntegral.integral_comp_mul_add
    (fun t => bumpAt (a * s₀ + b) (|a| * R) t ^ 2 * r t) ha b, smul_eq_mul, plateauQ]
  rcases ha.lt_or_gt with h | h
  · have e1 : a * (s₀ - 2 * R) + b = a * s₀ + b + 2 * (|a| * R) := by rw [abs_of_neg h]; ring
    have e2 : a * (s₀ + 2 * R) + b = a * s₀ + b - 2 * (|a| * R) := by rw [abs_of_neg h]; ring
    rw [e1, e2, intervalIntegral.integral_symm, abs_of_neg h]
    field_simp
  · have e1 : a * (s₀ - 2 * R) + b = a * s₀ + b - 2 * (|a| * R) := by rw [abs_of_pos h]; ring
    have e2 : a * (s₀ + 2 * R) + b = a * s₀ + b + 2 * (|a| * R) := by rw [abs_of_pos h]; ring
    rw [e1, e2, abs_of_pos h]
    field_simp

/-- The averaged condition survives an affine change of parameter (one direction). -/
theorem PlateauAverageNonneg.comp_affine {r : ℝ → ℝ} (hr : PlateauAverageNonneg r) {a : ℝ}
    (ha : a ≠ 0) (b : ℝ) : PlateauAverageNonneg fun s => a ^ 2 * r (a * s + b) := by
  intro s₀ ε hε
  have hpa : 0 < |a| := abs_pos.2 ha
  obtain ⟨R₀, hR₀1, hR₀⟩ := hr (a * s₀ + b) (ε / |a|) (div_pos hε hpa)
  refine ⟨max 1 (R₀ / |a|), le_max_left _ _, fun R hR => ?_⟩
  have hR' : R₀ ≤ |a| * R := by
    have := (le_max_right _ _).trans hR
    rw [div_le_iff₀ hpa] at this; linarith
  have h := hR₀ _ hR'
  rw [plateauQ_comp_affine r ha]
  have : |a| * (-(ε / |a|)) = -ε := by field_simp
  nlinarith

/-- **Invariance of the averaged condition under affine reparametrisation** (`a ≠ 0`; `a > 0` is
an orientation-preserving rescaling plus translation, `a < 0` includes reversal). -/
theorem plateauAverageNonneg_comp_affine_iff (r : ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    PlateauAverageNonneg (fun s => a ^ 2 * r (a * s + b)) ↔ PlateauAverageNonneg r := by
  refine ⟨fun h => ?_, fun h => h.comp_affine ha b⟩
  have h2 := h.comp_affine (inv_ne_zero ha) (-(b / a))
  convert h2 using 2 with s
  rw [show a * (a⁻¹ * s + -(b / a)) + b = s by field_simp; ring]
  field_simp

/-! ### The wide-plateau estimate -/

theorem continuous_indexIntegrand_bump {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hKc : Continuous K)
    (t₀ R : ℝ) (c : Fin d → ℝ) :
    Continuous fun t => indexIntegrand (K t) (bumpAt t₀ R t • c) (bumpAt' t₀ R t • c) := by
  unfold indexIntegrand
  refine (((continuous_bumpAt' t₀ R).smul continuous_const).dotProduct
    ((continuous_bumpAt' t₀ R).smul continuous_const)).sub ?_
  exact (hKc.matrix_mulVec ((continuous_bumpAt t₀ R).smul continuous_const)).dotProduct
    ((continuous_bumpAt t₀ R).smul continuous_const)

/-- **Trace identity with the averaged term kept**:
`Σ_k I(f_R e_k) = d ∫ f_R'² − Q_{tr K}(t₀,R) ≤ 4 d M²/R − Q_{tr K}(t₀,R)`. -/
theorem sum_indexForm_wide_le {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hKc : Continuous K) {M : ℝ}
    (hM : ∀ u, |deriv plateau u| ≤ M) (t₀ : ℝ) {R : ℝ} (hR : 0 < R) :
    ∑ k : Fin d, indexForm K (fun t => bumpAt t₀ R t • Pi.single k 1)
      (fun t => bumpAt' t₀ R t • Pi.single k 1) (t₀ - 2 * R) (t₀ + 2 * R) ≤
      4 * d * M ^ 2 / R - plateauQ (fun t => (K t).trace) t₀ R := by
  classical
  have hKtr : Continuous fun t => (K t).trace := by
    simp only [Matrix.trace, Matrix.diag]
    exact continuous_finsetSum _ fun k _ =>
      (continuous_apply k).comp ((continuous_apply k).comp hKc)
  unfold indexForm
  rw [← intervalIntegral.integral_finsetSum fun k _ =>
    (continuous_indexIntegrand_bump hKc t₀ R _).intervalIntegrable _ _]
  have hpt : ∀ t, ∑ k : Fin d, indexIntegrand (K t) (bumpAt t₀ R t • Pi.single k 1)
      (bumpAt' t₀ R t • Pi.single k 1) =
        d * bumpAt' t₀ R t ^ 2 - bumpAt t₀ R t ^ 2 * (K t).trace := by
    intro t
    simp only [indexIntegrand_smul_single, Finset.sum_sub_distrib, Matrix.trace,
      Matrix.diag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
  simp_rw [hpt]
  have hc1 : Continuous fun t => (d : ℝ) * bumpAt' t₀ R t ^ 2 :=
    continuous_const.mul ((continuous_bumpAt' t₀ R).pow 2)
  have hc2 : Continuous fun t => bumpAt t₀ R t ^ 2 * (K t).trace :=
    ((continuous_bumpAt t₀ R).pow 2).mul hKtr
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have hle : ∫ t in (t₀ - 2 * R)..(t₀ + 2 * R), (d : ℝ) * bumpAt' t₀ R t ^ 2 ≤
      4 * d * M ^ 2 / R := by
    calc ∫ t in (t₀ - 2 * R)..(t₀ + 2 * R), (d : ℝ) * bumpAt' t₀ R t ^ 2
        ≤ ∫ t in (t₀ - 2 * R)..(t₀ + 2 * R), (d : ℝ) * (M / R) ^ 2 := by
          refine intervalIntegral.integral_mono_on (by linarith) (hc1.intervalIntegrable _ _)
            intervalIntegrable_const fun t _ => ?_
          have h1 : bumpAt' t₀ R t ^ 2 ≤ (M / R) ^ 2 := by
            have : |bumpAt' t₀ R t| ≤ M / R := by
              simp only [bumpAt', abs_div, abs_of_pos hR]
              exact div_le_div_of_nonneg_right (hM _) hR.le
            exact sq_le_sq' (by linarith [neg_abs_le (bumpAt' t₀ R t)])
              (le_trans (le_abs_self _) this)
          exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
      _ = 4 * d * M ^ 2 / R := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          field_simp
          ring
  rw [plateauQ]
  linarith

/-! ### Full-line tidal vanishing under the averaged condition -/

/-- **SG-05 A: a symmetric tidal matrix whose index forms are non-negative on every interval and
whose trace satisfies the plateau-average condition vanishes identically.**  No pointwise sign
of `tr K` is assumed. -/
theorem tidal_eq_zero_of_index_avg {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hKc : Continuous K)
    (hKs : ∀ t, (K t)ᵀ = K t) (hav : PlateauAverageNonneg fun t => (K t).trace)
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
  set Q : ℝ → ℝ := fun R => plateauQ (fun t => (K t).trace) t₀ R
  -- the wide field `f_R e_i`
  set V : ℝ → ℝ → Fin d → ℝ := fun R t => bumpAt t₀ R t • e i
  set V' : ℝ → ℝ → Fin d → ℝ := fun R t => bumpAt' t₀ R t • e i
  have hfa : ∀ R, 0 < R → bumpAt t₀ R (t₀ - 2 * R) = 0 := fun R hR =>
    bumpAt_eq_zero hR (by rw [show t₀ - 2 * R - t₀ = -(2 * R) by ring, abs_neg,
      abs_of_pos (by linarith)])
  have hfb : ∀ R, 0 < R → bumpAt t₀ R (t₀ + 2 * R) = 0 := fun R hR =>
    bumpAt_eq_zero hR (by rw [show t₀ + 2 * R - t₀ = 2 * R by ring, abs_of_pos (by linarith)])
  -- `I(f_R e_i) ≤ Σ_k I(f_R e_k) ≤ 4dM²/R − Q(R)`
  have hwide : ∀ R, 1 ≤ R → indexForm K (V R) (V' R) (t₀ - 2 * R) (t₀ + 2 * R) ≤
      4 * d * M ^ 2 / R - Q R := by
    intro R hR
    have hR0 : 0 < R := by linarith
    have hnonneg : ∀ k : Fin d, 0 ≤ indexForm K (fun t => bumpAt t₀ R t • e k)
        (fun t => bumpAt' t₀ R t • e k) (t₀ - 2 * R) (t₀ + 2 * R) := fun k =>
      hidx _ _ (by linarith) _ _ (fun t _ => hasVDerivAt_smul_const (hasDerivAt_bumpAt t₀ R t) _)
        (fun t _ => ((continuous_bumpAt' t₀ R).smul continuous_const).continuousAt)
        (by simp [hfa R hR0]) (by simp [hfb R hR0])
    calc indexForm K (V R) (V' R) (t₀ - 2 * R) (t₀ + 2 * R)
        ≤ ∑ k : Fin d, indexForm K (fun t => bumpAt t₀ R t • e k)
            (fun t => bumpAt' t₀ R t • e k) (t₀ - 2 * R) (t₀ + 2 * R) :=
          Finset.single_le_sum (f := fun k => indexForm K (fun t => bumpAt t₀ R t • e k)
            (fun t => bumpAt' t₀ R t • e k) (t₀ - 2 * R) (t₀ + 2 * R))
            (fun k _ => hnonneg k) (Finset.mem_univ i)
      _ ≤ _ := sum_indexForm_wide_le hKc hM t₀ hR0
  -- the narrow test: `∫ φ_δ K_{ji} = 0`
  refine eq_zero_of_bump_integral (hKe j i) fun δ hδ hδ2 => ?_
  set φ : ℝ → ℝ := bumpAt t₀ δ
  set φ' : ℝ → ℝ := bumpAt' t₀ δ
  set B : ℝ := ∫ t in (t₀ - 1)..(t₀ + 1), φ t * K t j i
  set C : ℝ := ∫ t in (t₀ - 1)..(t₀ + 1), indexIntegrand (K t) (φ t • e j) (φ' t • e j)
  have hφ0 : ∀ t, 1 ≤ |t - t₀| → φ t = 0 := fun t ht => bumpAt_eq_zero hδ (by linarith)
  have hφ'0 : ∀ t, 1 ≤ |t - t₀| → φ' t = 0 := fun t ht => bumpAt'_eq_zero hδ (by linarith)
  -- the quadratic inequality
  have hquad : ∀ R, 1 ≤ R → ∀ lam : ℝ,
      0 ≤ 4 * d * M ^ 2 / R - Q R - 2 * lam * B + lam ^ 2 * C := by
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
    have hcV := continuous_indexIntegrand_bump hKc t₀ R (e i)
    have hcB : Continuous fun t => φ t * K t j i := (continuous_bumpAt t₀ δ).mul (hKe j i)
    have hcC : Continuous fun t => indexIntegrand (K t) (φ t • e j) (φ' t • e j) :=
      continuous_indexIntegrand_bump hKc t₀ δ (e j)
    have hexp : indexForm K U U' (t₀ - 2 * R) (t₀ + 2 * R) =
        indexForm K (V R) (V' R) (t₀ - 2 * R) (t₀ + 2 * R) - 2 * lam * B + lam ^ 2 * C := by
      unfold indexForm
      simp_rw [hpt]
      have hA : IntervalIntegrable (fun t => indexIntegrand (K t) (V R t) (V' R t)) volume
          (t₀ - 2 * R) (t₀ + 2 * R) := hcV.intervalIntegrable _ _
      have hB' : IntervalIntegrable (fun t => 2 * lam * -(φ t * K t j i)) volume
          (t₀ - 2 * R) (t₀ + 2 * R) := (continuous_const.mul hcB.neg).intervalIntegrable _ _
      have hC' : IntervalIntegrable
          (fun t => lam ^ 2 * indexIntegrand (K t) (φ t • e j) (φ' t • e j))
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
  set η : ℝ := 3 * B ^ 2 / (4 * c)
  have hneg : -2 * lam * B + lam ^ 2 * C ≤ -η := by
    have hC : C ≤ c := by simp only [c]; linarith [le_abs_self C]
    have hlam2 : lam ^ 2 * C ≤ lam ^ 2 * c := mul_le_mul_of_nonneg_left hC (sq_nonneg _)
    have e1 : -2 * lam * B = -(B ^ 2 / c) := by simp only [lam]; field_simp
    have e2 : lam ^ 2 * c = B ^ 2 / (4 * c) := by simp only [lam]; field_simp; ring
    have e3 : -(B ^ 2 / c) + B ^ 2 / (4 * c) = -η := by simp only [η]; field_simp; ring
    linarith
  have hη : 0 < η := by
    have : 0 < B ^ 2 := by positivity
    positivity
  -- first `ε = η/2`, then `R` beyond `R₀(ε)` and with `4dM²/R < η/2`
  obtain ⟨R₀, hR₀1, hR₀⟩ := hav t₀ (η / 2) (by linarith)
  set R : ℝ := max R₀ (4 * (4 * d * M ^ 2) / η + 1)
  have hR1 : 1 ≤ R := hR₀1.trans (le_max_left _ _)
  have hRpos : 0 < R := by linarith
  have hQ : -(η / 2) ≤ Q R := hR₀ R (le_max_left _ _)
  have hsmall : 4 * d * M ^ 2 / R < η / 2 := by
    have hnum : 0 ≤ 4 * (d : ℝ) * M ^ 2 := by positivity
    rw [div_lt_iff₀ hRpos]
    have : 4 * (4 * d * M ^ 2) / η + 1 ≤ R := le_max_right _ _
    have h2 : 4 * (4 * d * M ^ 2) ≤ (R - 1) * η := by
      rw [← div_le_iff₀ hη]; linarith
    nlinarith
  have := hquad R hR1 lam
  linarith

/-- **SG-04 statement re-derived from the averaged theorem**: pointwise `tr K ≥ 0` — a corollary
of `tidal_eq_zero_of_index_avg` via `plateauAverageNonneg_of_nonneg`.  (SG-06: the SG-04 theorem
`tidal_eq_zero_of_index_nonneg`, same type, is again proved in `MatrixODE/TidalVanish`.) -/
theorem tidal_eq_zero_of_index_nonneg_via_avg {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hKc : Continuous K)
    (hKs : ∀ t, (K t)ᵀ = K t) (htr : ∀ t, 0 ≤ (K t).trace)
    (hidx : ∀ a b : ℝ, a ≤ b → ∀ V V' : ℝ → Fin d → ℝ, (∀ t ∈ Icc a b, HasVDerivAt V (V' t) t) →
      (∀ t ∈ Icc a b, ContinuousAt V' t) → V a = 0 → V b = 0 → 0 ≤ indexForm K V V' a b)
    (t₀ : ℝ) : K t₀ = 0 :=
  tidal_eq_zero_of_index_avg hKc hKs (plateauAverageNonneg_of_nonneg htr) hidx t₀

end SingularityLab.MatrixODE
