import SingularityLab.Scalar.BudgetFocusing

/-!
# SG-01 §2.3: scalar θ/W bridge

On the region `W > 0` put `θ = d W' / W` (`d > 0`; in the geometric reading `d = n - 1` for a
timelike and `d = n - 2` for a null congruence in `n` spacetime dimensions).  From genuine
second-order differentiability we prove the Riccati identity

`θ' + θ² / d = d W'' / W`.

With the frozen focusing convention `θ' = -θ²/d - ‖σ‖² - ℛ` (`ℛ` a Ricci focusing coefficient,
`‖σ‖² ≥ 0` the shear square) this is equivalent to `W'' = -((ℛ + ‖σ‖²)/d) W`.

**Status of the geometric bridge.**  Everything in this file is an identity / implication between
*scalar* equations.  The Raychaudhuri equation enters only as an explicit hypothesis on real
functions `σsq`, `R`; it is *not* derived here from a connection, a geodesic congruence or a
curvature tensor (no such objects exist in this project yet, see `notes/SG_00_ENV.md`).
Status: "scalar identity proved; geometric bridge pending" (SG-02).

The blow-up `θ → -∞` at the first zero of `W` proved here is a statement about scalar functions.
Only after a bridge identifying `W` with the geometric Jacobi/volume amplitude of a congruence, with
the appropriate boundary conditions, may it be read as a caustic or focal point.  Even then it is
**not** geodesic incompleteness: an individual geodesic can be continued through a caustic.
-/

namespace SingularityLab.Scalar

open Set Filter Topology intervalIntegral

/-- The expansion `θ = d W' / W` associated with a Jacobi-type amplitude `W`. -/
noncomputable def expansion (d : ℝ) (W W' : ℝ → ℝ) (t : ℝ) : ℝ := d * W' t / W t

section Bridge

variable {d : ℝ} {W W' W'' : ℝ → ℝ} {t : ℝ}

/-- Genuine derivative of `θ = d W'/W` where `W ≠ 0`: `θ' = d W''/W - θ²/d`. -/
theorem hasDerivAt_expansion (hd : d ≠ 0)
    (hW : HasDerivAt W (W' t) t) (hW' : HasDerivAt W' (W'' t) t) (hWt : W t ≠ 0) :
    HasDerivAt (expansion d W W') (d * W'' t / W t - expansion d W W' t ^ 2 / d) t := by
  have h := (hW'.const_mul d).div hW hWt
  refine h.congr_deriv ?_
  simp only [expansion]
  field_simp

/-- **Riccati identity** `θ' + θ²/d = d W''/W` on the region `W ≠ 0` (in particular `W > 0`). -/
theorem expansion_riccati (hd : d ≠ 0)
    (hW : HasDerivAt W (W' t) t) (hW' : HasDerivAt W' (W'' t) t) (hWt : W t ≠ 0) :
    deriv (expansion d W W') t + expansion d W W' t ^ 2 / d = d * W'' t / W t := by
  rw [(hasDerivAt_expansion hd hW hW' hWt).deriv]
  ring

/-- **Scalar Raychaudhuri ⇔ `W` equation.**  With `θ = d W'/W` and `W t ≠ 0`,
`θ' = -θ²/d - σsq - R` holds at `t` iff `W'' = -((R + σsq)/d) W` at `t`. -/
theorem scalar_raychaudhuri_iff (hd : d ≠ 0)
    (hW : HasDerivAt W (W' t) t) (hW' : HasDerivAt W' (W'' t) t) (hWt : W t ≠ 0)
    (σsq R : ℝ) :
    deriv (expansion d W W') t = -(expansion d W W' t ^ 2 / d) - σsq - R ↔
      W'' t = -((R + σsq) / d) * W t := by
  rw [(hasDerivAt_expansion hd hW hW' hWt).deriv]
  constructor
  · intro h
    have h' : d * W'' t / W t = -σsq - R := by linarith
    rw [div_eq_iff hWt] at h'
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- A focusing coefficient whose negative part is controlled by the budget, `R ≥ -d a`, together
with `σsq ≥ 0`, gives the comparison inequality `W'' ≤ a W` (where `W > 0`, `d > 0`). -/
theorem comparison_of_raychaudhuri {a σsq R : ℝ} (hd : 0 < d) (hWt : 0 < W t)
    (hσ : 0 ≤ σsq) (hR : -(d * a) ≤ R) (hW'' : W'' t = -((R + σsq) / d) * W t) :
    W'' t ≤ a * W t := by
  rw [hW'']
  have hc : -((R + σsq) / d) ≤ a := by
    rw [neg_le, le_div_iff₀ hd]
    linarith
  exact mul_le_mul_of_nonneg_right hc hWt.le

/-- If `W t₀ = 0`, `W > 0` just before `t₀` and `W' t₀ < 0`, then `θ = d W'/W → -∞` as
`t → t₀⁻` (`d > 0`).  Scalar blow-up only (geometric reading pending, see module docstring);
not geodesic incompleteness. -/
theorem expansion_tendsto_atBot {t₀ : ℝ} (hd : 0 < d)
    (hWc : ContinuousAt W t₀) (hW'c : ContinuousAt W' t₀)
    (hzero : W t₀ = 0) (hneg : W' t₀ < 0) (hposl : ∀ᶠ s in 𝓝[<] t₀, 0 < W s) :
    Tendsto (expansion d W W') (𝓝[<] t₀) atBot := by
  have hnum : Tendsto (fun s => d * W' s) (𝓝[<] t₀) (𝓝 (d * W' t₀)) :=
    ((hW'c.const_mul d).tendsto).mono_left nhdsWithin_le_nhds
  have hden : Tendsto W (𝓝[<] t₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hposl⟩
    rw [← hzero]
    exact hWc.tendsto.mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun s => (W s)⁻¹) (𝓝[<] t₀) atTop := tendsto_inv_nhdsGT_zero.comp hden
  have hC : d * W' t₀ < 0 := mul_neg_of_pos_of_neg hd hneg
  have := hnum.neg_mul_atTop hC hinv
  refine this.congr fun s => ?_
  simp only [expansion, div_eq_mul_inv]

end Bridge

section Focusing

variable {d T κ : ℝ} {W W' W'' a σsq R : ℝ → ℝ}

/-- **Budget focusing in scalar-Raychaudhuri form.**  Suppose along `[0,T]`, wherever `W > 0`,
the expansion `θ = d W'/W` obeys the scalar Raychaudhuri equation
`θ' = -θ²/d - σsq - R` with `σsq ≥ 0` and `R ≥ -d a`, where `a ≥ 0` is continuous on `[0,T]`;
suppose `W 0 = 1`, `θ 0 = -d κ`, and the budget `∫₀ᵀ a < κ`, `1 ≤ (κ - ∫₀ᵀ a) T`.
Then `W` vanishes somewhere in `(0,T]`.

The Raychaudhuri equation is a hypothesis on scalar functions here (geometric bridge pending). -/
theorem scalar_raychaudhuri_budget_focusing (hd : 0 < d)
    (hW : ∀ t, HasDerivAt W (W' t) t) (hW' : ∀ t, HasDerivAt W' (W'' t) t)
    (hW''c : Continuous W'')
    (ha_cont : ContinuousOn a (Icc 0 T)) (ha_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ a t)
    (hW0 : W 0 = 1) (hθ0 : expansion d W W' 0 = -(d * κ))
    (hray : ∀ t ∈ Icc 0 T, 0 < W t →
      deriv (expansion d W W') t = -(expansion d W W' t ^ 2 / d) - σsq t - R t)
    (hσ : ∀ t ∈ Icc 0 T, 0 ≤ σsq t) (hR : ∀ t ∈ Icc 0 T, -(d * a t) ≤ R t)
    (hbudget : ∫ t in (0)..T, a t < κ) (hlen : 1 ≤ (κ - ∫ t in (0)..T, a t) * T) :
    ∃ t ∈ Ioc 0 T, W t = 0 := by
  have hW'0 : W' 0 = -κ := by
    simp only [expansion, hW0, div_one] at hθ0
    have := mul_left_cancel₀ hd.ne' (hθ0.trans (neg_mul_eq_mul_neg d κ))
    exact this
  refine budget_focusing hW hW' hW''c ha_cont ha_nonneg hW0 hW'0 (fun t ht hWt => ?_) hbudget hlen
  have hWeq := (scalar_raychaudhuri_iff hd.ne' (hW t) (hW' t) hWt.ne' (σsq t) (R t)).1
    (hray t ht hWt)
  exact comparison_of_raychaudhuri hd hWt (hσ t ht) (hR t ht) hWeq

/-- **θ blow-up form.**  Under the budget hypotheses there is a first zero `t₀ ∈ (0,T]` of `W`,
with `W > 0` on `[0,t₀)`, at which the expansion diverges: `θ → -∞` as `t → t₀⁻`.
This is a scalar statement; its reading as a caustic / focal point of a congruence requires the
pending geometric bridge (SG-02).  It does not assert that any geodesic is inextendible or
incomplete. -/
theorem budget_focusing_theta_blowup (hd : 0 < d)
    (hW : ∀ t, HasDerivAt W (W' t) t) (hW' : ∀ t, HasDerivAt W' (W'' t) t)
    (hW''c : Continuous W'')
    (ha_cont : ContinuousOn a (Icc 0 T)) (ha_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ a t)
    (hW0 : W 0 = 1) (hW'0 : W' 0 = -κ)
    (hcmp : ∀ t ∈ Icc 0 T, 0 < W t → W'' t ≤ a t * W t)
    (hbudget : ∫ t in (0)..T, a t < κ) (hlen : 1 ≤ (κ - ∫ t in (0)..T, a t) * T) :
    ∃ t₀ ∈ Ioc 0 T, W t₀ = 0 ∧ (∀ s ∈ Ico 0 t₀, 0 < W s) ∧
      Tendsto (expansion d W W') (𝓝[<] t₀) atBot := by
  obtain ⟨t₀, ht₀, hWt₀, hpos, hW't₀⟩ :=
    budget_focusing_first_zero hW hW' hW''c ha_cont ha_nonneg hW0 hW'0 hcmp hbudget hlen
  refine ⟨t₀, ht₀, hWt₀, hpos, ?_⟩
  have hgap : 0 < κ - ∫ s in (0)..T, a s := by linarith
  have hposl : ∀ᶠ s in 𝓝[<] t₀, 0 < W s := by
    filter_upwards [Ioo_mem_nhdsLT ht₀.1] with s hs
    exact hpos s ⟨hs.1.le, hs.2⟩
  exact expansion_tendsto_atBot hd (hW t₀).continuousAt (hW' t₀).continuousAt hWt₀
    (by linarith) hposl

end Focusing

end SingularityLab.Scalar
