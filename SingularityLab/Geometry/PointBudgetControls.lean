import SingularityLab.Geometry.PlaneWaveControls
import SingularityLab.Geometry.PointSourceBudgetAlong
import SingularityLab.MatrixODE.PlateauBudgetControls

set_option maxSynthPendingDepth 2

/-!
# SG-09 D: an actual point-source control on the plane wave `q ≡ 2`, and a `K = 0` negative control

## The plane-wave control

On the implemented plane wave `S₂ = spacetime (fun _ => 2)`, along the maximal future null axis
line `γN(s) = (s,0,0,0)` with the **constant** fields `k = ∂_u`, `l = ∂_v`, screen
`e₀ = ∂_x`, `e₁ = ∂_y`:

* `nullFrame_pw`: a parallel null frame on all of `ℝ` (the axis has `Γ = 0`, so constant fields
  are parallel).
* `sinJ j s = sin s • e_j` is a genuine Jacobi family (`isJacobi_sin`): both `D_t D_t J` and
  `R(J,γ')γ'` are computed from the actual `Γ`, the actual `R` and the constant `q ≡ 2`.
* `jacobiMatA_sin`/`jacobiMatP_sin`: the actual point-source tensor is `A(t) = sin t • I`,
  `P(t) = cos t • I`, so `J_j(0) = 0` and `D J_j(0) = e_j` really hold.
* `theta_sin`: `θ(t) = 2 cos t / sin t`.  At `t₁ = 3π/4`, `sin t₁ > 0 > cos t₁`, hence
  `det A(t₁) ≠ 0` and `θ(t₁) < 0`.
* `indexCost_ricA_gamN_le`: `J₂(Ric(γ',γ'),t₁,R) ≤ 2E(0,1)/R − 2R` from the exact energy scaling
  and the half-window lower bound `Q⁺₂ ≥ 2R`; at `R = E(0,1)+3` this is `< 0 < −θ(t₁)`.  **It does
  not pass through the SG-06 half-line ⇒ budget shortcut**, so the control exercises the new finite
  path.
* `exists_conjugate_qTwo`: SG-09 A then gives a real conjugate point `0 < b ≤ t₁ + 2R` of the
  vertex.  `gamN_remains_null`/`not_causalGeneric_qTwo`: `γN` stays a complete future null
  geodesic and the plane wave is *not* causally generic, so a conjugate point on this one geodesic
  proves nothing about causal completeness and closes neither layer 2b nor layer 3.

## The negative control

`zeroK ≡ 0`, `linA t = t • I`, `constP ≡ I`: a real point-source matrix system `A' = P`,
`P' = −K A` with `A(0) = 0`, `P(0) = I`.  For every `a > 0` the tensor is invertible, the expansion
is positive (`θ(a) = 2/a`), and no finite budget holds (the index cost is `2E ≥ 0` against a
negative right-hand side).  This is a Lean conclusion, not a compile failure.
-/

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE

namespace PlaneWave

open Minkowski (E4 ev)

/-- The profile `q ≡ 2`. -/
noncomputable def qTwo : ℝ → ℝ := fun _ => 2

@[simp] theorem qTwo_apply (t : ℝ) : qTwo t = 2 := rfl

theorem contDiff_qTwo : ContDiff ℝ (⊤ : ℕ∞) qTwo := contDiff_const

/-- The plane wave with `q ≡ 2`. -/
noncomputable abbrev pw : LorentzSpacetime E4 E4 := spacetime qTwo contDiff_qTwo

/-- The screen frame `(∂_x, ∂_y)`. -/
def scr : Fin 2 → E4 := ![ev 2, ev 3]

/-- The constant screen fields. -/
def nE (j : Fin 2) : ℝ → E4 := fun _ => scr j

/-- The constant `∂_v` field. -/
def nL : ℝ → E4 := fun _ => ev 1

/-! ### On `E4` every preferred chart is the identity -/

/-- The preferred-chart representative is the field itself (all preferred charts on `E4` are
`refl`). -/
theorem rep_pw {V : ℝ → E4} (t s : ℝ) : rep (chartAt E4 (gamN t)) gamN V s = V s := by
  simp only [rep, chartAt_eq]
  rw [trD_self (e := OpenPartialHomeomorph.refl E4) (x := gamN s) (by simp)]
  rfl

theorem rep_pw_fun {V : ℝ → E4} (t : ℝ) :
    rep (chartAt E4 (gamN t)) gamN V = V :=
  funext fun s => rep_pw t s

theorem curve_pw (t : ℝ) : (fun s => chartAt E4 (gamN t) (gamN s)) = gamN :=
  funext fun s => chartAt_apply (gamN t) (gamN s)

/-- Differentiability transfers to the preferred-chart representative. -/
theorem differentiableAt_rep_pw {V : ℝ → E4} {t : ℝ} (hV : DifferentiableAt ℝ V t) :
    DifferentiableAt ℝ (rep (chartAt E4 (gamN t)) gamN V) t :=
  hV.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => rep_pw t s)

/-- **The covariant derivative in the trivial chart.** -/
theorem covDA_pw (V : ℝ → E4) (t : ℝ) :
    pw.covDA gamN V t =
      deriv V t + (metric qTwo contDiff_qTwo).Γ (gamN t) (deriv gamN t) (V t) := by
  simp only [LorentzSpacetime.covDA, LorentzMetric.covD, pw, spacetime_met]
  rw [rep_pw_fun, curve_pw, chartAt_apply]

/-! ### The axis is flat: constant fields are parallel -/

/-- On the axis the connection vanishes, so a constant field has zero covariant derivative. -/
theorem covDA_const_axis (w : E4) (t : ℝ) : pw.covDA gamN (fun _ => w) t = 0 := by
  rw [covDA_pw, deriv_const, zero_add, Γ_axis contDiff_qTwo (gamN_two t) (gamN_three t)]
  simp

theorem parallel_const_axis (w : E4) : pw.IsParallelAlong gamN (fun _ => w) univ := by
  intro t _
  exact ⟨differentiableAt_rep_pw (differentiableAt_const w), covDA_const_axis w t⟩

/-! ### The constant null frame -/

theorem gA_eq_axis (V W : ℝ → E4) (t : ℝ) :
    pw.gA gamN V W t = g qTwo (gamN t) (V t) (W t) := gA_eq contDiff_qTwo gamN V W t

theorem nullFrame_pw : pw.IsNullFrameAlong gamN nL nE univ where
  geod := (isMaximal_gamN contDiff_qTwo).1
  parallel_l := parallel_const_axis (ev 1)
  parallel := fun j => parallel_const_axis (scr j)
  null := fun t _ => by
    rw [gA_eq_axis, vel_gamN, g_axis (gamN_two t) (gamN_three t)]
    simp [vN]
  null_l := fun t _ => by
    rw [gA_eq_axis, g_axis (gamN_two t) (gamN_three t)]
    simp [nL, ev]
  cross := fun t _ => by
    rw [gA_eq_axis, vel_gamN, g_axis (gamN_two t) (gamN_three t)]
    simp [vN, nL, ev]
  perp_k := fun t _ i => by
    rw [gA_eq_axis, vel_gamN, g_axis (gamN_two t) (gamN_three t)]
    fin_cases i <;> simp [vN, nE, scr, ev]
  perp_l := fun t _ i => by
    rw [gA_eq_axis, g_axis (gamN_two t) (gamN_three t)]
    fin_cases i <;> simp [nL, nE, scr, ev]
  orthonormal := fun t _ i j => by
    rw [gA_eq_axis, g_axis (gamN_two t) (gamN_three t)]
    fin_cases i <;> fin_cases j <;> simp [nE, scr, ev]

/-! ### The real Jacobi family `J_j(s) = sin s • e_j` -/

/-- `J_j(s) = sin s • e_j`. -/
noncomputable def sinJ (j : Fin 2) : ℝ → E4 := fun s => Real.sin s • scr j

theorem deriv_sinJ (j : Fin 2) (t : ℝ) : deriv (sinJ j) t = Real.cos t • scr j :=
  ((Real.hasDerivAt_sin t).smul_const (scr j)).deriv

theorem deriv_cosJ (j : Fin 2) (t : ℝ) :
    deriv (fun s => Real.cos s • scr j) t = -(Real.sin t) • scr j :=
  ((Real.hasDerivAt_cos t).smul_const (scr j)).deriv

theorem covDA_sinJ (j : Fin 2) (t : ℝ) : pw.covDA gamN (sinJ j) t = Real.cos t • scr j := by
  rw [covDA_pw, deriv_sinJ, Γ_axis contDiff_qTwo (gamN_two t) (gamN_three t)]
  simp

theorem covDA_cosJ (j : Fin 2) (t : ℝ) :
    pw.covDA gamN (fun s => Real.cos s • scr j) t = -(Real.sin t) • scr j := by
  rw [covDA_pw, deriv_cosJ, Γ_axis contDiff_qTwo (gamN_two t) (gamN_three t)]
  simp

/-- **The actual curvature term**: `R(J_j, γ')γ' = sin t • e_j` for `q ≡ 2`. -/
theorem riem_sinJ (j : Fin 2) (t : ℝ) :
    pw.riemA gamN (sinJ j) (vel gamN) (vel gamN) t = Real.sin t • scr j := by
  simp only [LorentzSpacetime.riemA, pw, spacetime_met, chartAt_apply, vel_gamN,
    riem_eq contDiff_qTwo]
  fin_cases j
  · ext k
    fin_cases k <;> simp [Rf, sinJ, scr, vN, gamN, ev, qTwo_apply]
  · ext k
    fin_cases k <;> simp [Rf, sinJ, scr, vN, gamN, ev, qTwo_apply]

/-- **`J_j` is a genuine Jacobi field** with the actual curvature of `q ≡ 2`. -/
theorem isJacobi_sin (j : Fin 2) : pw.IsJacobiAlong gamN (sinJ j) univ := by
  intro t _
  have hcov : pw.covDA gamN (sinJ j) = fun s => Real.cos s • scr j :=
    funext fun s => covDA_sinJ j s
  have hdiff : DifferentiableAt ℝ (sinJ j) t :=
    (Real.hasDerivAt_sin t).differentiableAt.smul_const (scr j)
  have hdiff2 : DifferentiableAt ℝ (fun s => Real.cos s • scr j) t :=
    (Real.hasDerivAt_cos t).differentiableAt.smul_const (scr j)
  refine ⟨differentiableAt_rep_pw hdiff,
    hcov ▸ differentiableAt_rep_pw hdiff2, ?_⟩
  rw [hcov, covDA_cosJ, riem_sinJ]
  simp

/-- **Point-source initial data**: `J_j(0) = 0` and `D J_j(0) = e_j`. -/
theorem sinJ_zero (j : Fin 2) : sinJ j 0 = 0 := by
  simp [sinJ]

theorem covDA_sinJ_zero (j : Fin 2) : pw.covDA gamN (sinJ j) 0 = nE j 0 := by
  rw [covDA_sinJ]
  simp [nE]

/-! ### The actual point-source tensor `A = sin t • I`, `P = cos t • I` -/

theorem jacobiMatA_sin (t : ℝ) : pw.jacobiMatA gamN nE sinJ t = Real.sin t • 1 := by
  ext i j
  rw [LorentzSpacetime.jacobiMatA, gA_eq_axis]
  fin_cases i <;> fin_cases j <;>
    simp [sinJ, nE, scr, ev, g_axis (gamN_two t) (gamN_three t), Matrix.smul_apply]

theorem jacobiMatP_sin (t : ℝ) : pw.jacobiMatA' gamN nE sinJ t = Real.cos t • 1 := by
  ext i j
  rw [LorentzSpacetime.jacobiMatA', gA_eq_axis, covDA_sinJ]
  fin_cases i <;> fin_cases j <;>
    simp [nE, scr, ev, g_axis (gamN_two t) (gamN_three t), Matrix.smul_apply]

/-- The inverse of `c • I` for `c ≠ 0`. -/
theorem smul_one_mul_smul_one {c d : ℝ} :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (d • 1) = (c * d) • 1 := by
  rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]

theorem inv_smul_one {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = c⁻¹ • 1 := by
  refine Matrix.inv_eq_left_inv (B := c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ?_
  rw [smul_one_mul_smul_one, inv_mul_cancel₀ hc, one_smul]

/-- **The actual expansion** `θ(t) = 2 cos t / sin t`. -/
theorem theta_sin {t : ℝ} (ht : Real.sin t ≠ 0) :
    theta (pw.jacobiMatA gamN nE sinJ t) (pw.jacobiMatA' gamN nE sinJ t) =
      2 * (Real.cos t / Real.sin t) := by
  rw [jacobiMatA_sin, jacobiMatP_sin, theta, expTensor, inv_smul_one ht]
  rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin]
  push_cast
  rw [div_eq_mul_inv]
  ring

/-- The chosen window start `t₁ = 3π/4` lies in `(π/2, π)`. -/
theorem t₁_gt : Real.pi / 2 < 3 * Real.pi / 4 := by linarith [Real.pi_pos]
theorem t₁_lt : 3 * Real.pi / 4 < Real.pi := by linarith [Real.pi_pos]

theorem sin_t₁_pos : 0 < Real.sin (3 * Real.pi / 4) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) t₁_lt

theorem cos_t₁_neg : Real.cos (3 * Real.pi / 4) < 0 :=
  Real.cos_neg_of_pi_div_two_lt_of_lt t₁_gt (by linarith [Real.pi_pos])

theorem det_sin_at : (pw.jacobiMatA gamN nE sinJ (3 * Real.pi / 4)).det ≠ 0 := by
  rw [jacobiMatA_sin, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  exact pow_ne_zero 2 (ne_of_gt sin_t₁_pos)

theorem theta_sin_neg : theta (pw.jacobiMatA gamN nE sinJ (3 * Real.pi / 4))
    (pw.jacobiMatA' gamN nE sinJ (3 * Real.pi / 4)) < 0 := by
  have hs := sin_t₁_pos
  have hc := cos_t₁_neg
  rw [theta_sin (ne_of_gt hs)]
  have : Real.cos (3 * Real.pi / 4) / Real.sin (3 * Real.pi / 4) < 0 :=
    div_neg_of_neg_of_pos hc hs
  linarith

/-! ### The finite budget from the actual curvature -/

/-- The actual curvature integrand along `γN` is the constant `2`. -/
theorem ricA_gamN_two (t : ℝ) : pw.ricA gamN t = 2 := by
  rw [ricA_gamN contDiff_qTwo, qTwo_apply]

/-- **The finite index cost bound**: `J₂(Ric,t₁,R) ≤ 2E(0,1)/R − 2R`. -/
theorem indexCost_ricA_gamN_le {t₁ R : ℝ} (hR : 0 < R) :
    indexCost 2 (pw.ricA gamN) t₁ R ≤ 2 * plateauEnergy 0 1 / R - 2 * R := by
  have hcongr : indexCost 2 (pw.ricA gamN) t₁ R = indexCost 2 (fun _ => (2 : ℝ)) t₁ R :=
    indexCost_congr hR.le fun t _ => ricA_gamN_two t
  have hQ : halfQ (fun _ => (2 : ℝ)) t₁ R = 2 * ∫ t in t₁..(t₁ + 2 * R), bumpAt t₁ R t ^ 2 := by
    unfold halfQ
    rw [intervalIntegral.integral_mul_const]
    ring
  have hle := le_integral_bumpAt_sq (a := t₁) hR
  rw [hcongr, indexCost, plateauEnergy_eq t₁ hR, hQ]
  have hshape : (2 : ℝ) * plateauEnergy 0 1 / R = 2 * (plateauEnergy 0 1 / R) := by ring
  rw [hshape]
  linarith

/-- The chosen window width. -/
noncomputable def cR : ℝ := plateauEnergy 0 1 + 3

theorem cR_pos : 0 < cR := by
  have := plateauEnergy_nonneg 0 (R := 1) (by norm_num)
  unfold cR; linarith

/-- **The finite budget holds at `t₁ = 3π/4` with width `cR`** — through the actual finite path. -/
theorem indexCost_lt_neg_theta :
    indexCost 2 (pw.ricA gamN) (3 * Real.pi / 4) cR <
      -theta (pw.jacobiMatA gamN nE sinJ (3 * Real.pi / 4))
        (pw.jacobiMatA' gamN nE sinJ (3 * Real.pi / 4)) := by
  have hle := indexCost_ricA_gamN_le (t₁ := 3 * Real.pi / 4) cR_pos
  have hE := plateauEnergy_nonneg 0 (R := 1) (by norm_num)
  have h1 : 2 * plateauEnergy 0 1 / cR < 2 := by
    rw [div_lt_iff₀ cR_pos]
    unfold cR
    nlinarith
  have h2 : 6 ≤ 2 * cR := by unfold cR; linarith
  have hneg : 0 < -(theta (pw.jacobiMatA gamN nE sinJ (3 * Real.pi / 4))
      (pw.jacobiMatA' gamN nE sinJ (3 * Real.pi / 4))) := by
    have := theta_sin_neg; linarith
  linarith

/-- **The finite budget holds** (the predicate itself, with its explicit width `cR`). -/
theorem has_pointBudget : PlateauFocusingBudget 2 (pw.ricA gamN) (3 * Real.pi / 4)
    (theta (pw.jacobiMatA gamN nE sinJ (3 * Real.pi / 4))
      (pw.jacobiMatA' gamN nE sinJ (3 * Real.pi / 4))) :=
  ⟨cR, cR_pos, indexCost_lt_neg_theta⟩

/-- **SG-09 D: the actual `q ≡ 2` point-source control.**  Along the genuine maximal future null
geodesic `γN` the real Jacobi family `J_j = sin • e_j` has a conjugate point of the vertex inside
the window of SG-09 A supplied by the actual budget above. -/
theorem exists_conjugate_qTwo :
    ∃ b, 3 * Real.pi / 4 < b ∧ b ≤ 3 * Real.pi / 4 + 2 * cR ∧
      pw.IsConjugateAlong gamN univ 0 b :=
  LorentzSpacetime.conjugate_of_finiteWindow_null_along (S := pw)
    (I := univ) (t₁ := 3 * Real.pi / 4) (R := cR) nullFrame_pw (fun j => isJacobi_sin j)
    (mem_univ 0) (by linarith [Real.pi_pos]) cR_pos (subset_univ _)
    (fun j => sinJ_zero j) (fun j => covDA_sinJ_zero j) det_sin_at indexCost_lt_neg_theta

/-- `γN` remains a genuine maximal future null geodesic. -/
theorem gamN_remains_null : pw.IsMaximalSpacetimeGeodesic gamN univ ∧
    ∀ t, pw.CCone (gamN t) (vel gamN t) :=
  ⟨isMaximal_gamN contDiff_qTwo, fun t => (gamN_null contDiff_qTwo t).1⟩

/-- The control space-time is **not** causally generic, so a conjugate point on this geodesic
settles nothing about causal completeness, layer 2b or layer 3. -/
theorem not_causalGeneric_qTwo : ¬ pw.CausalGeneric := not_causalGeneric contDiff_qTwo

end PlaneWave

/-! ### The `K = 0` point-source matrix negative control -/

namespace PointBudgetZero

open MatrixODE

/-- The vanishing tidal matrix. -/
noncomputable def zeroK : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 0

/-- `A(t) = t • I`. -/
noncomputable def linA : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => t • 1

/-- `P(t) = I`. -/
noncomputable def constP : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1

/-- `A' = P`. -/
theorem hasMDerivAt_linA (t : ℝ) : HasMDerivAt linA (constP t) t := by
  intro i j
  have h : HasDerivAt (fun s : ℝ => s • ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j))
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j) t := by
    simpa using (hasDerivAt_id t).smul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
  simpa only [linA, constP, Matrix.smul_apply, smul_eq_mul] using h

/-- `P' = −K A` with `K = 0`. -/
theorem hasMDerivAt_constP (t : ℝ) : HasMDerivAt constP (-(zeroK t * linA t)) t := by
  intro i j
  have hz : (-(zeroK t * linA t)) i j = 0 := by simp [zeroK]
  rw [hz]
  simpa only [constP] using hasDerivAt_const (x := t) ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)

theorem linA_zero : linA 0 = 0 := by simp [linA]

theorem constP_zero : constP 0 = 1 := rfl

theorem zeroK_symm (t : ℝ) : (zeroK t)ᵀ = zeroK t := by simp [zeroK]

theorem contDiff_zeroK (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) fun t => zeroK t i j := contDiff_const

/-- `det A(a) = a² > 0` for `a > 0`. -/
theorem det_linA {a : ℝ} (ha : 0 < a) : (linA a).det ≠ 0 := by
  rw [linA, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  exact pow_ne_zero 2 (ne_of_gt ha)

/-- **The point-source expansion is positive**: `θ(a) = 2/a > 0` for `a > 0`. -/
theorem theta_linA {a : ℝ} (ha : 0 < a) : theta (linA a) (constP a) = 2 / a := by
  have hne : a ≠ 0 := ne_of_gt ha
  have hinv : (linA a)⁻¹ = a⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [linA]; exact PlaneWave.inv_smul_one hne
  rw [theta, expTensor, constP, hinv, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin]
  push_cast
  rw [div_eq_mul_inv]
  ring

/-- **No finite budget**: for `K = 0` the index cost is `2E ≥ 0` while the threshold `−2/a` is
negative, so the budget fails for every `a > 0`. -/
theorem not_plateauFocusingBudget_zeroK {a : ℝ} (ha : 0 < a) :
    ¬ PlateauFocusingBudget 2 (fun _ => (0 : ℝ)) a (2 / a) := by
  rintro ⟨R, hR, hlt⟩
  have hE : 0 ≤ plateauEnergy a R := plateauEnergy_nonneg a (le_of_lt hR)
  have hzero : halfQ (fun _ => (0 : ℝ)) a R = 0 := by simp [halfQ]
  have hnonneg : 0 ≤ indexCost 2 (fun _ => (0 : ℝ)) a R := by
    rw [indexCost, hzero]; nlinarith
  have hneg : -(2 / a) < 0 := by
    have h2 : 0 < 2 / a := by positivity
    linarith
  linarith

end PointBudgetZero

end SingularityLab.Geometry
