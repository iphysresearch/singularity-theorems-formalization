import SingularityLab.Geometry.Raychaudhuri
import SingularityLab.Geometry.FrameExist

/-!
# SG-02 F: Minkowski control example — a caustic is not an incompleteness

Real 4-dimensional Minkowski space `(ℝ⁴, η = diag(−1,1,1,1))` as a `LorentzMetric` on `U = ℝ⁴`
(signature proved).  Its constructed Levi-Civita connection and curvature vanish
(`minkowski_Γ`, `minkowski_riem`).

**Timelike** (`d = 3`): the unit timelike line `γ(t) = t e₀`, the constant parallel frame
`e_i = e_{i+1}`, and the Jacobi fields `J₀ = (1−t) e₁`, `J₁ = e₂`, `J₂ = e₃`, each produced by an
explicit geodesic variation (`variation_timelike`).  Then `A(t) = diag(1−t,1,1)`, `A(0) = I`,
zero initial Wronskian, `det A = 1 − t`, first degeneration at `t = 1`; for `t < 1`:
`W³ = 1 − t`, `θ = −1/(1−t)`, and `W` admits **no `C¹` extension across `t = 1`**
(`no_C1_extension_timelike`), while `γ` is a geodesic on all of `ℝ` (`geodesic_timeline`).

**Null** (`d = 2`): `γ(t) = t (e₀ + e₁)`, `l = (e₀ − e₁)/2`, screen `(e₂, e₃)`, `A = diag(1−t,1)`,
`W² = 1 − t`, the same conclusions.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry.Minkowski

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE LorentzMetric

/-- Model space `ℝ⁴`. -/
abbrev E4 := Fin 4 → ℝ

/-- Signature vector `(−1, 1, 1, 1)`. -/
def sgn : Fin 4 → ℝ := ![-1, 1, 1, 1]

/-- The Minkowski form `η(u,v) = Σ_a sgn_a u_a v_a`. -/
noncomputable def eta : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  ∑ a, sgn a • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.proj a)
    (ContinuousLinearMap.proj a)

theorem eta_apply (u v : E4) :
    eta u v = -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp [eta, sgn, Fin.sum_univ_four]

theorem eta_isLorentzian : IsLorentzian eta := by
  refine ⟨fun u v => by rw [eta_apply, eta_apply]; ring, Pi.single 0 1, ?_, ?_⟩
  · rw [eta_apply]; simp
  · intro w hw hw0
    rw [eta_apply] at hw ⊢
    simp at hw
    have h0 : w 0 = 0 := by linarith
    have : w 1 ≠ 0 ∨ w 2 ≠ 0 ∨ w 3 ≠ 0 := by
      by_contra h
      push Not at h
      apply hw0
      ext i
      fin_cases i <;> simp [h0, h.1, h.2.1, h.2.2]
    rw [h0]
    rcases this with h | h | h
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg (w 2), sq_nonneg (w 3)]
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg (w 1), sq_nonneg (w 3)]
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]

/-- **Minkowski space** as a (global-chart) Lorentz metric. -/
noncomputable def minkowski : LorentzMetric E4 where
  U := univ
  isOpen_U := isOpen_univ
  g := fun _ => eta
  smooth := contDiffOn_const
  lorentz := fun _ _ => eta_isLorentzian

theorem minkowski_Γ (x : E4) : minkowski.Γ x = 0 := by
  simp [LorentzMetric.Γ, minkowski]

theorem minkowski_Γ_fun : minkowski.Γ = fun _ => 0 := funext minkowski_Γ

theorem minkowski_riem (x u v w : E4) : minkowski.riem x u v w = 0 := by
  simp [LorentzMetric.riem, minkowski_Γ_fun]

theorem minkowski_ricci (x v w : E4) : minkowski.ricci x v w = 0 := by
  have : minkowski.riemOp x v w = 0 := by ext u; simp [minkowski_riem]
  simp [LorentzMetric.ricci, this]

theorem minkowski_g (x : E4) : minkowski.g x = eta := rfl

theorem minkowski_covD (γ V : ℝ → E4) (t : ℝ) : minkowski.covD γ V t = deriv V t := by
  simp [LorentzMetric.covD, minkowski_Γ]

theorem finrank_E4 : Module.finrank ℝ E4 = 4 := by simp

/-- Unit basis vectors. -/
def ev (a : Fin 4) : E4 := Pi.single a 1

theorem eta_ev (a b : Fin 4) : eta (ev a) (ev b) = if a = b then sgn a else 0 := by
  fin_cases a <;> fin_cases b <;> simp [eta_apply, ev, sgn]

/-! ### Timelike control, `d = 3` -/

/-- The unit timelike straight line `γ(t) = t e₀`. -/
noncomputable def timeline (t : ℝ) : E4 := t • ev 0

theorem hasDerivAt_timeline (t : ℝ) : HasDerivAt timeline (ev 0) t := by
  show HasDerivAt (fun t : ℝ => t • ev 0) (ev 0) t
  simpa using (hasDerivAt_id t).smul_const (ev 0)

theorem deriv_timeline : deriv timeline = fun _ => ev 0 :=
  funext fun t => (hasDerivAt_timeline t).deriv

/-- **The background line is a geodesic for every affine parameter** (through `t = 1` too). -/
theorem geodesic_timeline : minkowski.IsGeodesic timeline univ := by
  refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty, fun _ _ => mem_univ _, fun t _ => ?_,
    fun t _ => ?_⟩
  · rw [deriv_timeline]
    exact hasDerivAt_timeline t
  · rw [deriv_timeline, minkowski_Γ]
    simpa using hasDerivAt_const t (ev 0)

/-- The geodesic is maximal: its parameter interval is already all of `ℝ` (so maximality is
immediate here; the content is `geodesic_timeline`: the geodesic equation holds for every affine
parameter, in particular across the caustic at `t = 1`). -/
theorem maximal_timeline : minkowski.IsMaximalGeodesic timeline univ :=
  ⟨geodesic_timeline, fun _ _ _ _ _ => subset_univ _⟩

/-- Constant parallel frame `e_i = e_{i+1}`. -/
def frameT (i : Fin 3) (_ : ℝ) : E4 := ev i.succ

/-- Coefficients `c₀ = 1 − t`, `c₁ = c₂ = 1`. -/
def coefT (j : Fin 3) (t : ℝ) : ℝ := if j = 0 then 1 - t else 1

def coefT' (j : Fin 3) : ℝ := if j = 0 then -1 else 0

theorem hasDerivAt_coefT (j : Fin 3) (t : ℝ) : HasDerivAt (coefT j) (coefT' j) t := by
  by_cases h : j = 0
  · have e1 : coefT j = fun t => 1 - t := funext fun t => by simp [coefT, h]
    rw [e1, show coefT' j = -1 by simp [coefT', h]]
    simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
  · have e1 : coefT j = fun _ => 1 := funext fun t => by simp [coefT, h]
    rw [e1, show coefT' j = 0 by simp [coefT', h]]
    exact hasDerivAt_const t (1 : ℝ)

/-- The Jacobi fields `J₀ = (1−t) e₁`, `J₁ = e₂`, `J₂ = e₃`. -/
noncomputable def jacT (j : Fin 3) (t : ℝ) : E4 := coefT j t • ev j.succ

theorem frameT_isTimelikeFrame : minkowski.IsTimelikeFrame timeline frameT univ := by
  refine ⟨fun _ _ => mem_univ _, geodesic_timeline.hasDerivAt, geodesic_timeline.hasDerivAt_deriv,
    fun i t _ => ?_, fun t _ => ?_, fun t _ i => ?_, fun t _ i j => ?_⟩
  · rw [minkowski_Γ]
    show HasDerivAt (fun _ => ev i.succ) _ t
    simpa using hasDerivAt_const t (ev i.succ)
  · rw [deriv_timeline, minkowski_g, eta_ev]; simp [sgn]
  · rw [deriv_timeline, minkowski_g, frameT, eta_ev]; simp [(Fin.succ_ne_zero i).symm]
  · rw [minkowski_g, frameT, frameT, eta_ev]
    by_cases h : i = j
    · subst h; fin_cases i <;> simp [sgn]
    · simp [h, Fin.succ_inj]

theorem hasDerivAt_jacT (j : Fin 3) (t : ℝ) :
    HasDerivAt (jacT j) (coefT' j • ev j.succ) t :=
  (hasDerivAt_coefT j t).smul_const _

theorem covD_jacT (j : Fin 3) : minkowski.covD timeline (jacT j) = fun _ => coefT' j • ev j.succ := by
  funext t
  rw [minkowski_covD, (hasDerivAt_jacT j t).deriv]

theorem jacT_isJacobi (j : Fin 3) : minkowski.IsJacobiField timeline (jacT j) univ := by
  intro t _
  refine ⟨(hasDerivAt_jacT j t).differentiableAt, ?_, ?_⟩
  · rw [covD_jacT]; exact differentiableAt_const _
  · rw [covD_jacT, minkowski_covD, minkowski_riem]; simp

/-- **The Jacobi fields come from genuine geodesic variations** `F(s,t) = t e₀ + s J_j(t)`. -/
theorem variation_timelike (j : Fin 3) :
    minkowski.IsGeodesicVariation (fun p : ℝ × ℝ => p.2 • ev 0 + p.1 • jacT j p.2) univ ∧
    (∀ t, (fun p : ℝ × ℝ => p.2 • ev 0 + p.1 • jacT j p.2) (0, t) = timeline t) ∧
    ∀ t, deriv (fun s => (fun p : ℝ × ℝ => p.2 • ev 0 + p.1 • jacT j p.2) (s, t)) 0 =
      jacT j t := by
  have hslice : ∀ s τ, HasDerivAt (fun τ' => τ' • ev 0 + s • jacT j τ')
      (ev 0 + s • (coefT' j • ev j.succ)) τ := fun s τ => by
    have h1 : HasDerivAt (fun τ' : ℝ => τ' • ev 0) (ev 0) τ := hasDerivAt_timeline τ
    exact h1.add ((hasDerivAt_jacT j τ).const_smul (s : ℝ))
  refine ⟨⟨isOpen_univ, fun q _ => ?_, fun _ _ => mem_univ _, fun q _ => ?_⟩, fun t => ?_,
    fun t => ?_⟩
  · have hc : ContDiff ℝ 3 (fun p : ℝ × ℝ => coefT j p.2) := by
      by_cases h : j = 0
      · simp only [coefT, h, if_true]; fun_prop
      · simp only [coefT, h, if_false]; fun_prop
    exact (((contDiff_snd.smul contDiff_const).add
      (contDiff_fst.smul (hc.smul contDiff_const)))).contDiffAt
  · have hd : (fun τ => deriv (fun τ' => τ' • ev 0 + q.1 • jacT j τ') τ) =
        fun _ => ev 0 + q.1 • (coefT' j • ev j.succ) := funext fun τ => (hslice q.1 τ).deriv
    simp only
    rw [hd, minkowski_Γ]
    simpa using hasDerivAt_const q.2 (ev 0 + q.1 • (coefT' j • ev j.succ))
  · simp [timeline]
  · have hJ0 : HasDerivAt (fun s : ℝ => t • ev 0 + s • jacT j t) (jacT j t) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (jacT j t)).const_add (t • ev 0)
    exact hJ0.deriv

/-- `A(t) = diag(1−t, 1, 1)`. -/
theorem jacobiMat_timelike (t : ℝ) :
    minkowski.jacobiMat timeline frameT jacT t = Matrix.diagonal fun j => coefT j t := by
  ext i j
  simp only [jacobiMat, frameT, jacT, minkowski_g, map_smul, smul_eq_mul, eta_ev,
    Fin.succ_inj, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; fin_cases i <;> simp [sgn, coefT]
  · simp [h]

theorem jacobiMat'_timelike (t : ℝ) :
    minkowski.jacobiMat' timeline frameT jacT t = Matrix.diagonal coefT' := by
  ext i j
  simp only [jacobiMat', covD_jacT, frameT, minkowski_g, map_smul, smul_eq_mul, eta_ev,
    Fin.succ_inj, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; fin_cases i <;> simp [sgn, coefT']
  · simp [h]

theorem jacobiMat_timelike_zero : minkowski.jacobiMat timeline frameT jacT 0 = 1 := by
  rw [jacobiMat_timelike, ← Matrix.diagonal_one]
  congr 1; funext j; simp [coefT]

theorem det_timelike (t : ℝ) : (minkowski.jacobiMat timeline frameT jacT t).det = 1 - t := by
  rw [jacobiMat_timelike, Matrix.det_diagonal, Fin.prod_univ_three]
  simp [coefT]

theorem wronskian_timelike_zero :
    wronskian (minkowski.jacobiMat timeline frameT jacT 0)
      (minkowski.jacobiMat' timeline frameT jacT 0) = 0 := by
  rw [jacobiMat_timelike_zero, jacobiMat'_timelike, wronskian]
  simp

/-- **First degeneration at `t = 1`**: `det A ≠ 0` on `[0,1)` and `det A(1) = 0`. -/
theorem first_degeneration_timelike :
    (∀ t ∈ Ico (0 : ℝ) 1, (minkowski.jacobiMat timeline frameT jacT t).det ≠ 0) ∧
      (minkowski.jacobiMat timeline frameT jacT 1).det = 0 := by
  refine ⟨fun t ht => ?_, by rw [det_timelike]; ring⟩
  rw [det_timelike]; linarith [ht.2]

theorem jacobiMat_timelike_inv {t : ℝ} (ht : t < 1) :
    (minkowski.jacobiMat timeline frameT jacT t)⁻¹ = Matrix.diagonal fun j => (coefT j t)⁻¹ := by
  rw [jacobiMat_timelike]
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext j
  have : coefT j t ≠ 0 := by
    by_cases h : j = 0
    · simp [coefT, h]; linarith
    · simp [coefT, h]
  field_simp

/-- `θ = −1/(1−t)` for `t < 1`. -/
theorem theta_timelike {t : ℝ} (ht : t < 1) :
    theta (minkowski.jacobiMat timeline frameT jacT t)
      (minkowski.jacobiMat' timeline frameT jacT t) = -1 / (1 - t) := by
  rw [theta, expTensor, jacobiMat_timelike_inv ht, jacobiMat'_timelike,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three]
  simp [coefT, coefT']
  ring

/-- The amplitude `W = (det A / det A(0))^{1/3}` on the branch `t < 1`: `W³ = 1 − t`. -/
theorem amplitude_timelike_cube {t : ℝ} (ht : t < 1) :
    amplitude 3 (minkowski.jacobiMat timeline frameT jacT) 0 t ^ 3 = 1 - t := by
  have hr : 0 < detRatio (minkowski.jacobiMat timeline frameT jacT) 0 t := by
    simp [detRatio, det_timelike]; linarith
  rw [amplitude_pow (by norm_num) hr]
  simp [detRatio, det_timelike]

theorem amplitude_timelike_rpow {t : ℝ} (ht : t < 1) :
    amplitude 3 (minkowski.jacobiMat timeline frameT jacT) 0 t = (1 - t) ^ ((1 : ℝ) / 3) := by
  have hr : 0 < detRatio (minkowski.jacobiMat timeline frameT jacT) 0 t := by
    simp [detRatio, det_timelike]; linarith
  rw [amplitude_eq_rpow hr]
  simp [detRatio, det_timelike]

/-- Derivative of the amplitude on the branch: `W' = −1/(3 W²)`. -/
theorem hasDerivAt_amplitude_timelike {t : ℝ} (ht : t < 1) :
    HasDerivAt (amplitude 3 (minkowski.jacobiMat timeline frameT jacT) 0)
      (-1 / (3 * amplitude 3 (minkowski.jacobiMat timeline frameT jacT) 0 t ^ 2)) t := by
  have hr : 0 < detRatio (minkowski.jacobiMat timeline frameT jacT) 0 t := by
    simp [detRatio, det_timelike]; linarith
  have hA : HasMDerivAt (minkowski.jacobiMat timeline frameT jacT)
      (minkowski.jacobiMat' timeline frameT jacT t) t :=
    (minkowski.jacobi_matrix_timelike frameT_isTimelikeFrame finrank_E4 jacT_isJacobi
      (fun j t _ => by
        rw [deriv_timeline, minkowski_g, jacT, map_smul, eta_ev]; simp [(Fin.succ_ne_zero j).symm])
      (mem_univ t)).1
  have h := hasDerivAt_amplitude (d := 3) hA (by rw [det_timelike]; norm_num) hr
  refine h.congr_deriv ?_
  have hW := amplitude_timelike_cube ht
  have hWp : 0 < amplitude 3 (minkowski.jacobiMat timeline frameT jacT) 0 t := amplitude_pos
  rw [theta_timelike ht, ← hW]
  field_simp
  push_cast
  ring

/-- Generic non-extension lemma: if `W > 0`, `W(t)ⁿ = 1 − t` and `W' = −1/(n Wⁿ⁻¹)` for `t < 1`
(`n ≥ 2`), then no `C¹` function at `1` agrees with `W` on a left neighbourhood of `1`. -/
theorem no_C1_extension_of_pow {W : ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n) (hpos : ∀ t, 0 < W t)
    (hpow : ∀ t < 1, W t ^ n = 1 - t)
    (hder : ∀ t < 1, HasDerivAt W (-1 / (n * W t ^ (n - 1))) t) :
    ¬ ∃ Wt : ℝ → ℝ, ContDiffAt ℝ 1 Wt 1 ∧ ∀ᶠ t in 𝓝[<] (1 : ℝ), Wt t = W t := by
  rintro ⟨Wt, hC, hev⟩
  have hcont : ContinuousAt (deriv Wt) 1 := by
    have := hC.fderiv_right (m := 0) (by norm_num)
    have h2 : ContinuousAt (fun t => fderiv ℝ Wt t 1) 1 := this.continuousAt.clm_apply
      continuousAt_const
    simpa using h2
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.1 hcont 1 one_pos
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set C := |deriv Wt 1| + 1 with hCdef
  have hC : 0 < C := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set r := min (min 1 (1 / (n * C + 1))) (min ε δ) with hrdef
  have hr0 : 0 < r := lt_min (lt_min one_pos (by positivity)) (lt_min hε hδ)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hrC : r ≤ 1 / (n * C + 1) := (min_le_left _ _).trans (min_le_right _ _)
  have hrε : r ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hrδ : r ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have hrn : r ^ n ≤ r := pow_le_of_le_one hr0.le hr1 (by omega)
  have hrnp : 0 < r ^ n := pow_pos hr0 n
  set t := 1 - r ^ n / 2 with ht_def
  have ht1 : t < 1 := by linarith
  have htε : 1 - ε < t := by linarith
  have hdist : dist t 1 < δ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hnear : ∀ s ∈ Ioo (1 - ε) 1, Wt s = W s := fun s hs => hεW ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2], hs.2⟩
  have hevt : Wt =ᶠ[𝓝 t] W := Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨htε, ht1⟩) hnear
  have hderiv : deriv Wt t = -1 / (n * W t ^ (n - 1)) := by
    rw [hevt.deriv_eq, (hder t ht1).deriv]
  have hWp := hpos t
  have hWr : W t < r := by
    by_contra h
    push Not at h
    have : r ^ n ≤ W t ^ n := pow_le_pow_left₀ hr0.le h n
    rw [hpow t ht1] at this
    linarith
  have hbound : |deriv Wt t - deriv Wt 1| < 1 := by
    have := hδb hdist
    rwa [Real.dist_eq] at this
  have habs : |deriv Wt t| < C := by
    have := abs_sub_abs_le_abs_sub (deriv Wt t) (deriv Wt 1)
    linarith
  have hWn1 : 0 < W t ^ (n - 1) := pow_pos hWp _
  rw [hderiv, abs_div, abs_neg, abs_one, abs_of_pos (by positivity)] at habs
  rw [div_lt_iff₀ (by positivity)] at habs
  have hW2 : W t ^ (n - 1) ≤ r := by
    calc W t ^ (n - 1) ≤ r ^ (n - 1) := pow_le_pow_left₀ hWp.le hWr.le _
      _ ≤ r := pow_le_of_le_one hr0.le hr1 (by omega)
  have : n * C * W t ^ (n - 1) < 1 := by
    calc n * C * W t ^ (n - 1) ≤ n * C * r := by
          exact mul_le_mul_of_nonneg_left hW2 (by positivity)
      _ ≤ n * C * (1 / (n * C + 1)) := mul_le_mul_of_nonneg_left hrC (by positivity)
      _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
  nlinarith

/-- **No `C¹` extension of the amplitude across the caustic `t = 1`** (timelike, `d = 3`). -/
theorem no_C1_extension_timelike :
    ¬ ∃ Wt : ℝ → ℝ, ContDiffAt ℝ 1 Wt 1 ∧
      ∀ᶠ t in 𝓝[<] (1 : ℝ), Wt t = amplitude 3 (minkowski.jacobiMat timeline frameT jacT) 0 t :=
  no_C1_extension_of_pow (n := 3) (by norm_num) (fun _ => amplitude_pos)
    (fun _ ht => amplitude_timelike_cube ht)
    (fun t ht => by simpa using hasDerivAt_amplitude_timelike ht)

/-! ### Null control, `d = 2` -/

/-- The null tangent `k = e₀ + e₁`. -/
def kN : E4 := ev 0 + ev 1

/-- The null straight line `γ(t) = t k`. -/
noncomputable def nullline (t : ℝ) : E4 := t • kN

theorem hasDerivAt_nullline (t : ℝ) : HasDerivAt nullline kN t := by
  show HasDerivAt (fun t : ℝ => t • kN) kN t
  simpa using (hasDerivAt_id t).smul_const kN

theorem deriv_nullline : deriv nullline = fun _ => kN :=
  funext fun t => (hasDerivAt_nullline t).deriv

theorem geodesic_nullline : minkowski.IsGeodesic nullline univ := by
  refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty, fun _ _ => mem_univ _, fun t _ => ?_,
    fun t _ => ?_⟩
  · rw [deriv_nullline]; exact hasDerivAt_nullline t
  · rw [deriv_nullline, minkowski_Γ]
    simpa using hasDerivAt_const t kN

/-- Auxiliary null vector `l = (e₀ − e₁)/2`, `g(k,l) = −1`. -/
noncomputable def lN (_ : ℝ) : E4 := (1 / 2 : ℝ) • (ev 0 - ev 1)

/-- Screen `(e₂, e₃)`. -/
def frameN (i : Fin 2) (_ : ℝ) : E4 := ev i.succ.succ

def coefN (j : Fin 2) (t : ℝ) : ℝ := if j = 0 then 1 - t else 1

def coefN' (j : Fin 2) : ℝ := if j = 0 then -1 else 0

theorem hasDerivAt_coefN (j : Fin 2) (t : ℝ) : HasDerivAt (coefN j) (coefN' j) t := by
  by_cases h : j = 0
  · have e1 : coefN j = fun t => 1 - t := funext fun t => by simp [coefN, h]
    rw [e1, show coefN' j = -1 by simp [coefN', h]]
    simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
  · have e1 : coefN j = fun _ => 1 := funext fun t => by simp [coefN, h]
    rw [e1, show coefN' j = 0 by simp [coefN', h]]
    exact hasDerivAt_const t (1 : ℝ)

/-- Null Jacobi fields `J₀ = (1−t) e₂`, `J₁ = e₃`. -/
noncomputable def jacN (j : Fin 2) (t : ℝ) : E4 := coefN j t • ev j.succ.succ

theorem frameN_isNullFrame : minkowski.IsNullFrame nullline lN frameN univ := by
  refine ⟨fun _ _ => mem_univ _, geodesic_nullline.hasDerivAt,
    geodesic_nullline.hasDerivAt_deriv, fun t _ => ?_, fun i t _ => ?_, fun t _ => ?_,
    fun t _ => ?_, fun t _ => ?_, fun t _ i => ?_, fun t _ i => ?_, fun t _ i j => ?_⟩
  · rw [minkowski_Γ]
    show HasDerivAt (fun _ => (1 / 2 : ℝ) • (ev 0 - ev 1)) _ t
    simpa using hasDerivAt_const t ((1 / 2 : ℝ) • (ev 0 - ev 1))
  · rw [minkowski_Γ]
    show HasDerivAt (fun _ => ev i.succ.succ) _ t
    simpa using hasDerivAt_const t (ev i.succ.succ)
  · rw [deriv_nullline, minkowski_g, kN, eta_apply]; simp [ev]
  · rw [minkowski_g, lN, eta_apply]; simp [ev]
  · rw [deriv_nullline, minkowski_g, kN, lN, eta_apply]; simp [ev]; ring
  · rw [deriv_nullline, minkowski_g, kN, frameN, eta_apply]; fin_cases i <;> simp [ev]
  · rw [minkowski_g, lN, frameN, eta_apply]; fin_cases i <;> simp [ev]
  · rw [minkowski_g, frameN, frameN, eta_ev]
    by_cases h : i = j
    · subst h; fin_cases i <;> simp [sgn]
    · simp [h, Fin.succ_inj]

theorem hasDerivAt_jacN (j : Fin 2) (t : ℝ) :
    HasDerivAt (jacN j) (coefN' j • ev j.succ.succ) t :=
  (hasDerivAt_coefN j t).smul_const _

theorem covD_jacN (j : Fin 2) :
    minkowski.covD nullline (jacN j) = fun _ => coefN' j • ev j.succ.succ := by
  funext t
  rw [minkowski_covD, (hasDerivAt_jacN j t).deriv]

theorem jacN_isJacobi (j : Fin 2) : minkowski.IsJacobiField nullline (jacN j) univ := by
  intro t _
  refine ⟨(hasDerivAt_jacN j t).differentiableAt, ?_, ?_⟩
  · rw [covD_jacN]; exact differentiableAt_const _
  · rw [covD_jacN, minkowski_covD, minkowski_riem]; simp

/-- The null Jacobi fields come from geodesic variations `F(s,t) = t k + s J_j(t)`. -/
theorem variation_null (j : Fin 2) :
    minkowski.IsGeodesicVariation (fun p : ℝ × ℝ => p.2 • kN + p.1 • jacN j p.2) univ ∧
    (∀ t, (fun p : ℝ × ℝ => p.2 • kN + p.1 • jacN j p.2) (0, t) = nullline t) ∧
    ∀ t, deriv (fun s => (fun p : ℝ × ℝ => p.2 • kN + p.1 • jacN j p.2) (s, t)) 0 =
      jacN j t := by
  have hslice : ∀ s τ, HasDerivAt (fun τ' => τ' • kN + s • jacN j τ')
      (kN + s • (coefN' j • ev j.succ.succ)) τ := fun s τ => by
    have h1 : HasDerivAt (fun τ' : ℝ => τ' • kN) kN τ := hasDerivAt_nullline τ
    exact h1.add ((hasDerivAt_jacN j τ).const_smul (s : ℝ))
  refine ⟨⟨isOpen_univ, fun q _ => ?_, fun _ _ => mem_univ _, fun q _ => ?_⟩, fun t => ?_,
    fun t => ?_⟩
  · have hc : ContDiff ℝ 3 (fun p : ℝ × ℝ => coefN j p.2) := by
      by_cases h : j = 0
      · simp only [coefN, h, if_true]; fun_prop
      · simp only [coefN, h, if_false]; fun_prop
    exact (((contDiff_snd.smul contDiff_const).add
      (contDiff_fst.smul (hc.smul contDiff_const)))).contDiffAt
  · have hd : (fun τ => deriv (fun τ' => τ' • kN + q.1 • jacN j τ') τ) =
        fun _ => kN + q.1 • (coefN' j • ev j.succ.succ) := funext fun τ => (hslice q.1 τ).deriv
    simp only
    rw [hd, minkowski_Γ]
    simpa using hasDerivAt_const q.2 (kN + q.1 • (coefN' j • ev j.succ.succ))
  · simp [nullline]
  · have hJ0 : HasDerivAt (fun s : ℝ => t • kN + s • jacN j t) (jacN j t) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (jacN j t)).const_add (t • kN)
    exact hJ0.deriv

/-- Screen Jacobi matrix `A(t) = diag(1−t, 1)`. -/
theorem jacobiMat_null (t : ℝ) :
    minkowski.jacobiMat nullline frameN jacN t = Matrix.diagonal fun j => coefN j t := by
  ext i j
  simp only [jacobiMat, frameN, jacN, minkowski_g, map_smul, smul_eq_mul, eta_ev,
    Fin.succ_inj, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; fin_cases i <;> simp [sgn, coefN]
  · simp [h]

theorem jacobiMat'_null (t : ℝ) :
    minkowski.jacobiMat' nullline frameN jacN t = Matrix.diagonal coefN' := by
  ext i j
  simp only [jacobiMat', covD_jacN, frameN, minkowski_g, map_smul, smul_eq_mul, eta_ev,
    Fin.succ_inj, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; fin_cases i <;> simp [sgn, coefN']
  · simp [h]

theorem jacobiMat_null_zero : minkowski.jacobiMat nullline frameN jacN 0 = 1 := by
  rw [jacobiMat_null, ← Matrix.diagonal_one]
  congr 1; funext j; simp [coefN]

theorem det_null (t : ℝ) : (minkowski.jacobiMat nullline frameN jacN t).det = 1 - t := by
  rw [jacobiMat_null, Matrix.det_diagonal, Fin.prod_univ_two]
  simp [coefN]

theorem wronskian_null_zero :
    wronskian (minkowski.jacobiMat nullline frameN jacN 0)
      (minkowski.jacobiMat' nullline frameN jacN 0) = 0 := by
  rw [jacobiMat_null_zero, jacobiMat'_null, wronskian]
  simp

theorem first_degeneration_null :
    (∀ t ∈ Ico (0 : ℝ) 1, (minkowski.jacobiMat nullline frameN jacN t).det ≠ 0) ∧
      (minkowski.jacobiMat nullline frameN jacN 1).det = 0 := by
  refine ⟨fun t ht => ?_, by rw [det_null]; ring⟩
  rw [det_null]; linarith [ht.2]

theorem jacobiMat_null_inv {t : ℝ} (ht : t < 1) :
    (minkowski.jacobiMat nullline frameN jacN t)⁻¹ = Matrix.diagonal fun j => (coefN j t)⁻¹ := by
  rw [jacobiMat_null]
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext j
  have : coefN j t ≠ 0 := by
    by_cases h : j = 0
    · simp [coefN, h]; linarith
    · simp [coefN, h]
  field_simp

theorem theta_null {t : ℝ} (ht : t < 1) :
    theta (minkowski.jacobiMat nullline frameN jacN t)
      (minkowski.jacobiMat' nullline frameN jacN t) = -1 / (1 - t) := by
  rw [theta, expTensor, jacobiMat_null_inv ht, jacobiMat'_null,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
  simp [coefN, coefN']
  ring

theorem amplitude_null_sq {t : ℝ} (ht : t < 1) :
    amplitude 2 (minkowski.jacobiMat nullline frameN jacN) 0 t ^ 2 = 1 - t := by
  have hr : 0 < detRatio (minkowski.jacobiMat nullline frameN jacN) 0 t := by
    simp [detRatio, det_null]; linarith
  rw [amplitude_pow (by norm_num) hr]
  simp [detRatio, det_null]

theorem hasDerivAt_amplitude_null {t : ℝ} (ht : t < 1) :
    HasDerivAt (amplitude 2 (minkowski.jacobiMat nullline frameN jacN) 0)
      (-1 / (2 * amplitude 2 (minkowski.jacobiMat nullline frameN jacN) 0 t ^ 1)) t := by
  have hr : 0 < detRatio (minkowski.jacobiMat nullline frameN jacN) 0 t := by
    simp [detRatio, det_null]; linarith
  have hA : HasMDerivAt (minkowski.jacobiMat nullline frameN jacN)
      (minkowski.jacobiMat' nullline frameN jacN t) t :=
    (minkowski.jacobi_matrix_null frameN_isNullFrame finrank_E4 jacN_isJacobi
      (fun j t _ => by
        rw [deriv_nullline, minkowski_g, jacN, map_smul, kN, eta_apply]
        fin_cases j <;> simp [ev])
      (mem_univ t)).1
  have h := hasDerivAt_amplitude (d := 2) hA (by rw [det_null]; norm_num) hr
  refine h.congr_deriv ?_
  have hW := amplitude_null_sq ht
  have hWp : 0 < amplitude 2 (minkowski.jacobiMat nullline frameN jacN) 0 t := amplitude_pos
  rw [theta_null ht, ← hW]
  field_simp
  push_cast
  ring

/-- **No `C¹` extension of the screen amplitude across `t = 1`** (null, `d = 2`). -/
theorem no_C1_extension_null :
    ¬ ∃ Wt : ℝ → ℝ, ContDiffAt ℝ 1 Wt 1 ∧
      ∀ᶠ t in 𝓝[<] (1 : ℝ), Wt t = amplitude 2 (minkowski.jacobiMat nullline frameN jacN) 0 t :=
  no_C1_extension_of_pow (n := 2) (by norm_num) (fun _ => amplitude_pos)
    (fun _ ht => amplitude_null_sq ht)
    (fun t ht => by simpa using hasDerivAt_amplitude_null ht)

/-- The null background line is a geodesic for all affine parameters (maximality is immediate
since the parameter domain is `ℝ`). -/
theorem maximal_nullline : minkowski.IsMaximalGeodesic nullline univ :=
  ⟨geodesic_nullline, fun _ _ _ _ _ => subset_univ _⟩

/-- The tidal matrix of the timelike control example vanishes (`K = 0`). -/
theorem tidal_timeline_zero (t : ℝ) : minkowski.tidal timeline frameT t = 0 := by
  ext i j; simp [tidal, minkowski_riem]

/-- The screen tidal matrix of the null control example vanishes (`K = 0`). -/
theorem tidal_nullline_zero (t : ℝ) : minkowski.tidal nullline frameN t = 0 := by
  ext i j; simp [tidal, minkowski_riem]

/-- On the branch `t < 1` the null amplitude is the positive square root `(1 − t)^{1/2}`. -/
theorem amplitude_null_rpow {t : ℝ} (ht : t < 1) :
    amplitude 2 (minkowski.jacobiMat nullline frameN jacN) 0 t = (1 - t) ^ ((1 : ℝ) / 2) := by
  have hr : 0 < detRatio (minkowski.jacobiMat nullline frameN jacN) 0 t := by
    simp [detRatio, det_null]; linarith
  rw [amplitude_eq_rpow hr]
  simp [detRatio, det_null]

/-- `θ → −∞` at the caustic (timelike example). -/
theorem theta_timelike_tendsto :
    Tendsto (fun t => theta (minkowski.jacobiMat timeline frameT jacT t)
      (minkowski.jacobiMat' timeline frameT jacT t)) (𝓝[<] 1) atBot := by
  have h : Tendsto (fun t : ℝ => -1 / (1 - t)) (𝓝[<] 1) atBot := by
    have h1 : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) :=
          (continuous_const.sub continuous_id).tendsto 1
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa using ht
    have h2 := (tendsto_inv_nhdsGT_zero.comp h1)
    have h3 := h2.atTop_mul_neg (by norm_num : (-1 : ℝ) < 0) tendsto_const_nhds
    refine h3.congr' (Eventually.of_forall fun t => ?_)
    simp [div_eq_mul_inv, mul_comm]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (theta_timelike ht).symm

end SingularityLab.Geometry.Minkowski
