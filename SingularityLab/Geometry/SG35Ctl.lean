import SingularityLab.Geometry.SG35Spec
import SingularityLab.Geometry.SG34Ctl

/-!
# SG-35 direct controls (actual `C²` Minkowski `Smink`, unit sphere, `d = 2`)

Proves `CtlSurfaceStartNumbers`, `CtlFocalZeroEnergy`, `CtlOutgoingEnergy`, `CtlBoundarySign`,
`CtlNaiveEndpoints`, `CtlJunctionMismatch` of `SG35Spec` by **direct computation** of the actual
glued family `surfStartVar` and of its energy (this file imports only the C1 file `SG35Spec` and
the frozen SG-32/33/34 control files; it does not import any SG-35 general proof).  The consumer
controls `CtlSurfaceVariationConsumer`, `CtlOutgoingNoNegEnergy` (which must go through the general
theorems) are in `SG35CtlConsumer.lean`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG35Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral
open SG31Spec SG32Spec SG33Spec SG34Spec LorentzSpacetimeC2
open Minkowski (E4 ev)

/-! ### Minkowski readings of the constructions -/

/-- The frozen radial family of `Smink` is affine: `radialVar G V s t = G t + s V(t)`. -/
theorem radialVar_smink (G V : ℝ → E4) (s t : ℝ) :
    Smink.radialVar G V s t = G t + s • V t := by
  have hg := line_geod (G t) (V t)
  have hv : vel (E := E4) (fun r : ℝ => G t + r • V t) 0 = V t := by
    rw [vel_E4]; exact (hasDerivAt_affine _ _ 0).deriv
  obtain ⟨-, heq⟩ := (Smink.maxGeo_spec (G t) (V t) 0).2.2.2.2 (fun r : ℝ => G t + r • V t) univ hg
    (mem_univ 0) (by simp) hv
  exact (heq (mem_univ s)).symm

theorem chartAt_symm_E4 (x y : E4) : (chartAt E4 x).symm y = y := by
  rw [chartAt_E4]; rfl

/-- `e₁ = ∂_{u₀}σ = (0,1,0,0)`. -/
theorem e1_eq : surfTan (E := E4) sphS 0 (uStd 0) = ![0, 1, 0, 0] := by
  rw [sph_surfTan]; simp [uStd]

/-- The start correction of the sphere: `(0, 0, 0, √(1 − s²) − 1)`. -/
theorem startCorr_sph (s : ℝ) :
    startCorr (E := E4) sphS 0 (uStd 0) s = ![0, 0, 0, Real.sqrt (1 - s ^ 2) - 1] := by
  simp only [startCorr, surfRead_E4, e1_eq, zero_add, sphS_apply, rr]
  ext i
  fin_cases i <;> simp [uStd]

theorem rep_E4' (x : E4) (G V : ℝ → E4) : rep (chartAt E4 x) G V = V := by
  funext r
  show trD (chartAt E4 (G r)) (chartAt E4 x) (G r) (V r) = V r
  rw [chartAt_E4, chartAt_E4, trD_self (mem_univ _)]
  rfl

theorem joinCorr_smink (σ : (Fin 2 → ℝ) → E4) (ℓ : (Fin 2 → ℝ) → E4) (V : ℝ → E4) (τ s : ℝ) :
    joinCorr Smink σ ℓ 0 V τ s = 0 := by
  simp only [joinCorr, chartAt_E4_apply, radialVar_smink, rep_E4']
  abel

/-- The glued family of `Smink` with the null normal `ellE ε`. -/
theorem surfStartVar_smink (ε : ℝ) (V₁ V₂ : ℝ → E4) (τ t₁ s t : ℝ) :
    surfStartVar Smink sphS (ellE ε) 0 (uStd 0) V₁ V₂ τ t₁ s t =
      if t ≤ τ then lineE ε t + s • V₁ t + (1 - t / τ) • ![0, 0, 0, Real.sqrt (1 - s ^ 2) - 1]
      else if t ≤ t₁ then lineE ε t + s • V₁ t else lineE ε t + s • V₂ t := by
  simp only [surfStartVar, headVar, headRead, chartAt_symm_E4, chartAt_E4_apply, rep_E4',
    joinCorr_smink, startCorr_sph, radialVar_smink, (normal_ellE ε).2, smul_zero, add_zero]

/-! ### The energy of the glued Minkowski family -/

/-- Interval integrals only see the open interval. -/
theorem integral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (h : ∀ t ∈ Ioo a b, f t = g t) :
    IntervalIntegrable f volume a b ∧ ∫ t in a..b, f t = ∫ t in a..b, g t := by
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ b := by
    rw [ae_iff]
    have : {a_1 : ℝ | ¬a_1 ≠ b} = {b} := by ext; simp
    rw [this]; exact measure_singleton b
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc a b → f t = g t := by
    filter_upwards [hne] with t htb hti
    rw [uIoc_of_le hab] at hti
    exact h t ⟨hti.1, lt_of_le_of_ne hti.2 htb⟩
  have hgi : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab
  refine ⟨?_, intervalIntegral.integral_congr_ae hae⟩
  rw [intervalIntegrable_iff] at hgi ⊢
  exact hgi.congr_fun_ae ((ae_restrict_iff' measurableSet_uIoc).2
    (hae.mono fun t ht hti => (ht hti).symm))

/-- `k(s) = √(1 − s²) − 1`. -/
noncomputable def kk (s : ℝ) : ℝ := Real.sqrt (1 - s ^ 2) - 1

theorem eta_glued (ε s a c k : ℝ) (hε : ε ^ 2 = 1) :
    Minkowski.eta (ellE ε 0 + s • (a • (![0, 1, 0, 0] : E4)) + c • (![0, 0, 0, k] : E4))
      (ellE ε 0 + s • (a • (![0, 1, 0, 0] : E4)) + c • (![0, 0, 0, k] : E4)) =
      s ^ 2 * a ^ 2 + (2 * ε * c * k + c ^ 2 * k ^ 2) := by
  rw [Minkowski.eta_apply, ellE_zero]
  simp
  linear_combination hε

/-- **The energy of the actual glued Minkowski family** with fields `v_i(t) e₁`:
`E(s) = ½ s² (∫₀^{t₁} v₁′² + ∫_{t₁}^b v₂′²) − ε k(s) + k(s)²/(2τ)`. -/
theorem energy_smink (ε : ℝ) (hε : ε ^ 2 = 1) {v₁ v₂ v₁' v₂' : ℝ → ℝ}
    (hv₁ : ∀ t, HasDerivAt v₁ (v₁' t) t) (hv₂ : ∀ t, HasDerivAt v₂ (v₂' t) t)
    (hc₁ : Continuous v₁') (hc₂ : Continuous v₂') {τ t₁ b : ℝ} (hτ : 0 < τ) (hτt : τ < t₁)
    (htb : t₁ < b) (s : ℝ) :
    surfStartEnergy Smink sphS (ellE ε) 0 (uStd 0) (fun t => v₁ t • (![0, 1, 0, 0] : E4))
        (fun t => v₂ t • (![0, 1, 0, 0] : E4)) τ t₁ b s =
      (1 / 2) * (s ^ 2 * ((∫ t in (0 : ℝ)..t₁, v₁' t ^ 2) + ∫ t in t₁..b, v₂' t ^ 2)) -
        ε * kk s + kk s ^ 2 / (2 * τ) := by
  set e₁ : E4 := ![0, 1, 0, 0]
  set K : E4 := ![0, 0, 0, kk s]
  set F := surfStartVar Smink sphS (ellE ε) 0 (uStd 0) (fun t => v₁ t • e₁) (fun t => v₂ t • e₁)
    τ t₁ s with hFdef
  have hF : ∀ t, F t = if t ≤ τ then lineE ε t + s • (v₁ t • e₁) + (1 - t / τ) • K
      else if t ≤ t₁ then lineE ε t + s • (v₁ t • e₁) else lineE ε t + s • (v₂ t • e₁) := by
    intro t; rw [hFdef, surfStartVar_smink]; rfl
  -- the three pieces and their derivatives
  have dsm : ∀ (v v' : ℝ → ℝ), (∀ t, HasDerivAt v (v' t) t) → ∀ t,
      HasDerivAt (fun r => s • (v r • e₁)) (s • (v' t • e₁)) t := fun v v' hv t =>
    ((hv t).smul_const e₁).const_smul s
  have d0 : ∀ t, HasDerivAt (fun r => lineE ε r + s • (v₁ r • e₁) + (1 - r / τ) • K)
      (ellE ε 0 + s • (v₁' t • e₁) + (-1 / τ) • K) t := fun t => by
    have h3 : HasDerivAt (fun r : ℝ => (1 - r / τ) • K) ((-1 / τ) • K) t := by
      have := (((hasDerivAt_id t).div_const τ).const_sub 1).smul_const K
      exact this.congr_deriv (by simp [neg_div])
    exact ((hasDerivAt_lineE ε t).add (dsm v₁ v₁' hv₁ t)).add h3
  have d1 : ∀ (v v' : ℝ → ℝ), (∀ t, HasDerivAt v (v' t) t) → ∀ t,
      HasDerivAt (fun r => lineE ε r + s • (v r • e₁))
        (ellE ε 0 + s • (v' t • e₁) + (0 : ℝ) • K) t := fun v v' hv t => by
    have := (hasDerivAt_lineE ε t).add (dsm v v' hv t)
    exact this.congr_deriv (by simp)
  have e0 : ∀ t ∈ Ioo 0 τ, deriv F t = ellE ε 0 + s • (v₁' t • e₁) + (-1 / τ) • K := fun t ht => by
    have : F =ᶠ[𝓝 t] fun r => lineE ε r + s • (v₁ r • e₁) + (1 - r / τ) • K := by
      filter_upwards [Iio_mem_nhds ht.2] with r hr
      rw [hF, if_pos (le_of_lt hr)]
    rw [this.deriv_eq]; exact (d0 t).deriv
  have e1 : ∀ t ∈ Ioo τ t₁, deriv F t = ellE ε 0 + s • (v₁' t • e₁) + (0 : ℝ) • K := fun t ht => by
    have : F =ᶠ[𝓝 t] fun r => lineE ε r + s • (v₁ r • e₁) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      rw [hF, if_neg (not_le.2 hr.1), if_pos (le_of_lt hr.2)]
    rw [this.deriv_eq]; exact (d1 v₁ v₁' hv₁ t).deriv
  have e2 : ∀ t ∈ Ioo t₁ b, deriv F t = ellE ε 0 + s • (v₂' t • e₁) + (0 : ℝ) • K := fun t ht => by
    have : F =ᶠ[𝓝 t] fun r => lineE ε r + s • (v₂ r • e₁) := by
      filter_upwards [Ioi_mem_nhds ht.1] with r hr
      rw [hF, if_neg (not_le.2 (lt_trans hτt hr)), if_neg (not_le.2 hr)]
    rw [this.deriv_eq]; exact (d1 v₂ v₂' hv₂ t).deriv
  set g : ℝ → ℝ := fun t => Minkowski.eta (deriv F t) (deriv F t) with hgdef
  have hE : surfStartEnergy Smink sphS (ellE ε) 0 (uStd 0) (fun t => v₁ t • e₁)
      (fun t => v₂ t • e₁) τ t₁ b s = (1 / 2) * ∫ t in (0 : ℝ)..b, g t := by
    show (1 / 2) * ∫ t in (0 : ℝ)..b, Smink.gA F (vel F) (vel F) t = _
    simp only [smink_gA, vel_E4, hgdef]
  have cq : ∀ (v' : ℝ → ℝ), Continuous v' → ∀ C : ℝ,
      Continuous (fun t => s ^ 2 * v' t ^ 2 + C) := fun v' hv' C => by fun_prop
  obtain ⟨i0, I0⟩ := integral_congr_Ioo (f := g) hτ.le
    ((cq v₁' hc₁ (2 * ε * (-1 / τ) * kk s + (-1 / τ) ^ 2 * kk s ^ 2)).continuousOn)
    (fun t ht => by simp only [hgdef]; rw [e0 t ht, eta_glued ε s _ _ _ hε])
  obtain ⟨i1, I1⟩ := integral_congr_Ioo (f := g) hτt.le
    ((cq v₁' hc₁ (2 * ε * 0 * kk s + 0 ^ 2 * kk s ^ 2)).continuousOn)
    (fun t ht => by simp only [hgdef]; rw [e1 t ht, eta_glued ε s _ _ _ hε])
  obtain ⟨i2, I2⟩ := integral_congr_Ioo (f := g) htb.le
    ((cq v₂' hc₂ (2 * ε * 0 * kk s + 0 ^ 2 * kk s ^ 2)).continuousOn)
    (fun t ht => by simp only [hgdef]; rw [e2 t ht, eta_glued ε s _ _ _ hε])
  have hint : ∀ (v' : ℝ → ℝ), Continuous v' → ∀ (C x y : ℝ),
      ∫ t in x..y, (s ^ 2 * v' t ^ 2 + C) = s ^ 2 * (∫ t in x..y, v' t ^ 2) + (y - x) * C := by
    intro v' hv' C x y
    have hc : Continuous fun t => s ^ 2 * v' t ^ 2 := by fun_prop
    rw [intervalIntegral.integral_add (f := fun t => s ^ 2 * v' t ^ 2) (g := fun _ => C)
      (hc.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
  have hsplit : (∫ t in (0 : ℝ)..τ, v₁' t ^ 2) + (∫ t in τ..t₁, v₁' t ^ 2) =
      ∫ t in (0 : ℝ)..t₁, v₁' t ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals ((hc₁.pow 2).intervalIntegrable _ _)
      ((hc₁.pow 2).intervalIntegrable _ _)
  rw [hE, ← intervalIntegral.integral_add_adjacent_intervals i0 (i1.trans i2),
    ← intervalIntegral.integral_add_adjacent_intervals i1 i2, I0, I1, I2, hint v₁' hc₁,
    hint v₁' hc₁, hint v₂' hc₂, ← hsplit]
  field_simp
  ring

/-! ### The second derivative of the closed form -/

theorem hasDerivAt_sqrt1 {s : ℝ} (hs : s ^ 2 < 1) :
    HasDerivAt (fun s : ℝ => Real.sqrt (1 - s ^ 2)) (-s / Real.sqrt (1 - s ^ 2)) s := by
  have h1 : (1 - s ^ 2) ≠ 0 := by linarith
  have := ((hasDerivAt_pow 2 s).const_sub 1).sqrt h1
  refine this.congr_deriv ?_
  have hr : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.2 (by linarith)
  field_simp
  ring

theorem hasDerivAt_kk {s : ℝ} (hs : s ^ 2 < 1) :
    HasDerivAt kk (-s / Real.sqrt (1 - s ^ 2)) s := by
  have := (hasDerivAt_sqrt1 hs).sub_const 1
  exact this

theorem hasDerivAt_q0 : HasDerivAt (fun s : ℝ => -s / Real.sqrt (1 - s ^ 2)) (-1) 0 := by
  have h0 : Real.sqrt (1 - (0 : ℝ) ^ 2) ≠ 0 := by simp
  have := (hasDerivAt_id (0 : ℝ)).neg.div (hasDerivAt_sqrt1 (by norm_num)) h0
  refine this.congr_deriv ?_
  simp

theorem kk_zero : kk 0 = 0 := by simp [kk]

/-- `d²/ds² (A s² − ε k(s) + k(s)²/(2τ))` at `0` is `2A + ε`. -/
theorem d2_formula (A ε τ : ℝ) (hτ : τ ≠ 0) :
    HasDerivAt (deriv fun s => A * s ^ 2 - ε * kk s + kk s ^ 2 / (2 * τ)) (2 * A + ε) 0 := by
  set q : ℝ → ℝ := fun s => -s / Real.sqrt (1 - s ^ 2) with hq
  have hf' : ∀ s ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun s => A * s ^ 2 - ε * kk s + kk s ^ 2 / (2 * τ))
      (2 * A * s - ε * q s + kk s * q s / τ) s := fun s hs => by
    have hs2 : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
    have hk := hasDerivAt_kk hs2
    have h1 : HasDerivAt (fun s : ℝ => A * s ^ 2) (A * (2 * s)) s := by
      simpa using (hasDerivAt_pow 2 s).const_mul A
    have h3 := ((hk.pow 2).div_const (2 * τ))
    refine ((h1.sub (hk.const_mul ε)).add h3).congr_deriv ?_
    simp only [hq]
    field_simp
    ring
  have hev : (deriv fun s => A * s ^ 2 - ε * kk s + kk s ^ 2 / (2 * τ)) =ᶠ[𝓝 0]
      fun s => 2 * A * s - ε * q s + kk s * q s / τ := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with s hs
    exact (hf' s hs).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hk0 : HasDerivAt kk 0 0 := by simpa using hasDerivAt_kk (s := 0) (by norm_num)
  have hq0 : HasDerivAt q (-1) 0 := hasDerivAt_q0
  have hq00 : q 0 = 0 := by simp [hq]
  have := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * A)).sub (hq0.const_mul ε)).add
    ((hk0.mul hq0).div_const τ)
  refine this.congr_deriv ?_
  rw [kk_zero, hq00]
  ring

/-! ### The control fields -/

theorem ctlV₁_eq : ctlV₁ = fun t => ((1 - t) + 3 / 11 * (2 * t - t ^ 2)) • (![0, 1, 0, 0] : E4) := by
  funext t
  rw [ctlV₁, conjCorrector_e1, e1_eq, smul_smul, ← add_smul]

theorem ctlV₂_eq : ctlV₂ = fun t => (3 / 11 * (2 * t - t ^ 2)) • (![0, 1, 0, 0] : E4) := by
  funext t
  rw [ctlV₂, conjCorrector_e1, e1_eq, smul_smul]

theorem ctlY_eq : ctlY = fun t => (1 - t) • (![0, 1, 0, 0] : E4) := by
  funext t
  simp only [ctlY, e1_eq]

theorem hd_V₁ (t : ℝ) : HasDerivAt (fun t : ℝ => (1 - t) + 3 / 11 * (2 * t - t ^ 2))
    (-1 + 3 / 11 * (2 - 2 * t)) t := by
  have := ((hasDerivAt_id t).const_sub 1).add ((hasDerivAt_bump t).const_mul (3 / 11))
  exact this.congr_deriv (by ring)

theorem hd_V₂ (t : ℝ) : HasDerivAt (fun t : ℝ => 3 / 11 * (2 * t - t ^ 2)) (3 / 11 * (2 - 2 * t)) t :=
  (hasDerivAt_bump t).const_mul (3 / 11)

theorem hd_Y (t : ℝ) : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
  simpa using (hasDerivAt_id t).const_sub 1

theorem int_V₁ : ∫ t in (0 : ℝ)..1, (fun t : ℝ => -1 + 3 / 11 * (2 - 2 * t)) t ^ 2 = 67 / 121 := by
  have h : ∀ t : ℝ, (fun t : ℝ => -1 + 3 / 11 * (2 - 2 * t)) t ^ 2 =
      25 / 121 + 60 / 121 * t + 36 / 121 * t ^ 2 := fun t => by ring
  simp_rw [h]; rw [integral_quad]; norm_num

theorem int_V₂ : ∫ t in (1 : ℝ)..2, (fun t : ℝ => 3 / 11 * (2 - 2 * t)) t ^ 2 = 12 / 121 := by
  have h : ∀ t : ℝ, (fun t : ℝ => 3 / 11 * (2 - 2 * t)) t ^ 2 =
      36 / 121 + -72 / 121 * t + 36 / 121 * t ^ 2 := fun t => by ring
  simp_rw [h]; rw [integral_quad]; norm_num

theorem int_Y (a b : ℝ) : ∫ t in a..b, (fun _ : ℝ => (-1 : ℝ)) t ^ 2 = b - a := by
  simp

/-! ### Start and end points -/

theorem start_sph (ε : ℝ) (V₁ V₂ : ℝ → E4) (hV : V₁ 0 = ![0, 1, 0, 0]) {τ t₁ : ℝ} (hτ : 0 < τ)
    (s : ℝ) : surfStartVar Smink sphS (ellE ε) 0 (uStd 0) V₁ V₂ τ t₁ s 0 = sphS (0 + s • uStd 0) := by
  rw [surfStartVar_smink, if_pos hτ.le, hV]
  simp only [lineE, zero_smul, add_zero, zero_div, sub_zero, one_smul, zero_add, sphS_apply, rr]
  ext i
  fin_cases i <;> simp [uStd]

theorem end_sph (ε : ℝ) (V₁ V₂ : ℝ → E4) {τ t₁ b : ℝ} (hτ : τ < t₁) (hb : t₁ < b) (hV : V₂ b = 0)
    (s : ℝ) : surfStartVar Smink sphS (ellE ε) 0 (uStd 0) V₁ V₂ τ t₁ s b =
      normalGeo Smink sphS (ellE ε) 0 b := by
  rw [surfStartVar_smink, if_neg (by linarith), if_neg (by linarith), hV, (normal_ellE ε).2]
  simp

/-! ### Ctl-16 – Ctl-21 -/

/-- **Ctl-16.** -/
theorem ctlSurfaceStartNumbers : CtlSurfaceStartNumbers := by
  have hE : ∀ s, surfStartEnergy Smink sphS ellIn 0 (uStd 0) ctlV₁ ctlV₂ (1 / 2) 1 2 s =
      79 / 242 * s ^ 2 - (-1) * kk s + kk s ^ 2 / (2 * (1 / 2)) := by
    intro s
    rw [ellIn_eq', ctlV₁_eq, ctlV₂_eq, energy_smink (-1) (by norm_num) hd_V₁ hd_V₂ (by fun_prop)
      (by fun_prop) (by norm_num) (by norm_num) (by norm_num) s, int_V₁, int_V₂]
    ring
  have hEf : surfStartEnergy Smink sphS ellIn 0 (uStd 0) ctlV₁ ctlV₂ (1 / 2) 1 2 =
      fun s => 79 / 242 * s ^ 2 - (-1) * kk s + kk s ^ 2 / (2 * (1 / 2)) := funext hE
  refine ⟨fun s _ => ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [ellIn_eq']; exact start_sph (-1) _ _ (by rw [ctlV₁_eq]; simp) (by norm_num) s
  · rw [ellIn_eq']
    exact end_sph (-1) _ _ (by norm_num) (by norm_num) (by rw [ctlV₂_eq]; norm_num) s
  · rw [hE]; simp only [kk]; ring
  · rw [hEf]
    have := d2_formula (79 / 242) (-1) (1 / 2) (by norm_num)
    convert this using 1; norm_num

/-- **Ctl-17.** -/
theorem ctlFocalZeroEnergy : CtlFocalZeroEnergy := by
  have hE : ∀ s, surfStartEnergy Smink sphS ellIn 0 (uStd 0) ctlY ctlY (1 / 4) (1 / 2) 1 s =
      1 / 2 * s ^ 2 - (-1) * kk s + kk s ^ 2 / (2 * (1 / 4)) := by
    intro s
    rw [ellIn_eq', ctlY_eq, energy_smink (-1) (by norm_num) hd_Y hd_Y (by fun_prop)
      (by fun_prop) (by norm_num) (by norm_num) (by norm_num) s, int_Y, int_Y]
    ring
  have hEf : surfStartEnergy Smink sphS ellIn 0 (uStd 0) ctlY ctlY (1 / 4) (1 / 2) 1 =
      fun s => 1 / 2 * s ^ 2 - (-1) * kk s + kk s ^ 2 / (2 * (1 / 4)) := funext hE
  refine ⟨fun s _ => ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [ellIn_eq']; exact start_sph (-1) _ _ (by rw [ctlY_eq]; simp) (by norm_num) s
  · rw [ellIn_eq']
    exact end_sph (-1) _ _ (by norm_num) (by norm_num) (by rw [ctlY_eq]; simp) s
  · rw [hE]; simp only [kk]; ring
  · rw [hEf]
    have := d2_formula (1 / 2) (-1) (1 / 4) (by norm_num)
    convert this using 1; norm_num

/-- **Ctl-18.** -/
theorem ctlOutgoingEnergy : CtlOutgoingEnergy := by
  have hE : ∀ s, surfStartEnergy Smink sphS ellOut 0 (uStd 0) ctlY ctlY (1 / 4) (1 / 2) 1 s =
      1 / 2 * s ^ 2 - 1 * kk s + kk s ^ 2 / (2 * (1 / 4)) := by
    intro s
    rw [ellOut_eq', ctlY_eq, energy_smink 1 (by norm_num) hd_Y hd_Y (by fun_prop)
      (by fun_prop) (by norm_num) (by norm_num) (by norm_num) s, int_Y, int_Y]
    ring
  have hEf : surfStartEnergy Smink sphS ellOut 0 (uStd 0) ctlY ctlY (1 / 4) (1 / 2) 1 =
      fun s => 1 / 2 * s ^ 2 - 1 * kk s + kk s ^ 2 / (2 * (1 / 4)) := funext hE
  refine ⟨fun s _ => ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [ellOut_eq']; exact start_sph 1 _ _ (by rw [ctlY_eq]; simp) (by norm_num) s
  · rw [ellOut_eq']
    exact end_sph 1 _ _ (by norm_num) (by norm_num) (by rw [ctlY_eq]; simp) s
  · rw [hE]; simp only [kk]; ring
  · rw [hEf]
    have := d2_formula (1 / 2) 1 (1 / 4) (by norm_num)
    convert this using 1; norm_num

theorem eta_e1' : Minkowski.eta (![0, 1, 0, 0] : E4) ![0, 1, 0, 0] = 1 := by
  rw [Minkowski.eta_apply]; simp

theorem indexSum_ctl : Smink.indexForm (normalGeo Smink sphS ellIn 0) ctlV₁ 0 1 +
    Smink.indexForm (normalGeo Smink sphS ellIn 0) ctlV₂ 1 2 = 79 / 121 := by
  unfold LorentzSpacetimeC2.indexForm
  rw [ctlV₁_eq, ctlV₂_eq, indexDensity_fsmul _ hd_V₁, indexDensity_fsmul _ hd_V₂, eta_e1']
  have e1 : (fun t : ℝ => (-1 + 3 / 11 * (2 - 2 * t)) ^ 2 * 1) =
      fun t => (25 / 121 + 60 / 121 * t + 36 / 121 * t ^ 2) := by funext t; ring
  have e2 : (fun t : ℝ => (3 / 11 * (2 - 2 * t)) ^ 2 * 1) =
      fun t => (36 / 121 + (-72 / 121) * t + 36 / 121 * t ^ 2) := by funext t; ring
  rw [e1, e2, integral_quad, integral_quad]
  norm_num

theorem chi_in : chiForm Smink sphS ellIn 0 (uStd 0) (uStd 0) = -1 := by
  rw [ellIn_eq', chiForm_ellE]; simp [uStd]

/-- **Ctl-19.** -/
theorem ctlBoundarySign : CtlBoundarySign := by
  have hII : nullSecondFF Smink sphS ellIn 0 (uStd 0) (uStd 0) = 1 := by
    have h := ((weingartenBridge (S := Smink)) 2 sphS ellIn 0
      (by rw [ellIn_eq']; exact prem_ellE (by norm_num))).1 (uStd 0) (uStd 0)
    rw [chi_in] at h
    linarith
  refine ⟨chi_in, hII, indexSum_ctl, ?_, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩
  have h := indexSum_ctl
  unfold surfaceIndex
  rw [chi_in]
  linarith

/-- **Ctl-20.** -/
theorem ctlNaiveEndpoints : CtlNaiveEndpoints := by
  refine ⟨fun s hs v h => ?_, fun s hs _ h => ?_⟩
  · rw [radialVar_smink, ellIn_eq', (normal_ellE (-1)).2, ctlV₁_eq] at h
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp [lineE, sphS_apply, rr] at h1 h2 h3
    rw [← h1, ← h2] at h3
    have hsq : Real.sqrt (1 - s ^ 2 - 0 ^ 2) = 1 := h3.symm
    by_cases hn : 0 ≤ 1 - s ^ 2 - 0 ^ 2
    · have := Real.sqrt_eq_one.1 hsq
      apply hs
      nlinarith [sq_nonneg s]
    · rw [Real.sqrt_eq_zero'.2 (le_of_lt (not_le.1 hn))] at hsq
      norm_num at hsq
  · rw [ellIn_eq', (normalVar_ellE (-1) (uStd 0) s).2, (normal_ellE (-1)).2] at h
    have h1 := congrFun h 1
    simp [lineE, ellE, sphS_apply, uStd] at h1
    apply hs
    linarith

/-- **Ctl-21.** -/
theorem ctlJunctionMismatch : CtlJunctionMismatch := by
  intro V₁ V₂ t₁ s hV hs h
  rw [radialVar_smink, radialVar_smink] at h
  have h' : s • V₁ t₁ = s • V₂ t₁ := add_left_cancel h
  exact hV (smul_right_injective E4 hs h')

/-- **Post-review discrimination control** (review finding L1; not a C1 target): by uniqueness of
the derivative, the actual `E″(0)` of the Ctl-16 family is **not** the wrong-sign value `I − χ`,
not `I` (no boundary term), and not the doubled value `2(I + χ)`. -/
theorem ctlSignNormDiscrimination :
    ¬ HasDerivAt (deriv (surfStartEnergy Smink sphS ellIn 0 (uStd 0) ctlV₁ ctlV₂ (1 / 2) 1 2))
        (79 / 121 - (-1)) 0 ∧
    ¬ HasDerivAt (deriv (surfStartEnergy Smink sphS ellIn 0 (uStd 0) ctlV₁ ctlV₂ (1 / 2) 1 2))
        (79 / 121) 0 ∧
    ¬ HasDerivAt (deriv (surfStartEnergy Smink sphS ellIn 0 (uStd 0) ctlV₁ ctlV₂ (1 / 2) 1 2))
        (2 * (79 / 121 + -1)) 0 := by
  have h := ctlSurfaceStartNumbers.2
  refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_⟩ <;>
  · have := h'.unique h
    norm_num at this

end SG35Spec

end SingularityLab.Geometry
