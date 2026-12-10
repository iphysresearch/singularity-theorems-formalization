-- Promoted FK analytic candidate; kernel acceptance is recorded separately.
import SingularityLab.Geometry.FK20ScalarCertificate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
Production proof layer. Root-only promotion candidate; the first import is the
intended name of the earlier frozen scalar certificate notes.

Sharp positivity is derived from an actual FTC identity. Absolutely
continuous and C1 consumers use Mathlib's actual regularity definitions.
Mere continuity plus integrability of the classical derivative squared
does not imply FTC, and is never used to infer it here.

The lower margin removes the need for attained minima. The raw QEI cost
below consists of actual integrals, not a supplied J-bound or focal field.
-/
set_option autoImplicit false
noncomputable section

namespace SingularityLab.FK20Scalar
open Set MeasureTheory

/-- Sharp Cauchy--Schwarz in the needed normalization, proved by integrating
the nonnegative variance (d+1/tau)^2. -/
theorem derivative_energy_ge_inv_length {d : ℝ → ℝ} {tau : ℝ}
    (htau : 0 < tau)
    (hd : IntervalIntegrable d volume 0 tau)
    (hd2 : IntervalIntegrable (fun t => d t ^ 2) volume 0 tau)
    (hFTC : (∫ t in (0 : ℝ)..tau, d t) = -1) :
    1 / tau ≤ ∫ t in (0 : ℝ)..tau, d t ^ 2 := by
  have hvar : 0 ≤ ∫ t in (0 : ℝ)..tau, (d t + 1 / tau) ^ 2 :=
    intervalIntegral.integral_nonneg htau.le fun t _ => sq_nonneg _
  have heq : (fun t : ℝ => (d t + 1 / tau) ^ 2) =
      fun t => (d t ^ 2 + (2 / tau) * d t) + (1 / tau) ^ 2 := by
    funext t
    ring
  rw [heq, intervalIntegral.integral_add
    (hd2.add (hd.const_mul (2 / tau))) intervalIntegrable_const,
    intervalIntegral.integral_add hd2 (hd.const_mul (2 / tau)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hFTC] at hvar
  simp only [sub_zero, smul_eq_mul] at hvar
  have hi : tau * (1 / tau) = 1 := by field_simp [htau.ne']
  have hi2 : tau ^ 2 * (1 / tau) ^ 2 = 1 := by
    field_simp [htau.ne']
  apply (div_le_iff₀ htau).2
  simp only [div_eq_mul_inv] at hvar hi hi2 ⊢
  nlinarith [mul_nonneg htau.le hvar]

theorem boundary_J_ge_three_div_length_of_FTC
    {rho f : ℝ → ℝ} {tau : ℝ}
    (htau : 0 < tau)
    (hf0 : f 0 = 1) (hft : f tau = 0)
    (hd : IntervalIntegrable (deriv f) volume 0 tau)
    (hd2 : IntervalIntegrable (fun t => deriv f t ^ 2) volume 0 tau)
    (hpot : IntervalIntegrable (fun t => rho t * f t ^ 2) volume 0 tau)
    (hrho : ∀ t ∈ Icc 0 tau, 0 ≤ rho t)
    (hFTC : (∫ t in (0 : ℝ)..tau, deriv f t) = f tau - f 0) :
    3 / tau ≤ J rho f tau := by
  have hmean : (∫ t in (0 : ℝ)..tau, deriv f t) = -1 := by
    simpa only [hf0, hft, zero_sub] using hFTC
  have he := derivative_energy_ge_inv_length htau hd hd2 hmean
  have hp : 0 ≤ ∫ t in (0 : ℝ)..tau, rho t * f t ^ 2 :=
    intervalIntegral.integral_nonneg htau.le fun t ht =>
      mul_nonneg (hrho t ht) (sq_nonneg _)
  unfold J
  rw [intervalIntegral.integral_add (hd2.const_mul 3) hpot,
    intervalIntegral.integral_const_mul]
  simp only [div_eq_mul_inv,one_mul] at he ⊢
  linarith

/-- Actual absolute continuity supplies FTC and derivative integrability.
Only the finite squared-derivative energy remains a separate H1 input. -/
theorem boundary_J_ge_three_div_length
    {rho f : ℝ → ℝ} {tau : ℝ}
    (htau : 0 < tau)
    (hf : AbsolutelyContinuousOnInterval f 0 tau)
    (hf0 : f 0 = 1) (hft : f tau = 0)
    (hd2 : IntervalIntegrable (fun t => deriv f t ^ 2) volume 0 tau)
    (hpot : IntervalIntegrable (fun t => rho t * f t ^ 2) volume 0 tau)
    (hrho : ∀ t ∈ Icc 0 tau, 0 ≤ rho t) :
    3 / tau ≤ J rho f tau :=
  boundary_J_ge_three_div_length_of_FTC htau hf0 hft
    hf.intervalIntegrable_deriv hd2 hpot hrho hf.integral_deriv_eq_sub

theorem boundary_J_ge_three_div_length_of_C1
    {rho f : ℝ → ℝ} {tau : ℝ}
    (htau : 0 < tau)
    (hf : ContDiffOn ℝ 1 f (uIcc 0 tau))
    (hf0 : f 0 = 1) (hft : f tau = 0)
    (hd2 : IntervalIntegrable (fun t => deriv f t ^ 2) volume 0 tau)
    (hpot : IntervalIntegrable (fun t => rho t * f t ^ 2) volume 0 tau)
    (hrho : ∀ t ∈ Icc 0 tau, 0 ≤ rho t) :
    3 / tau ≤ J rho f tau :=
  boundary_J_ge_three_div_length htau hf.absolutelyContinuousOnInterval
    hf0 hft hd2 hpot hrho

/-- A fixed positive lower margin passes to the sum of two true infima.
No existence of minimizers, derivative of a threshold, or closed-form
minimum is needed. Pointwise lower bounds also ensure boundedness below. -/
theorem margin_le_sum_csInf {A B : Set ℝ} {delta : ℝ}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hbound : ∀ a ∈ A, ∀ b ∈ B, delta ≤ a + b) :
    delta ≤ sInf A + sInf B := by
  have hBnd : ∀ a ∈ A, delta - a ≤ sInf B := by
    intro a ha
    exact le_csInf hB fun b hb => by linarith [hbound a ha b hb]
  have hAInf : delta - sInf B ≤ sInf A :=
    le_csInf hA fun a ha => by linarith [hBnd a ha]
  linarith

theorem margin_le_sum_inf_image
    {U V : Set ℝ} {a b : ℝ → ℝ} {delta : ℝ}
    (hU : U.Nonempty) (hV : V.Nonempty)
    (hbound : ∀ u ∈ U, ∀ v ∈ V, delta ≤ a u + b v) :
    delta ≤ sInf (a '' U) + sInf (b '' V) := by
  apply margin_le_sum_csInf (hU.image a) (hV.image b)
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  exact hbound u hu v hv

/-- This form allows arbitrarily small independent approximation errors,
e.g. smooth Sobolev approximants and approximate minimizing parameters. -/
theorem margin_of_all_positive_errors {delta L : ℝ}
    (h : ∀ e : ℝ, 0 < e → delta ≤ L + e) : delta ≤ L := by
  by_contra hn
  have hlt : L < delta := lt_of_not_ge hn
  have he : 0 < (delta - L) / 2 := by linarith
  have hb := h ((delta - L) / 2) he
  linarith

/-- Concrete smooth-approximation interface. The convergence hypotheses
are actual scalar integrals of the actual target F and its actual jets.
No undefined Sobolev regularity or desired trial-QEI conclusion is a field.
Constructing a suitable approximating sequence is a separate task. -/
theorem qei_of_actual_integral_limits
    (rho F : ℝ → ℝ) (Fseq : ℕ → ℝ → ℝ) (m : ℕ)
    (a b Qm Q0 : ℝ)
    (hQEI : ∀ n : ℕ,
      (∫ t in a..b, rho t * Fseq n t ^ 2) ≤
        Qm * (∫ t in a..b, iteratedDeriv m (Fseq n) t ^ 2) +
        Q0 * (∫ t in a..b, Fseq n t ^ 2))
    (hPotential : Filter.Tendsto
      (fun n : ℕ => ∫ t in a..b, rho t * Fseq n t ^ 2) Filter.atTop
      (nhds (∫ t in a..b, rho t * F t ^ 2)))
    (hM : Filter.Tendsto
      (fun n : ℕ => ∫ t in a..b, iteratedDeriv m (Fseq n) t ^ 2) Filter.atTop
      (nhds (∫ t in a..b, iteratedDeriv m F t ^ 2)))
    (hZero : Filter.Tendsto
      (fun n : ℕ => ∫ t in a..b, Fseq n t ^ 2) Filter.atTop
      (nhds (∫ t in a..b, F t ^ 2))) :
    (∫ t in a..b, rho t * F t ^ 2) ≤
      Qm * (∫ t in a..b, iteratedDeriv m F t ^ 2) +
      Q0 * (∫ t in a..b, F t ^ 2) :=
  le_of_tendsto_of_tendsto hPotential
    ((tendsto_const_nhds.mul hM).add (tendsto_const_nhds.mul hZero))
    (Filter.Eventually.of_forall hQEI)

noncomputable def rawScenario2Cost
    (f F : ℝ → ℝ) (m : ℕ) (tau tau0 Qm Q0 rhoMin : ℝ) : ℝ :=
  3 * (∫ t in (0 : ℝ)..tau, deriv f t ^ 2) +
    Qm * (∫ t in -tau0..tau, iteratedDeriv m F t ^ 2) +
    Q0 * (∫ t in -tau0..tau, F t ^ 2) -
    rhoMin * (∫ t in -tau0..(0 : ℝ), F t ^ 2)

/-- Geometrically, rhoExt must come from a genuine extension of the SAME
normal. Future agreement is explicit. The result consumes only actual
function norms, never a prepackaged Lemma4.3 estimate or focal point. -/
theorem raw_scenario2_cost_ge_three_div_length
    (rho rhoExt f F : ℝ → ℝ) (m : ℕ)
    (tau tau0 Qm Q0 rhoMin : ℝ)
    (htau : 0 < tau) (htau0 : 0 < tau0)
    (hrho : ContinuousOn rho (Icc 0 tau))
    (hrhoNonneg : ∀ t ∈ Icc 0 tau, 0 ≤ rho t)
    (hrhoExt : ContinuousOn rhoExt (Icc (-tau0) tau))
    (hf : AbsolutelyContinuousOnInterval f 0 tau)
    (hf0 : f 0 = 1) (hft : f tau = 0)
    (hF : ContinuousOn F (Icc (-tau0) tau))
    (hfuture : EqOn F f (Icc 0 tau))
    (hdensity : EqOn rhoExt rho (Icc 0 tau))
    (henergy : IntervalIntegrable (fun t => deriv f t ^ 2) volume 0 tau)
    (hpastLower : ∀ t ∈ Icc (-tau0) 0, rhoMin ≤ rhoExt t)
    (hQEI :
      (∫ t in -tau0..tau, rhoExt t * F t ^ 2) ≤
        Qm * (∫ t in -tau0..tau, iteratedDeriv m F t ^ 2) +
        Q0 * (∫ t in -tau0..tau, F t ^ 2)) :
    3 / tau ≤ rawScenario2Cost f F m tau tau0 Qm Q0 rhoMin := by
  have hfcont : ContinuousOn f (Icc 0 tau) := by
    simpa only [uIcc_of_le htau.le] using hf.continuousOn
  have hpot : IntervalIntegrable (fun t => rho t * f t^2) volume 0 tau :=
    (hrho.mul (hfcont.pow 2)).intervalIntegrable_of_Icc (μ:=volume) htau.le
  have hsharp := boundary_J_ge_three_div_length htau hf hf0 hft henergy hpot hrhoNonneg
  have hsubPast : Icc (-tau0) 0 ⊆ Icc (-tau0) tau :=
    Icc_subset_Icc le_rfl htau.le
  have hsubFuture : Icc (0 : ℝ) tau ⊆ Icc (-tau0) tau :=
    Icc_subset_Icc (by linarith) le_rfl
  have hrc : ContinuousOn (fun t => rhoExt t * F t ^ 2) (Icc (-tau0) tau) :=
    hrhoExt.mul (hF.pow 2)
  have hPastInt : IntervalIntegrable (fun t => rhoExt t * F t^2) volume (-tau0) 0 := (hrc.mono hsubPast).intervalIntegrable_of_Icc (μ:=volume)
    (show -tau0 ≤ (0 : ℝ) by linarith)
  have hFutureInt : IntervalIntegrable (fun t => rhoExt t * F t^2) volume 0 tau := (hrc.mono hsubFuture).intervalIntegrable_of_Icc (μ:=volume) htau.le
  have hsplit :
      (∫ t in -tau0..tau, rhoExt t * F t ^ 2) =
        (∫ t in -tau0..(0 : ℝ), rhoExt t * F t ^ 2) +
        (∫ t in (0 : ℝ)..tau, rho t * f t ^ 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hPastInt hFutureInt]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le htau.le] at ht
    dsimp only
    rw [hfuture ht, hdensity ht]
  have hpast :
      rhoMin * (∫ t in -tau0..(0 : ℝ), F t ^ 2) ≤
        ∫ t in -tau0..(0 : ℝ), rhoExt t * F t ^ 2 := by
    have hle := intervalIntegral.integral_mono_on
      (show -tau0 ≤ (0 : ℝ) by linarith)
      ((((hF.mono hsubPast).pow 2).const_mul rhoMin).intervalIntegrable_of_Icc (μ:=volume)
        (show -tau0 ≤ (0 : ℝ) by linarith))
      hPastInt
      (fun t ht => mul_le_mul_of_nonneg_right (hpastLower t ht) (sq_nonneg _))
    rwa [intervalIntegral.integral_const_mul] at hle
  have hkin :
      J rho f tau = 3 * (∫ t in (0 : ℝ)..tau, deriv f t ^ 2) +
        (∫ t in (0 : ℝ)..tau, rho t * f t ^ 2) := by
    unfold J
    rw [intervalIntegral.integral_add (henergy.const_mul 3) hpot,
      intervalIntegral.integral_const_mul]
  rw [hsplit] at hQEI
  unfold rawScenario2Cost
  rw [hkin] at hsharp
  linarith

/-- An explicit norm-cost budget can have arbitrarily small error without
losing the sharp margin. The statement has no minimizer assumption. -/
theorem no_nonpositive_limit_cost {tau L : ℝ} (htau : 0 < tau)
    (hlimit : ∀ e : ℝ, 0 < e →
      ∃ cost : ℝ, 3 / tau ≤ cost ∧ cost ≤ L + e)
    (hL : L ≤ 0) : False := by
  have hm : 3 / tau ≤ L := margin_of_all_positive_errors fun e he => by
    obtain ⟨cost, hlow, hupp⟩ := hlimit e he
    exact hlow.trans hupp
  have hp : 0 < 3 / tau := div_pos (by norm_num) htau
  linarith

end SingularityLab.FK20Scalar
