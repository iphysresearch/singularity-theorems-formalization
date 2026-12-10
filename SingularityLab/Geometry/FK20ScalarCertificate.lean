-- Promoted FK analytic candidate; kernel acceptance is recorded separately.
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
Production proof layer. Generic scalar proof candidates for root-only promotion.
These lemmas derive the finite-test upper estimate from actual integrals,
an actual trial QEI, actual past lower bound and actual norm identities.
No focal-point conclusion, singularity theorem, or desired J-bound is
assumed as a structure field.

The original smooth-test QEI -> W0^m Beta-trial approximation theorem and
the all-m Beta norm identities are NOT proved by this file. They are
explicit analytic instantiation obligations, described in the companion
ordinary-mathematics review. The conditional algebra below is complete.
-/
set_option autoImplicit false
noncomputable section

namespace SingularityLab.FK20Scalar
open Set MeasureTheory

noncomputable def printedPastCap (p : ℝ → ℝ) (v t : ℝ) : ℝ := p (-t / v)
noncomputable def repairedPastCap (p : ℝ → ℝ) (v t : ℝ) : ℝ := p (1 + t / v)

/-- Literal endpoint check of printed Eq63 versus its required join values.
The original Beta polynomial has p(0)=0,p(1)=1. The printed cap reverses
the values needed to join zero at -v and the future test value one at 0. -/
theorem printed_past_cap_endpoint_values {p : ℝ → ℝ} {v : ℝ}
    (hv : v ≠ 0) (hp0 : p 0 = 0) (hp1 : p 1 = 1) :
    printedPastCap p v (-v) = 1 ∧ printedPastCap p v 0 = 0 := by
  simp [printedPastCap, hv, hp0, hp1]

theorem repaired_past_cap_endpoint_values {p : ℝ → ℝ} {v : ℝ}
    (hv : v ≠ 0) (hp0 : p 0 = 0) (hp1 : p 1 = 1) :
    repairedPastCap p v (-v) = 0 ∧ repairedPastCap p v 0 = 1 := by
  simp [repairedPastCap, hv, hp0, hp1]

/-- The corrected affine argument preserves the exact original L2 norm.
Thus this local repair does not change the coefficient A_m*v in Eq65. -/
theorem repaired_past_cap_L2 (p : ℝ → ℝ) {v : ℝ} (hv : 0 < v) :
    (∫ t in -v..(0 : ℝ), repairedPastCap p v t ^ 2) =
      v * (∫ t in (0 : ℝ)..1, p t ^ 2) := by
  have h := intervalIntegral.integral_comp_add_mul
    (f := fun x : ℝ => p x ^ 2) (a := -v) (b := (0 : ℝ))
    (c := v⁻¹) (inv_ne_zero hv.ne') (1 : ℝ)
  simpa [repairedPastCap, div_eq_mul_inv, mul_comm, hv.ne', smul_eq_mul] using h

theorem repaired_past_cap_eq_reflection (p : ℝ → ℝ) {v : ℝ} (hv : v ≠ 0) :
    repairedPastCap p v = fun t => printedPastCap p v (-v - t) := by
  funext t
  unfold repairedPastCap printedPastCap
  congr 1
  field_simp [hv]
  ring

/-- Exact preservation of EVERY derivative-square norm under this repair,
in particular orders 0 and m giving the original A_m and C_m factors.
This is an actual affine-reflection calculation, not a supplied norm field. -/
theorem repaired_past_cap_derivative_L2_preserved (p : ℝ → ℝ)
    (m : ℕ) {v : ℝ} (hv : v ≠ 0) :
    (∫ t in -v..(0 : ℝ), iteratedDeriv m (repairedPastCap p v) t ^ 2) =
      ∫ t in -v..(0 : ℝ), iteratedDeriv m (printedPastCap p v) t ^ 2 := by
  rw [repaired_past_cap_eq_reflection p hv,
    iteratedDeriv_comp_const_sub m (printedPastCap p v) (-v)]
  have hsign : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm m 2, pow_mul]
    norm_num
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, hsign, one_mul]
  simpa using intervalIntegral.integral_comp_sub_left
    (f := fun t : ℝ => iteratedDeriv m (printedPastCap p v) t ^ 2)
    (a := -v) (b := (0 : ℝ)) (-v)

noncomputable def J (rho f : ℝ → ℝ) (tau : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..tau, 3 * deriv f t ^ 2 + rho t * f t ^ 2

noncomputable def A (m : ℕ) : ℝ :=
  1 / 2 - (Nat.factorial (2 * m) : ℝ) ^ 4 /
    (4 * (Nat.factorial (4 * m) : ℝ) * (Nat.factorial m : ℝ) ^ 4)

noncomputable def B (m : ℕ) : ℝ :=
  ((Nat.factorial (2 * m - 2) : ℝ) ^ 2 *
    (Nat.factorial (2 * m - 1) : ℝ) ^ 2) /
    ((Nat.factorial (4 * m - 3) : ℝ) *
      (Nat.factorial (m - 1) : ℝ) ^ 4)

noncomputable def C (m : ℕ) : ℝ :=
  ((Nat.factorial (2 * m - 2) : ℝ) *
    (Nat.factorial (2 * m - 1) : ℝ)) /
    (Nat.factorial (m - 1) : ℝ) ^ 2

noncomputable def hatL1 (m : ℕ) (Qm Q0 u : ℝ) : ℝ :=
  Qm * C m / u ^ (2 * m - 1) + 3 * B m / u + A m * Q0 * u

noncomputable def hatL2 (m : ℕ) (Qm Q0 rhoMin v : ℝ) : ℝ :=
  Qm * C m / v ^ (2 * m - 1) + A m * (Q0 - rhoMin) * v

theorem constants_m1 : A 1 = 1 / 3 ∧ B 1 = 1 ∧ C 1 = 1 := by
  norm_num [A, B, C, Nat.factorial]

theorem constants_m2 : A 2 = 13 / 35 ∧ B 2 = 6 / 5 ∧ C 2 = 12 := by
  norm_num [A, B, C, Nat.factorial]

theorem B_pos (m : ℕ) : 0 < B m := by
  have hf (k : ℕ) : (0 : ℝ) < (Nat.factorial k : ℝ) := by
    exact_mod_cast Nat.factorial_pos k
  unfold B
  positivity

theorem C_pos (m : ℕ) : 0 < C m := by
  have hf (k : ℕ) : (0 : ℝ) < (Nat.factorial k : ℝ) := by
    exact_mod_cast Nat.factorial_pos k
  unfold C
  positivity

/-- Strict positivity uses only continuous potential rho*f^2 and f(0)=1.
The derivative energy is explicitly required to be finite/integrable.
No assertion promotes an arbitrary continuous function to a C1 function. -/
theorem boundary_J_pos {rho f : ℝ → ℝ} {tau : ℝ}
    (htau : 0 < tau)
    (hrho : ContinuousOn rho (Icc 0 tau))
    (hrhoPos : ∀ t ∈ Icc 0 tau, 0 < rho t)
    (hf : ContinuousOn f (Icc 0 tau))
    (hf0 : f 0 = 1)
    (henergy : IntervalIntegrable (fun t => deriv f t ^ 2) volume 0 tau) :
    0 < J rho f tau := by
  have hpcont : ContinuousOn (fun t => rho t * f t ^ 2) (Icc 0 tau) :=
    hrho.mul (hf.pow 2)
  have hpotential : 0 < ∫ t in (0 : ℝ)..tau, rho t * f t ^ 2 := by
    apply intervalIntegral.integral_pos htau hpcont
    · intro t ht
      exact mul_nonneg (hrhoPos t (Ioc_subset_Icc_self ht)).le (sq_nonneg _)
    · refine ⟨0, left_mem_Icc.mpr htau.le, ?_⟩
      simpa only [hf0, one_pow, mul_one] using
        hrhoPos 0 (left_mem_Icc.mpr htau.le)
  have hkinetic : 0 ≤ ∫ t in (0 : ℝ)..tau, 3 * deriv f t ^ 2 :=
    intervalIntegral.integral_nonneg htau.le fun t _ =>
      mul_nonneg (by norm_num) (sq_nonneg _)
  unfold J
  rw [intervalIntegral.integral_add (henergy.const_mul 3)
    (hpcont.intervalIntegrable_of_Icc (μ:=volume) htau.le)]
  linarith

/-- The same strict positivity therefore holds for every finite-energy
continuous boundary test f(0)=1, f(tau)=0. The second endpoint is part of
the original admissible class; positivity already follows from the first. -/
theorem every_boundary_test_J_pos {rho : ℝ → ℝ} {tau : ℝ}
    (htau : 0 < tau)
    (hrho : ContinuousOn rho (Icc 0 tau))
    (hrhoPos : ∀ t ∈ Icc 0 tau, 0 < rho t) :
    ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 tau) →
      f 0 = 1 → f tau = 0 →
      IntervalIntegrable (fun t => deriv f t ^ 2) volume 0 tau →
      0 < J rho f tau := by
  intro f hf hf0 _ henergy
  exact boundary_J_pos htau hrho hrhoPos hf hf0 henergy

/-- Raising the original line-dependent constants to uniform constants
preserves the actual QEI because both actual squared norms are nonnegative. -/
theorem qei_mono_constants (rho F : ℝ → ℝ) (m : ℕ)
    {tau tau0 qm q0 Qm Q0 : ℝ}
    (hab : -tau0 ≤ tau) (hqm : qm ≤ Qm) (hq0 : q0 ≤ Q0)
    (hQEI :
      (∫ t in -tau0..tau, rho t * F t ^ 2) ≤
        qm * (∫ t in -tau0..tau, iteratedDeriv m F t ^ 2) +
        q0 * (∫ t in -tau0..tau, F t ^ 2)) :
    (∫ t in -tau0..tau, rho t * F t ^ 2) ≤
      Qm * (∫ t in -tau0..tau, iteratedDeriv m F t ^ 2) +
      Q0 * (∫ t in -tau0..tau, F t ^ 2) := by
  have hd : 0 ≤ ∫ t in -tau0..tau, iteratedDeriv m F t ^ 2 :=
    intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  have hF : 0 ≤ ∫ t in -tau0..tau, F t ^ 2 :=
    intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_right hqm hd
  have h2 := mul_le_mul_of_nonneg_right hq0 hF
  linarith

/-- Original Lemma4.3's scalar estimate BEFORE taking minima.
All four norm identities refer to actual functions and actual derivatives.
rhoExt is the density on a genuine extended geodesic when this lemma is
instantiated geometrically; future agreement must be proved from that
same geodesic. No unrelated past density may be substituted. -/
theorem scenario2_trial_upper_bound
    (rho rhoExt f F : ℝ → ℝ) (m : ℕ)
    (tau tau0 u v Qm Q0 rhoMin : ℝ)
    (htau : 0 < tau) (htau0 : 0 < tau0)
    (hrho : ContinuousOn rho (Icc 0 tau))
    (hrhoExt : ContinuousOn rhoExt (Icc (-tau0) tau))
    (hf : ContinuousOn f (Icc 0 tau))
    (hF : ContinuousOn F (Icc (-tau0) tau))
    (hfuture : EqOn F f (Icc 0 tau))
    (hdensity : EqOn rhoExt rho (Icc 0 tau))
    (henergy : IntervalIntegrable (fun t => deriv f t ^ 2) volume 0 tau)
    (hpastLower : ∀ t ∈ Icc (-tau0) 0, rhoMin ≤ rhoExt t)
    (hQEI :
      (∫ t in -tau0..tau, rhoExt t * F t ^ 2) ≤
        Qm * (∫ t in -tau0..tau, iteratedDeriv m F t ^ 2) +
        Q0 * (∫ t in -tau0..tau, F t ^ 2))
    (hdfNorm : (∫ t in (0 : ℝ)..tau, deriv f t ^ 2) = B m / u)
    (hFmNorm : (∫ t in -tau0..tau, iteratedDeriv m F t ^ 2) =
      C m / u ^ (2 * m - 1) + C m / v ^ (2 * m - 1))
    (hFNorm : (∫ t in -tau0..tau, F t ^ 2) = A m * (u + v))
    (hpastFNorm : (∫ t in -tau0..(0 : ℝ), F t ^ 2) = A m * v) :
    J rho f tau ≤ hatL1 m Qm Q0 u + hatL2 m Qm Q0 rhoMin v := by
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
      rhoMin * A m * v ≤ ∫ t in -tau0..(0 : ℝ), rhoExt t * F t ^ 2 := by
    have hle := intervalIntegral.integral_mono_on
      (show -tau0 ≤ (0 : ℝ) by linarith)
      ((((hF.mono hsubPast).pow 2).const_mul rhoMin).intervalIntegrable_of_Icc (μ:=volume)
        (show -tau0 ≤ (0 : ℝ) by linarith))
      hPastInt
      (fun t ht => mul_le_mul_of_nonneg_right (hpastLower t ht) (sq_nonneg _))
    rw [intervalIntegral.integral_const_mul] at hle
    change rhoMin * (∫ t in -tau0..0,F t^2) ≤ ∫ t in -tau0..0,rhoExt t * F t^2 at hle
    rw [hpastFNorm] at hle
    nlinarith
  have hkin :
      J rho f tau = 3 * (B m / u) +
        (∫ t in (0 : ℝ)..tau, rho t * f t ^ 2) := by
    unfold J
    rw [intervalIntegral.integral_add (f := fun t => 3 * deriv f t^2)
      (g := fun t => rho t * f t^2) (henergy.const_mul 3)
      ((hrho.mul (hf.pow 2)).intervalIntegrable_of_Icc (μ:=volume) htau.le),
      intervalIntegral.integral_const_mul, hdfNorm]
  rw [hFmNorm, hFNorm, hsplit] at hQEI
  rw [hkin]
  unfold hatL1 hatL2
  simp only [div_eq_mul_inv] at hQEI ⊢
  nlinarith

/-- Therefore these exact QEI/norm/past data force a STRICTLY positive
original trial threshold. This is derived from J, not a sign guess about L2. -/
theorem scenario2_trial_threshold_pos
    (rho rhoExt f F : ℝ → ℝ) (m : ℕ)
    (tau tau0 u v Qm Q0 rhoMin : ℝ)
    (htau : 0 < tau) (htau0 : 0 < tau0)
    (hrho : ContinuousOn rho (Icc 0 tau))
    (hrhoPos : ∀ t ∈ Icc 0 tau, 0 < rho t)
    (hrhoExt : ContinuousOn rhoExt (Icc (-tau0) tau))
    (hf : ContinuousOn f (Icc 0 tau)) (hf0 : f 0 = 1)
    (hF : ContinuousOn F (Icc (-tau0) tau))
    (hfuture : EqOn F f (Icc 0 tau))
    (hdensity : EqOn rhoExt rho (Icc 0 tau))
    (henergy : IntervalIntegrable (fun t => deriv f t ^ 2) volume 0 tau)
    (hpastLower : ∀ t ∈ Icc (-tau0) 0, rhoMin ≤ rhoExt t)
    (hQEI :
      (∫ t in -tau0..tau, rhoExt t * F t ^ 2) ≤
        Qm * (∫ t in -tau0..tau, iteratedDeriv m F t ^ 2) +
        Q0 * (∫ t in -tau0..tau, F t ^ 2))
    (hdfNorm : (∫ t in (0 : ℝ)..tau, deriv f t ^ 2) = B m / u)
    (hFmNorm : (∫ t in -tau0..tau, iteratedDeriv m F t ^ 2) =
      C m / u ^ (2 * m - 1) + C m / v ^ (2 * m - 1))
    (hFNorm : (∫ t in -tau0..tau, F t ^ 2) = A m * (u + v))
    (hpastFNorm : (∫ t in -tau0..(0 : ℝ), F t ^ 2) = A m * v) :
    0 < hatL1 m Qm Q0 u + hatL2 m Qm Q0 rhoMin v := by
  exact lt_of_lt_of_le (boundary_J_pos htau hrho hrhoPos hf hf0 henergy)
    (scenario2_trial_upper_bound rho rhoExt f F m tau tau0 u v Qm Q0 rhoMin
      htau htau0 hrho hrhoExt hf hF hfuture hdensity henergy hpastLower hQEI
      hdfNorm hFmNorm hFNorm hpastFNorm)

/-- A precise impossible raw certificate. The only inequality on the
extended density is the original trial QEI; J<=0 is not supplied. -/
theorem scenario2_no_nonpositive_trial_certificate
    (rho rhoExt : ℝ → ℝ) (m : ℕ)
    (tau tau0 u v Qm Q0 rhoMin : ℝ)
    (htau : 0 < tau) (htau0 : 0 < tau0)
    (hrho : ContinuousOn rho (Icc 0 tau))
    (hrhoPos : ∀ t ∈ Icc 0 tau, 0 < rho t)
    (hrhoExt : ContinuousOn rhoExt (Icc (-tau0) tau))
    (hdensity : EqOn rhoExt rho (Icc 0 tau))
    (hpastLower : ∀ t ∈ Icc (-tau0) 0, rhoMin ≤ rhoExt t)
    (hthreshold : hatL1 m Qm Q0 u + hatL2 m Qm Q0 rhoMin v ≤ 0) :
    ¬ ∃ f F : ℝ → ℝ,
      ContinuousOn f (Icc 0 tau) ∧ f 0 = 1 ∧ f tau = 0 ∧
      ContinuousOn F (Icc (-tau0) tau) ∧ EqOn F f (Icc 0 tau) ∧
      IntervalIntegrable (fun t => deriv f t ^ 2) volume 0 tau ∧
      ((∫ t in -tau0..tau, rhoExt t * F t ^ 2) ≤
        Qm * (∫ t in -tau0..tau, iteratedDeriv m F t ^ 2) +
        Q0 * (∫ t in -tau0..tau, F t ^ 2)) ∧
      ((∫ t in (0 : ℝ)..tau, deriv f t ^ 2) = B m / u) ∧
      ((∫ t in -tau0..tau, iteratedDeriv m F t ^ 2) =
        C m / u ^ (2 * m - 1) + C m / v ^ (2 * m - 1)) ∧
      ((∫ t in -tau0..tau, F t ^ 2) = A m * (u + v)) ∧
      ((∫ t in -tau0..(0 : ℝ), F t ^ 2) = A m * v) := by
  rintro ⟨f, F, hf, hf0, _, hF, hfuture, henergy, hQEI, hdf, hFm, hFn, hpn⟩
  have hp := scenario2_trial_threshold_pos rho rhoExt f F m tau tau0 u v Qm Q0 rhoMin
    htau htau0 hrho hrhoPos hrhoExt hf hf0 hF hfuture hdensity henergy hpastLower
    hQEI hdf hFm hFn hpn
  linarith

/-- FK20 Scenario1 and FK21 Thm5.1(ii) require a nonpositive initial
upper bound. A single positive initial value contradicts that exact premise. -/
theorem no_nonpositive_initial_upper_bound {rho : ℝ → ℝ}
    (hzero : 0 < rho 0) :
    ¬ ∃ rho0 : ℝ, rho0 ≤ 0 ∧
      ∃ tau0 : ℝ, 0 < tau0 ∧ ∀ t ∈ Icc 0 tau0, rho t ≤ rho0 := by
  rintro ⟨rho0, hnonpos, tau0, htau0, hupper⟩
  have h0 := hupper 0 (left_mem_Icc.mpr htau0.le)
  linarith

end SingularityLab.FK20Scalar
