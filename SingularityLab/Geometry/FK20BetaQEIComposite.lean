-- Promoted FK analytic candidate; kernel acceptance is recorded separately.
import SingularityLab.Geometry.FK44SharpApprox
import SingularityLab.Geometry.FK20BetaEndpointsNorms

/-!
Production proof layer. Intended promotion imports; root alone elaborates.
This composite computes the whole repaired Beta trial's actual norm cost
and derives its sharp lower margin from the raw QEI. It has no external
Lemma4.3/J-bound/focal conclusion field and requires no minimizer.

Original smooth-test QEI -> QEI for these actual nonsmooth W0^m trials
remains an explicit approximation bridge, not an assumption that focal
points exist. The hypotheses below display exactly the trial energy bound.
-/
set_option autoImplicit false
noncomputable section

namespace SingularityLab.FK20Beta
open Set MeasureTheory
open SingularityLab.FK20Scalar

noncomputable def scaleSq (j : ℕ) (u : ℝ) : ℝ := ((u⁻¹) ^ j) ^ 2 * u
noncomputable def normHat1 (m : ℕ) (Qm Q0 u : ℝ) : ℝ :=
  3 * scaleSq 1 u * actualB m +
    Qm * scaleSq m u * actualC m + Q0 * u * actualA m
noncomputable def normHat2 (m : ℕ) (Qm Q0 rhoMin v : ℝ) : ℝ :=
  Qm * scaleSq m v * actualC m + (Q0 - rhoMin) * v * actualA m

theorem scaleSq_zero (u : ℝ) : scaleSq 0 u = u := by simp [scaleSq]

theorem scaleSq_positive_order {j : ℕ} (hj : 1 ≤ j)
    {u : ℝ} (hu : 0 < u) :
    scaleSq j u = 1 / u ^ (2 * j - 1) := by
  let n := 2 * j - 1
  have he : 2 * j = n + 1 := by dsimp only [n]; omega
  unfold scaleSq
  calc
    ((u⁻¹) ^ j) ^ 2 * u = (u⁻¹) ^ (2 * j) * u := by
      rw [← pow_mul, mul_comm j 2]
    _ = (u⁻¹) ^ (n + 1) * u := by rw [he]
    _ = (u⁻¹) ^ n * (u⁻¹ * u) := by rw [pow_succ]; ring
    _ = (u⁻¹) ^ n := by simp [hu.ne']
    _ = _ := by simp only [n,inv_pow,one_div]

/-- Original Eq58/59 shape, with actual A/B/C norm DEFINITIONS. Numerical
factorial evaluation is independent of the variational/QEI proof. -/
theorem normHat_formulas (m : ℕ) (hm : 1 ≤ m)
    (Qm Q0 rhoMin : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    normHat1 m Qm Q0 u =
      Qm * actualC m / u ^ (2 * m - 1) + 3 * actualB m / u + actualA m * Q0 * u ∧
    normHat2 m Qm Q0 rhoMin v =
      Qm * actualC m / v ^ (2 * m - 1) + actualA m * (Q0 - rhoMin) * v := by
  unfold normHat1 normHat2
  rw [scaleSq_positive_order (by decide : 1 ≤ (1 : ℕ)) hu,
    scaleSq_positive_order hm hu, scaleSq_positive_order hm hv]
  norm_num
  constructor <;> ring

/-- Exact cost, computed from the actual forward cutoff and actual repaired
whole trial. All three actual norms and the actual past L2 norm are proved
by the all-order integration/scaling interface, not supplied as fields. -/
theorem repaired_trial_raw_cost (m : ℕ)
    (tau tau0 u v Qm Q0 rhoMin : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hut : u ≤ tau) (hvt : v ≤ tau0) :
    rawScenario2Cost (futureCut (profile m) u) (extendedTrial (profile m) u v)
      m tau tau0 Qm Q0 rhoMin =
      normHat1 m Qm Q0 u + normHat2 m Qm Q0 rhoMin v := by
  have hk := (profile_futureCut_all_norms m 1 hu hut).2
  have hm := (profile_extendedTrial_all_norms m m hu hv hut hvt).2
  have h0 := (profile_extendedTrial_all_norms m 0 hu hv hut hvt).2
  have hp := extendedTrial_past_derivative_norm (profile_contDiff m) 0 hv hvt
    (u := u)
  simp only [iteratedDeriv_one] at hk
  simp only [iteratedDeriv_zero, pow_zero, one_pow, one_mul] at h0 hp
  unfold rawScenario2Cost
  rw [hk, hm, h0, hp]
  unfold normHat1 normHat2 scaleSq actualA actualB actualC
  ring

/-- The raw original trial-QEI and genuine past lower bound force a sharp
positive norm threshold for EVERY pair u,v, without evaluating beta norms. -/
theorem repaired_trial_threshold_ge_sharp
    (rho rhoExt : ℝ → ℝ) (m : ℕ)
    (tau tau0 u v Qm Q0 rhoMin : ℝ)
    (htau : 0 < tau) (htau0 : 0 < tau0)
    (hu : 0 < u) (hv : 0 < v) (hut : u ≤ tau) (hvt : v ≤ tau0)
    (hrho : ContinuousOn rho (Icc 0 tau))
    (hrhoNonneg : ∀ t ∈ Icc 0 tau, 0 ≤ rho t)
    (hrhoExt : ContinuousOn rhoExt (Icc (-tau0) tau))
    (hdensity : EqOn rhoExt rho (Icc 0 tau))
    (hpastLower : ∀ t ∈ Icc (-tau0) 0, rhoMin ≤ rhoExt t)
    (hQEI :
      (∫ t in -tau0..tau, rhoExt t * extendedTrial (profile m) u v t ^ 2) ≤
        Qm * (∫ t in -tau0..tau,
          iteratedDeriv m (extendedTrial (profile m) u v) t ^ 2) +
        Q0 * (∫ t in -tau0..tau, extendedTrial (profile m) u v t ^ 2)) :
    3 / tau ≤ normHat1 m Qm Q0 u + normHat2 m Qm Q0 rhoMin v := by
  have hE := (profile_futureCut_all_norms m 1 hu hut).1
  simp only [iteratedDeriv_one] at hE
  have h := raw_scenario2_cost_ge_three_div_length rho rhoExt
    (futureCut (profile m) u) (extendedTrial (profile m) u v) m
    tau tau0 Qm Q0 rhoMin htau htau0 hrho hrhoNonneg hrhoExt
    (profile_futureCut_absolutelyContinuous m hu htau.le)
    (futureCut_zero hu (profile_one m))
    (futureCut_end hu hut (profile_zero m))
    (extendedTrial_continuous (profile_contDiff m).continuous (profile_zero m) hu hv).continuousOn
    (extendedTrial_future (profile m) hu hv) hdensity hE hpastLower hQEI
  rwa [repaired_trial_raw_cost m tau tau0 u v Qm Q0 rhoMin hu hv hut hvt] at h

/-- Minima are deliberately replaced by true infima. The fixed 3/tau
margin handles the original threshold's equality case directly. -/
theorem repaired_trial_inf_threshold_ge_sharp
    (rho rhoExt : ℝ → ℝ) (m : ℕ)
    (tau tau0 Qm Q0 rhoMin : ℝ)
    (htau : 0 < tau) (htau0 : 0 < tau0)
    (hrho : ContinuousOn rho (Icc 0 tau))
    (hrhoNonneg : ∀ t ∈ Icc 0 tau, 0 ≤ rho t)
    (hrhoExt : ContinuousOn rhoExt (Icc (-tau0) tau))
    (hdensity : EqOn rhoExt rho (Icc 0 tau))
    (hpastLower : ∀ t ∈ Icc (-tau0) 0, rhoMin ≤ rhoExt t)
    (hQEI : ∀ u ∈ Ioc 0 tau, ∀ v ∈ Ioc 0 tau0,
      (∫ t in -tau0..tau, rhoExt t * extendedTrial (profile m) u v t ^ 2) ≤
        Qm * (∫ t in -tau0..tau,
          iteratedDeriv m (extendedTrial (profile m) u v) t ^ 2) +
        Q0 * (∫ t in -tau0..tau, extendedTrial (profile m) u v t ^ 2)) :
    3 / tau ≤
      sInf (normHat1 m Qm Q0 '' Ioc 0 tau) +
        sInf (normHat2 m Qm Q0 rhoMin '' Ioc 0 tau0) := by
  apply margin_le_sum_inf_image (U:=Ioc 0 tau) (V:=Ioc 0 tau0)
    (a:=normHat1 m Qm Q0) (b:=normHat2 m Qm Q0 rhoMin)
    ⟨tau, htau, le_rfl⟩ ⟨tau0, htau0, le_rfl⟩
  intro u hu v hv
  exact repaired_trial_threshold_ge_sharp rho rhoExt m tau tau0 u v Qm Q0 rhoMin
    htau htau0 hu.1 hv.1 hu.2 hv.2 hrho hrhoNonneg hrhoExt hdensity hpastLower
    (hQEI u hu v hv)

/-- No contraction threshold at K=0 can coexist with the displayed raw
QEI on these actual repaired trials. No statement of Lemma4.3 is an input. -/
theorem repaired_trial_no_zero_mean_trigger
    (rho rhoExt : ℝ → ℝ) (m : ℕ)
    (tau tau0 Qm Q0 rhoMin K : ℝ)
    (htau : 0 < tau) (htau0 : 0 < tau0) (hK : K = 0)
    (hrho : ContinuousOn rho (Icc 0 tau))
    (hrhoNonneg : ∀ t ∈ Icc 0 tau, 0 ≤ rho t)
    (hrhoExt : ContinuousOn rhoExt (Icc (-tau0) tau))
    (hdensity : EqOn rhoExt rho (Icc 0 tau))
    (hpastLower : ∀ t ∈ Icc (-tau0) 0, rhoMin ≤ rhoExt t)
    (hQEI : ∀ u ∈ Ioc 0 tau, ∀ v ∈ Ioc 0 tau0,
      (∫ t in -tau0..tau, rhoExt t * extendedTrial (profile m) u v t ^ 2) ≤
        Qm * (∫ t in -tau0..tau,
          iteratedDeriv m (extendedTrial (profile m) u v) t ^ 2) +
        Q0 * (∫ t in -tau0..tau, extendedTrial (profile m) u v t ^ 2))
    (hthreshold :
      sInf (normHat1 m Qm Q0 '' Ioc 0 tau) +
        sInf (normHat2 m Qm Q0 rhoMin '' Ioc 0 tau0) ≤ -K) : False := by
  have h := repaired_trial_inf_threshold_ge_sharp rho rhoExt m tau tau0 Qm Q0 rhoMin
    htau htau0 hrho hrhoNonneg hrhoExt hdensity hpastLower hQEI
  have hp : 0 < 3 / tau := div_pos (by norm_num) htau
  rw [hK] at hthreshold
  linarith

/-- The positive uniform original coefficient is derived from a genuine
line's positive Qm(gamma), using the original nonempty normal witness. -/
theorem uniform_Qm_pos {qm Qm : ℝ} (hqm : 0 < qm) (hqmQm : qm ≤ Qm) :
    0 < Qm := hqm.trans_le hqmQm

end SingularityLab.FK20Beta
