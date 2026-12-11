-- Promoted FK analytic candidate; kernel acceptance is recorded separately.
import SingularityLab.Geometry.FK20SmoothDensityConvergence
import SingularityLab.Geometry.FK20BetaQEIComposite

/-!
Production proof layer. Final smooth-test QEI -> actual repaired trial candidate.
Every approximating function, regularity statement, support margin,
uniform bound and integral limit is constructed/proved in this chain.
No desired three integral limits or Lemma4.3 conclusion is an input.
Closed parameter endpoints are reached through continuity of norm costs.
-/
set_option autoImplicit false
noncomputable section
namespace SingularityLab.FK20Beta.Smooth
open Set Filter Topology MeasureTheory MatrixODE
open SingularityLab.FK20Scalar

/-- Global equality of actual total functions, not just equality of their
curve endpoints or a.e. values. All actual iterated derivatives may be
rewritten using this identity. -/
theorem smoothTrial_eq_extendedTrial (m n : ℕ) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) :
    smoothTrial m n u v = extendedTrial (smoothProfile m n) u v := by
  funext t
  by_cases ht : t ≤ 0
  · have hR : 1 ≤ 1 - t / u := by
      have hnon := div_nonpos_of_nonpos_of_nonneg ht hu.le
      linarith
    simp only [smoothTrial, extendedTrial, if_pos ht]
    rw [smoothProfile_one_of_one_le m n hR, mul_one]
    unfold futureCut
    by_cases hcut : -t ≤ v
    · simp only [hcut, if_true]
      congr 1
      ring
    · have harg : 1 + t / v ≤ 0 := by
        have htv : t / v < -1 :=
          (div_lt_iff₀ hv).2 (by linarith [lt_of_not_ge hcut])
        linarith
      rw [if_neg hcut, smoothProfile_zero_of_nonpos m n harg]
  · have ht0 : 0 < t := lt_of_not_ge ht
    have hL : 1 ≤ 1 + t / v := by
      have hnon := div_nonneg ht0.le hv.le
      linarith
    simp only [smoothTrial, extendedTrial, if_neg ht]
    rw [smoothProfile_one_of_one_le m n hL, one_mul]
    unfold futureCut
    by_cases hcut : t ≤ u
    · simp only [hcut, if_true]
    · have harg : 1 - t / u ≤ 0 := by
        have htu : 1 < t / u := (lt_div_iff₀ hu).2 (by simpa using lt_of_not_ge hcut)
        linarith
      rw [if_neg hcut, smoothProfile_zero_of_nonpos m n harg]

theorem futureCut_profile_tendsto (m : ℕ) {u t : ℝ}
    (hu : 0 < u) (ht : 0 ≤ t) :
    Tendsto (fun n => futureCut (smoothProfile m n) u t) atTop
      (𝓝 (futureCut (profile m) u t)) := by
  by_cases hcut : t ≤ u
  · have harg : 1 - t / u ∈ Icc (0 : ℝ) 1 := by
      have hupp : t / u ≤ 1 := (div_le_one hu).2 hcut
      have hlow : 0 ≤ t / u := div_nonneg ht hu.le
      constructor <;> linarith
    simpa only [futureCut, if_pos hcut] using smoothProfile_tendsto m harg
  · simpa only [futureCut, if_neg hcut] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

/-- Actual zeroth-order pointwise limit, including all joining points.
Higher-order pointwise limits at joining points are unnecessary. -/
theorem smoothTrial_tendsto (m : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (t : ℝ) :
    Tendsto (fun n => smoothTrial m n u v t) atTop
      (𝓝 (extendedTrial (profile m) u v t)) := by
  have heq : (fun n : ℕ => smoothTrial m n u v t) =
      fun n => extendedTrial (smoothProfile m n) u v t :=
    funext fun n => congrArg (fun f : ℝ → ℝ => f t) (smoothTrial_eq_extendedTrial m n hu hv)
  rw [heq]
  by_cases ht : t ≤ 0
  · simpa only [extendedTrial, if_pos ht] using
      futureCut_profile_tendsto m hv (neg_nonneg.mpr ht)
  · simpa only [extendedTrial, if_neg ht] using
      futureCut_profile_tendsto m hu (lt_of_not_ge ht).le

/-- The actual all-j full-trial norm convergence follows from the exact
whole-function identity and computed affine norm formulas. No raw limit
is supplied by the caller. -/
theorem smoothTrial_jet_square_integral_limit (m j : ℕ) (hjm : j ≤ m)
    {u v tau tau0 : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hut : u ≤ tau) (hvt : v ≤ tau0) :
    Tendsto
      (fun n => ∫ t in -tau0..tau, iteratedDeriv j (smoothTrial m n u v) t ^ 2)
      atTop
      (𝓝 (∫ t in -tau0..tau,
        iteratedDeriv j (extendedTrial (profile m) u v) t ^ 2)) := by
  have htarget := (profile_extendedTrial_all_norms m j hu hv hut hvt).2
  have hseq :
      (fun n => ∫ t in -tau0..tau, iteratedDeriv j (smoothTrial m n u v) t ^ 2) =
      fun n => (((u⁻¹) ^ j) ^ 2 * u + ((v⁻¹) ^ j) ^ 2 * v) *
        normSq (smoothProfile m n) j := by
    funext n
    rw [smoothTrial_eq_extendedTrial m n hu hv]
    exact (extendedTrial_derivative_norm (smoothProfile_contDiff m n) j hu hv hut hvt).2
  rw [hseq, htarget]
  exact tendsto_const_nhds.mul (smoothProfile_jet_square_integral_limit m j hjm)

theorem smoothTrial_square_integral_limit (m : ℕ)
    {u v tau tau0 : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hut : u ≤ tau) (hvt : v ≤ tau0) :
    Tendsto (fun n => ∫ t in -tau0..tau, smoothTrial m n u v t ^ 2) atTop
      (𝓝 (∫ t in -tau0..tau, extendedTrial (profile m) u v t ^ 2)) := by
  simpa only [iteratedDeriv_zero] using
    smoothTrial_jet_square_integral_limit m 0 (by omega) hu hv hut hvt

/-- The weighted Ricci term is controlled by the actual compact-interval
bound on rho and the computed global 0<=F_n<=1. -/
theorem smoothTrial_weighted_integral_limit
    (rho : ℝ → ℝ) (m : ℕ) {tau tau0 u v : ℝ}
    (htau : 0 < tau) (htau0 : 0 < tau0) (hu : 0 < u) (hv : 0 < v)
    (hrho : ContinuousOn rho (Icc (-tau0) tau)) :
    Tendsto (fun n => ∫ t in -tau0..tau, rho t * smoothTrial m n u v t ^ 2) atTop
      (𝓝 (∫ t in -tau0..tau, rho t * extendedTrial (profile m) u v t ^ 2)) := by
  have hab : -tau0 ≤ tau := by linarith
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (-tau0) tau)).exists_bound_of_continuousOn hrho
  let B := max C 0
  have hInt : ∀ n, IntervalIntegrable
      (fun t => rho t * smoothTrial m n u v t ^ 2) volume (-tau0) tau :=
    fun n => (hrho.mul ((smoothTrial_contDiff m n u v).continuous.continuousOn.pow 2)).intervalIntegrable_of_Icc (μ:=volume) hab
  apply bounded_interval_integral_limit hInt (B := B)
  · intro n
    exact Eventually.of_forall fun t ht => by
      rw [uIoc_of_le hab] at ht
      have hrC : |rho t| ≤ C := by
        simpa only [Real.norm_eq_abs] using hC t ⟨ht.1.le,ht.2⟩
      have hr : |rho t| ≤ B := hrC.trans (le_max_left _ _)
      have hF := smoothTrial_bounds m n u v t
      have hs : smoothTrial m n u v t ^ 2 ≤ 1 := pow_le_one₀ hF.1 hF.2
      rw [abs_mul, abs_of_nonneg (sq_nonneg (smoothTrial m n u v t))]
      exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans (by simpa using hr)
  · exact Eventually.of_forall fun t _ =>
      tendsto_const_nhds.mul ((smoothTrial_tendsto m hu hv t).pow 2)

/-- The literal original smooth compact-test QEI implies its value on
the ACTUAL repaired Beta trial, for strict interior cutoff parameters.
All approximating tests and all three integral limits are proved above. -/
theorem repaired_trial_qei_of_smooth_qei
    (rhoExt : ℝ → ℝ) (m : ℕ) (hm : 1 ≤ m)
    (tau tau0 Qm Q0 : ℝ)
    (htau : 0 < tau) (htau0 : 0 < tau0)
    (hQm : 0 < Qm) (hQ0 : 0 ≤ Q0)
    (hrhoExt : ContinuousOn rhoExt (Icc (-tau0) tau))
    (hSmoothQEI : ∀ G : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) G → HasCompactSupport G →
      tsupport G ⊆ Ioo (-tau0) tau →
      (∫ t in -tau0..tau, rhoExt t * G t ^ 2) ≤
        Qm * (∫ t in -tau0..tau, iteratedDeriv m G t ^ 2) +
        Q0 * (∫ t in -tau0..tau, G t ^ 2))
    {u v : ℝ} (hu : u ∈ Ioo 0 tau) (hv : v ∈ Ioo 0 tau0) :
    (∫ t in -tau0..tau, rhoExt t * extendedTrial (profile m) u v t ^ 2) ≤
      Qm * (∫ t in -tau0..tau, iteratedDeriv m (extendedTrial (profile m) u v) t ^ 2) +
      Q0 * (∫ t in -tau0..tau, extendedTrial (profile m) u v t ^ 2) := by
  apply qei_of_actual_integral_limits rhoExt (extendedTrial (profile m) u v)
    (fun n => smoothTrial m n u v) m (-tau0) tau Qm Q0
  · intro n
    exact hSmoothQEI (smoothTrial m n u v) (smoothTrial_contDiff m n u v)
      (smoothTrial_hasCompactSupport m n hu.1 hv.1)
      (smoothTrial_tsupport_interior m n hu.1 hv.1 hu.2 hv.2)
  · exact smoothTrial_weighted_integral_limit rhoExt m htau htau0 hu.1 hv.1 hrhoExt
  · exact smoothTrial_jet_square_integral_limit m m le_rfl hu.1 hv.1 hu.2.le hv.2.le
  · exact smoothTrial_square_integral_limit m hu.1 hv.1 hu.2.le hv.2.le

theorem normHat1_continuousAt (m : ℕ) (Qm Q0 : ℝ) {u : ℝ} (hu : u ≠ 0) :
    ContinuousAt (normHat1 m Qm Q0) u := by
  unfold normHat1 scaleSq
  fun_prop

theorem normHat2_continuousAt (m : ℕ) (Qm Q0 rhoMin : ℝ) {v : ℝ} (hv : v ≠ 0) :
    ContinuousAt (normHat2 m Qm Q0 rhoMin) v := by
  unfold normHat2 scaleSq
  fun_prop

/-- Closed top endpoints are approached through genuine compact-support
interior tests. No smooth test is asserted to have support touching the
boundary of its prescribed open QEI interval. -/
theorem bound_on_closed_parameters_of_interior
    (a b : ℝ → ℝ) (tau tau0 delta : ℝ)
    (hA : ∀ u : ℝ, 0 < u → ContinuousAt a u)
    (hB : ∀ v : ℝ, 0 < v → ContinuousAt b v)
    (hInterior : ∀ u ∈ Ioo 0 tau, ∀ v ∈ Ioo 0 tau0, delta ≤ a u + b v) :
    ∀ u ∈ Ioc 0 tau, ∀ v ∈ Ioc 0 tau0, delta ≤ a u + b v := by
  intro u hu v hv
  let us : ℕ → ℝ := fun n => (1 - epsilon n) * u
  let vs : ℕ → ℝ := fun n => (1 - epsilon n) * v
  have huInt : ∀ n, us n ∈ Ioo 0 tau := by
    intro n
    dsimp only [us]
    constructor
    · exact mul_pos (by linarith [epsilon_le n]) hu.1
    · have hlt : (1 - epsilon n) * u < u := by nlinarith [epsilon_pos n, hu.1]
      exact hlt.trans_le hu.2
  have hvInt : ∀ n, vs n ∈ Ioo 0 tau0 := by
    intro n
    dsimp only [vs]
    constructor
    · exact mul_pos (by linarith [epsilon_le n]) hv.1
    · have hlt : (1 - epsilon n) * v < v := by nlinarith [epsilon_pos n, hv.1]
      exact hlt.trans_le hv.2
  have huLim : Tendsto us atTop (𝓝 u) := by
    simpa only [us, sub_zero, one_mul] using
      (((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub epsilon_tendsto_zero).mul (tendsto_const_nhds : Tendsto (fun _ : ℕ => u) atTop (𝓝 u)))
  have hvLim : Tendsto vs atTop (𝓝 v) := by
    simpa only [vs, sub_zero, one_mul] using
      (((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub epsilon_tendsto_zero).mul (tendsto_const_nhds : Tendsto (fun _ : ℕ => v) atTop (𝓝 v)))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    (((hA u hu.1).tendsto.comp huLim).add ((hB v hv.1).tendsto.comp hvLim))
    (Eventually.of_forall fun n => hInterior (us n) (huInt n) (vs n) (hvInt n))

/-- The original ALL-smooth-test QEI now yields a positive margin for
the original two infima, with no approximation or trial-QEI field left. -/
theorem original_smooth_qei_threshold_ge_sharp
    (rho rhoExt : ℝ → ℝ) (m : ℕ) (hm : 1 ≤ m)
    (tau tau0 Qm Q0 rhoMin : ℝ)
    (htau : 0 < tau) (htau0 : 0 < tau0)
    (hQm : 0 < Qm) (hQ0 : 0 ≤ Q0)
    (hrho : ContinuousOn rho (Icc 0 tau))
    (hrhoNonneg : ∀ t ∈ Icc 0 tau, 0 ≤ rho t)
    (hrhoExt : ContinuousOn rhoExt (Icc (-tau0) tau))
    (hdensity : EqOn rhoExt rho (Icc 0 tau))
    (hpastLower : ∀ t ∈ Icc (-tau0) 0, rhoMin ≤ rhoExt t)
    (hSmoothQEI : ∀ G : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) G → HasCompactSupport G →
      tsupport G ⊆ Ioo (-tau0) tau →
      (∫ t in -tau0..tau, rhoExt t * G t ^ 2) ≤
        Qm * (∫ t in -tau0..tau, iteratedDeriv m G t ^ 2) +
        Q0 * (∫ t in -tau0..tau, G t ^ 2)) :
    3 / tau ≤ sInf (normHat1 m Qm Q0 '' Ioc 0 tau) +
      sInf (normHat2 m Qm Q0 rhoMin '' Ioc 0 tau0) := by
  have hInt : ∀ u ∈ Ioo 0 tau, ∀ v ∈ Ioo 0 tau0,
      3 / tau ≤ normHat1 m Qm Q0 u + normHat2 m Qm Q0 rhoMin v := by
    intro u hu v hv
    exact repaired_trial_threshold_ge_sharp rho rhoExt m tau tau0 u v Qm Q0 rhoMin
      htau htau0 hu.1 hv.1 hu.2.le hv.2.le hrho hrhoNonneg hrhoExt hdensity hpastLower
      (repaired_trial_qei_of_smooth_qei rhoExt m hm tau tau0 Qm Q0
        htau htau0 hQm hQ0 hrhoExt hSmoothQEI hu hv)
  have hClosed := bound_on_closed_parameters_of_interior
    (normHat1 m Qm Q0) (normHat2 m Qm Q0 rhoMin) tau tau0 (3 / tau)
    (fun u hu => normHat1_continuousAt m Qm Q0 hu.ne')
    (fun v hv => normHat2_continuousAt m Qm Q0 rhoMin hv.ne') hInt
  exact margin_le_sum_inf_image ⟨tau, htau, le_rfl⟩ ⟨tau0, htau0, le_rfl⟩ hClosed

/-- Exact analytic necessary-conjunction failure at the same zero-mean
initial surface. Global GH/Cauchy assumptions do not repair this failed
analytic trigger; no original theorem is contradicted. -/
theorem original_smooth_qei_no_zero_mean_trigger
    (rho rhoExt : ℝ → ℝ) (m : ℕ) (hm : 1 ≤ m)
    (tau tau0 Qm Q0 rhoMin K : ℝ)
    (htau : 0 < tau) (htau0 : 0 < tau0)
    (hQm : 0 < Qm) (hQ0 : 0 ≤ Q0) (hK : K = 0)
    (hrho : ContinuousOn rho (Icc 0 tau))
    (hrhoNonneg : ∀ t ∈ Icc 0 tau, 0 ≤ rho t)
    (hrhoExt : ContinuousOn rhoExt (Icc (-tau0) tau))
    (hdensity : EqOn rhoExt rho (Icc 0 tau))
    (hpastLower : ∀ t ∈ Icc (-tau0) 0, rhoMin ≤ rhoExt t)
    (hSmoothQEI : ∀ G : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) G → HasCompactSupport G →
      tsupport G ⊆ Ioo (-tau0) tau →
      (∫ t in -tau0..tau, rhoExt t * G t ^ 2) ≤
        Qm * (∫ t in -tau0..tau, iteratedDeriv m G t ^ 2) +
        Q0 * (∫ t in -tau0..tau, G t ^ 2))
    (hthreshold : sInf (normHat1 m Qm Q0 '' Ioc 0 tau) +
      sInf (normHat2 m Qm Q0 rhoMin '' Ioc 0 tau0) ≤ -K) : False := by
  have h := original_smooth_qei_threshold_ge_sharp rho rhoExt m hm tau tau0 Qm Q0 rhoMin
    htau htau0 hQm hQ0 hrho hrhoNonneg hrhoExt hdensity hpastLower hSmoothQEI
  have hp : 0 < 3 / tau := div_pos (by norm_num) htau
  rw [hK] at hthreshold
  linarith

end SingularityLab.FK20Beta.Smooth
