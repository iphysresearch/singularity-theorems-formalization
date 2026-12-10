-- Promoted FK analytic candidate; kernel acceptance is recorded separately.
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic

/-!
Production proof layer. All-m actual Beta profile and norm-interface candidates.
No closed-form A_m/B_m/C_m identity is supplied as a field. All norm
quantities below are actual integrals of actual derivatives of the
explicitly constructed normalized polynomial primitive.
-/
set_option autoImplicit false
noncomputable section

namespace SingularityLab.FK20Beta
open Set Filter Topology MeasureTheory

noncomputable def weight (m : ℕ) (t : ℝ) : ℝ :=
  t ^ (m - 1) * (1 - t) ^ (m - 1)
noncomputable def mass (m : ℕ) : ℝ := ∫ t in (0 : ℝ)..1, weight m t
noncomputable def profile (m : ℕ) (t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..t, weight m x) / mass m

theorem weight_contDiff (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (weight m) := by
  unfold weight
  fun_prop

theorem weight_pos {m : ℕ} {t : ℝ} (ht : t ∈ Ioo 0 1) : 0 < weight m t :=
  mul_pos (pow_pos ht.1 _) (pow_pos (sub_pos.mpr ht.2) _)

theorem mass_pos (m : ℕ) : 0 < mass m := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    ((weight_contDiff m).continuous.intervalIntegrable 0 1)
    (fun t ht => weight_pos ht) zero_lt_one

theorem profile_zero (m : ℕ) : profile m 0 = 0 := by
  simp [profile]

theorem profile_one (m : ℕ) : profile m 1 = 1 := by
  exact div_self (mass_pos m).ne'

theorem profile_hasDerivAt (m : ℕ) (t : ℝ) :
    HasDerivAt (profile m) (weight m t / mass m) t :=
  (((weight_contDiff m).continuous.integral_hasStrictDerivAt 0 t).hasDerivAt).div_const _

theorem profile_deriv (m : ℕ) :
    deriv (profile m) = fun t => weight m t / mass m :=
  funext fun t => (profile_hasDerivAt m t).deriv

theorem profile_contDiff (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (profile m) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t => (profile_hasDerivAt m t).differentiableAt, ?_⟩
  rw [profile_deriv]
  exact (weight_contDiff m).div_const (mass m)

private theorem weight_jet_zero (m k : ℕ) (hk : k < m - 1) :
    iteratedDeriv k (weight m) 0 = 0 := by
  change iteratedDeriv k
    ((fun t : ℝ => t ^ (m - 1)) * (fun t : ℝ => (1 - t) ^ (m - 1))) 0 = 0
  rw [iteratedDeriv_mul (by fun_prop) (by fun_prop)]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' : i < m - 1 := by
    have hr := Finset.mem_range.mp hi
    omega
  have hzero : iteratedDeriv i (fun t : ℝ => t ^ (m - 1)) 0 = 0 := by
    simpa only [if_neg (ne_of_lt hi'),Nat.cast_zero] using
      (iteratedDeriv_fun_pow_zero (𝕜:=ℝ) (n:=i) (m:=m-1))
  rw [hzero]
  ring

private theorem weight_jet_one (m k : ℕ) (hk : k < m - 1) :
    iteratedDeriv k (weight m) 1 = 0 := by
  have hsym : weight m = fun t => weight m (1 - t) := by
    funext t
    unfold weight
    have he : 1 - (1 - t) = t := by ring
    rw [he, mul_comm]
  have h := congrArg (fun g : ℝ → ℝ => iteratedDeriv k g 1) hsym
  rw [iteratedDeriv_comp_const_sub k (weight m) 1] at h
  simpa only [sub_self, weight_jet_zero m k hk, smul_zero] using h

/-- Every endpoint jet required by the original W0^m splice is proved
from the actual primitive, for ALL positive original m. -/
theorem profile_endpoint_jets (m j : ℕ) (hj0 : 1 ≤ j) (hjm : j < m) :
    iteratedDeriv j (profile m) 0 = 0 ∧
      iteratedDeriv j (profile m) 1 = 0 := by
  have hj : j = (j - 1) + 1 := by omega
  have hk : j - 1 < m - 1 := by omega
  rw [hj, iteratedDeriv_succ', profile_deriv]
  constructor
  · rw [iteratedDeriv_div_const, weight_jet_zero m (j - 1) hk]
    simp
  · rw [iteratedDeriv_div_const, weight_jet_one m (j - 1) hk]
    simp

noncomputable def normSq (p : ℝ → ℝ) (j : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, iteratedDeriv j p t ^ 2
noncomputable def actualA (m : ℕ) : ℝ := normSq (profile m) 0
noncomputable def actualB (m : ℕ) : ℝ := normSq (profile m) 1
noncomputable def actualC (m : ℕ) : ℝ := normSq (profile m) m

theorem normSq_nonneg (p : ℝ → ℝ) (j : ℕ) : 0 ≤ normSq p j :=
  intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _

theorem profile_jet_continuous (m j : ℕ) :
    Continuous (iteratedDeriv j (profile m)) :=
  (profile_contDiff m).continuous_iteratedDeriv j (WithTop.coe_le_coe.2 le_top)

theorem profile_jet_sq_integrable (m j : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t => iteratedDeriv j (profile m) t ^ 2) volume a b :=
  ((profile_jet_continuous m j).pow 2).intervalIntegrable a b

theorem actualA_pos (m : ℕ) : 0 < actualA m := by
  unfold actualA normSq
  rw [iteratedDeriv_zero]
  apply intervalIntegral.integral_pos zero_lt_one
    ((profile_contDiff m).continuous.pow 2).continuousOn
  · intro t _
    exact sq_nonneg _
  · refine ⟨1, right_mem_Icc.mpr zero_le_one, ?_⟩
    change 0 < (profile m 1) ^ 2
    rw [profile_one]
    norm_num

theorem actualB_pos (m : ℕ) : 0 < actualB m := by
  change 0 < ∫ t in (0 : ℝ)..1, iteratedDeriv 1 (profile m) t ^ 2
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    (profile_jet_sq_integrable m 1 0 1)
  · intro t ht
    have hp : 0 < deriv (profile m) t := by
      rw [profile_deriv]
      exact div_pos (weight_pos ht) (mass_pos m)
    simpa only [iteratedDeriv_one] using sq_pos_of_pos hp
  · exact zero_lt_one

theorem affine_iteratedDeriv {p : ℝ → ℝ} {j : ℕ}
    (hp : ContDiff ℝ j p) (c d : ℝ) :
    iteratedDeriv j (fun t => p (d + c * t)) =
      fun t => c ^ j * iteratedDeriv j p (d + c * t) := by
  let q : ℝ → ℝ := fun t => p (d + t)
  have hq : ContDiff ℝ j q := hp.comp (by fun_prop)
  have h := iteratedDeriv_comp_const_mul hq c
  dsimp only [q] at h
  rw [iteratedDeriv_comp_const_add j p d] at h
  exact h

/-- Full all-order affine norm scaling, expressed through ACTUAL norms. -/
theorem affine_derivative_sq_integral
    {p : ℝ → ℝ} {j : ℕ} (hp : ContDiff ℝ j p)
    (a b c d : ℝ) (hc : c ≠ 0) :
    (∫ t in a..b, iteratedDeriv j (fun x => p (d + c * x)) t ^ 2) =
      (c ^ j) ^ 2 * c⁻¹ *
        (∫ t in d + c * a..d + c * b, iteratedDeriv j p t ^ 2) := by
  rw [affine_iteratedDeriv hp c d]
  simp only [mul_pow]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_mul
      (fun t : ℝ => iteratedDeriv j p t ^ 2) hc d]
  simp only [smul_eq_mul]
  ring

private theorem negative_pow_square (a : ℝ) (j : ℕ) :
    ((-a) ^ j) ^ 2 = (a ^ j) ^ 2 := by
  calc
    _ = ((-a) ^ 2) ^ j := by rw [← pow_mul, ← pow_mul, mul_comm j 2]
    _ = (a ^ 2) ^ j := by rw [neg_sq]
    _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm 2 j]

theorem forward_raw_derivative_norm
    {p : ℝ → ℝ} {j : ℕ} (hp : ContDiff ℝ j p)
    {u : ℝ} (hu : 0 < u) :
    (∫ t in (0 : ℝ)..u,
      iteratedDeriv j (fun x => p (1 - x / u)) t ^ 2) =
      ((u⁻¹) ^ j) ^ 2 * u * normSq p j := by
  have hf : (fun x : ℝ => p (1 - x / u)) =
      fun x => p (1 + (-u⁻¹) * x) := by
    funext x
    congr 1
    ring
  rw [hf, affine_derivative_sq_integral hp 0 u (-u⁻¹) 1
    (neg_ne_zero.mpr (inv_ne_zero hu.ne'))]
  have hleft : (1 : ℝ) + (-u⁻¹) * 0 = 1 := by ring
  have hright : (1 : ℝ) + (-u⁻¹) * u = 0 := by field_simp [hu.ne']; ring
  rw [hleft, hright, intervalIntegral.integral_symm, negative_pow_square]
  simp only [inv_neg, inv_inv, normSq]
  ring

theorem past_raw_derivative_norm
    {p : ℝ → ℝ} {j : ℕ} (hp : ContDiff ℝ j p)
    {v : ℝ} (hv : 0 < v) :
    (∫ t in -v..(0 : ℝ),
      iteratedDeriv j (fun x => p (1 + x / v)) t ^ 2) =
      ((v⁻¹) ^ j) ^ 2 * v * normSq p j := by
  have hf : (fun x : ℝ => p (1 + x / v)) =
      fun x => p (1 + v⁻¹ * x) := by
    funext x
    congr 1
    ring
  rw [hf, affine_derivative_sq_integral hp (-v) 0 v⁻¹ 1
    (inv_ne_zero hv.ne')]
  have hleft : (1 : ℝ) + v⁻¹ * (-v) = 0 := by field_simp [hv.ne']; ring
  have hright : (1 : ℝ) + v⁻¹ * 0 = 1 := by ring
  rw [hleft, hright]
  simp only [inv_inv, normSq]

noncomputable def futureCut (p : ℝ → ℝ) (u t : ℝ) : ℝ :=
  if t ≤ u then p (1 - t / u) else 0

theorem futureCut_zero {p : ℝ → ℝ} {u : ℝ}
    (hu : 0 < u) (hp1 : p 1 = 1) : futureCut p u 0 = 1 := by
  simp [futureCut, hu.le, hp1]

theorem futureCut_end {p : ℝ → ℝ} {u tau : ℝ}
    (hu : 0 < u) (hut : u ≤ tau) (hp0 : p 0 = 0) :
    futureCut p u tau = 0 := by
  rcases hut.eq_or_lt with heq | hlt
  · subst tau
    simp [futureCut, hu.ne', hp0]
  · simp [futureCut, not_le.mpr hlt]

private theorem futureCut_left_jet {p : ℝ → ℝ} {u t : ℝ} (ht : t < u)
    (j : ℕ) :
    iteratedDeriv j (futureCut p u) t =
      iteratedDeriv j (fun x => p (1 - x / u)) t := by
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [gt_mem_nhds ht] with x hx
  simp [futureCut, hx.le]

private theorem futureCut_right_jet {p : ℝ → ℝ} {u t : ℝ} (ht : u < t)
    (j : ℕ) : iteratedDeriv j (futureCut p u) t = 0 := by
  have h : futureCut p u =ᶠ[𝓝 t] fun _ : ℝ => (0 : ℝ) := by
    filter_upwards [lt_mem_nhds ht] with x hx
    simp [futureCut, not_le.mpr hx]
  rw [h.iteratedDeriv_eq j]
  simp

/-- ALL actual derivative norms of the truncated original forward trial,
with no hidden weak-derivative norm or externally supplied identity. -/
theorem futureCut_derivative_norm {p : ℝ → ℝ} {j : ℕ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) {u tau : ℝ}
    (hu : 0 < u) (hut : u ≤ tau) :
    IntervalIntegrable (fun t => iteratedDeriv j (futureCut p u) t ^ 2) volume 0 tau ∧
    (∫ t in (0 : ℝ)..tau, iteratedDeriv j (futureCut p u) t ^ 2) =
      ((u⁻¹) ^ j) ^ 2 * u * normSq p j := by
  have hraw : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => p (1 - x / u)) :=
    hp.comp (by fun_prop)
  have hrawInt : IntervalIntegrable
      (fun t => iteratedDeriv j (fun x => p (1 - x / u)) t ^ 2) volume 0 u :=
    ((hraw.continuous_iteratedDeriv j (WithTop.coe_le_coe.2 le_top)).pow 2).intervalIntegrable 0 u
  have heqL : EqOn
      (fun t => iteratedDeriv j (fun x => p (1 - x / u)) t ^ 2)
      (fun t => iteratedDeriv j (futureCut p u) t ^ 2) (uIoo 0 u) := by
    rw [uIoo_of_le hu.le]
    intro t ht
    exact congrArg (fun z : ℝ => z ^ 2) (futureCut_left_jet ht.2 j).symm
  have heqR : EqOn (fun _ : ℝ => (0 : ℝ))
      (fun t => iteratedDeriv j (futureCut p u) t ^ 2) (uIoo u tau) := by
    rw [uIoo_of_le hut]
    intro t ht
    change (0 : ℝ) = iteratedDeriv j (futureCut p u) t ^ 2
    rw [futureCut_right_jet ht.1 j]
    norm_num
  have hleft := hrawInt.congr_uIoo heqL
  have hright : IntervalIntegrable
      (fun t => iteratedDeriv j (futureCut p u) t ^ 2) volume u tau :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume u tau).congr_uIoo heqR
  refine ⟨hleft.trans hright, ?_⟩
  calc
    _ = (∫ t in (0 : ℝ)..u, iteratedDeriv j (futureCut p u) t ^ 2) +
        (∫ t in u..tau, iteratedDeriv j (futureCut p u) t ^ 2) :=
      (intervalIntegral.integral_add_adjacent_intervals hleft hright).symm
    _ = (∫ t in (0 : ℝ)..u,
        iteratedDeriv j (fun x => p (1 - x / u)) t ^ 2) + 0 := by
      rw [intervalIntegral.integral_congr_uIoo heqL.symm,
        intervalIntegral.integral_congr_uIoo heqR.symm]
      simp
    _ = _ := by
      rw [add_zero]
      exact forward_raw_derivative_norm (hp.of_le (WithTop.coe_le_coe.2 le_top)) hu

theorem profile_futureCut_all_norms (m j : ℕ) {u tau : ℝ}
    (hu : 0 < u) (hut : u ≤ tau) :
    IntervalIntegrable (fun t => iteratedDeriv j (futureCut (profile m) u) t ^ 2)
      volume 0 tau ∧
    (∫ t in (0 : ℝ)..tau, iteratedDeriv j (futureCut (profile m) u) t ^ 2) =
      ((u⁻¹) ^ j) ^ 2 * u * normSq (profile m) j :=
  futureCut_derivative_norm (profile_contDiff m) hu hut

theorem futureCut_eq_clamp (p : ℝ → ℝ) {u : ℝ} (hu : 0 < u)
    (hp0 : p 0 = 0) :
    futureCut p u = fun t => p (max (1 - t / u) 0) := by
  funext t
  by_cases ht : t ≤ u
  · have htu : t / u ≤ 1 := (div_le_iff₀ hu).2 (by simpa using ht)
    simp [futureCut, ht, max_eq_left (show 0 ≤ 1 - t / u by linarith)]
  · have htu : 1 < t / u := (lt_div_iff₀ hu).2 (by simpa using lt_of_not_ge ht)
    simp [futureCut, ht, max_eq_right (show 1 - t / u ≤ 0 by linarith), hp0]

theorem futureCut_continuous {p : ℝ → ℝ} (hp : Continuous p)
    {u : ℝ} (hu : 0 < u) (hp0 : p 0 = 0) :
    Continuous (futureCut p u) := by
  rw [futureCut_eq_clamp p hu hp0]
  exact hp.comp ((continuous_const.sub (continuous_id.div_const u)).max continuous_const)

/-- The actual forward Beta trial is absolutely continuous even for m=1;
no fake C1 regularity at its cutoff is required. -/
theorem futureCut_absolutelyContinuous
    {p : ℝ → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p)
    (hp0 : p 0 = 0) {u tau : ℝ} (hu : 0 < u) (htau : 0 ≤ tau) :
    AbsolutelyContinuousOnInterval (futureCut p u) 0 tau := by
  have hp1 : ContDiff ℝ (1 : WithTop ℕ∞) p :=
    hp.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨K, hK⟩ := hp1.contDiffOn.exists_lipschitzOnWith
    (by norm_num : (1 : WithTop ℕ∞) ≠ 0) (convex_Icc (0 : ℝ) 1) isCompact_Icc
  let Ku : NNReal := Real.toNNReal (1 / u)
  have hAff : LipschitzWith Ku (fun t : ℝ => 1 - t / u) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have he : dist (1 - x / u) (1 - y / u) = (1 / u) * dist x y := by
      rw [Real.dist_eq, Real.dist_eq]
      have heq : (1 - x / u) - (1 - y / u) = -(x - y) / u := by ring
      rw [heq, abs_div, abs_neg, abs_of_pos hu]
      ring
    rw [he]
    dsimp only [Ku]
    rw [Real.coe_toNNReal (1/u) (by positivity)]
  have hArg : LipschitzWith Ku (fun t : ℝ => max (1 - t / u) 0) := hAff.max_const 0
  have hMap : MapsTo (fun t : ℝ => max (1 - t / u) 0) (Icc 0 tau) (Icc 0 1) := by
    intro t ht
    refine ⟨le_max_right _ _, max_le ?_ zero_le_one⟩
    have hnon : 0 ≤ t / u := div_nonneg ht.1 hu.le
    linarith
  have hComp := hK.comp hArg.lipschitzOnWith hMap
  have hLip : LipschitzOnWith (K * Ku) (futureCut p u) (Icc 0 tau) := by
    rw [futureCut_eq_clamp p hu hp0]
    simpa only [Function.comp_def] using hComp
  have hLip' : LipschitzOnWith (K * Ku) (futureCut p u) (uIcc 0 tau) := by
    simpa only [uIcc_of_le htau] using hLip
  exact hLip'.absolutelyContinuousOnInterval

theorem profile_futureCut_absolutelyContinuous (m : ℕ)
    {u tau : ℝ} (hu : 0 < u) (htau : 0 ≤ tau) :
    AbsolutelyContinuousOnInterval (futureCut (profile m) u) 0 tau :=
  futureCut_absolutelyContinuous (profile_contDiff m) (profile_zero m) hu htau

noncomputable def extendedTrial (p : ℝ → ℝ) (u v t : ℝ) : ℝ :=
  if t ≤ 0 then futureCut p v (-t) else futureCut p u t

theorem extendedTrial_future (p : ℝ → ℝ) {u v tau : ℝ}
    (hu : 0 < u) (hv : 0 < v) :
    EqOn (extendedTrial p u v) (futureCut p u) (Icc 0 tau) := by
  intro t ht
  rcases ht.1.eq_or_lt with heq | hpos
  · subst t
    simp [extendedTrial, futureCut, hu.le, hv.le]
  · simp [extendedTrial, not_le.mpr hpos]

theorem extendedTrial_continuous {p : ℝ → ℝ}
    (hp : Continuous p) (hp0 : p 0 = 0) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Continuous (extendedTrial p u v) := by
  have hleft : Continuous (fun t : ℝ => futureCut p v (-t)) :=
    (futureCut_continuous hp hv hp0).comp continuous_neg
  have hright := futureCut_continuous hp hu hp0
  exact hleft.if_le hright continuous_id continuous_const (fun t ht => by
    change t = 0 at ht
    subst t
    simp [futureCut, hu.le, hv.le])

private theorem extendedTrial_left_jet {p : ℝ → ℝ} {u v t : ℝ}
    (ht : t < 0) (j : ℕ) :
    iteratedDeriv j (extendedTrial p u v) t =
      iteratedDeriv j (fun x => futureCut p v (-x)) t := by
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [gt_mem_nhds ht] with x hx
  simp [extendedTrial, hx.le]

private theorem extendedTrial_right_jet {p : ℝ → ℝ} {u v t : ℝ}
    (ht : 0 < t) (j : ℕ) :
    iteratedDeriv j (extendedTrial p u v) t =
      iteratedDeriv j (futureCut p u) t := by
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [lt_mem_nhds ht] with x hx
  simp [extendedTrial, not_le.mpr hx]

private theorem reflected_derivative_square (g : ℝ → ℝ) (j : ℕ) :
    (fun t => iteratedDeriv j (fun x => g (-x)) t ^ 2) =
      fun t => iteratedDeriv j g (-t) ^ 2 := by
  funext t
  rw [iteratedDeriv_comp_neg j g t]
  simp only [smul_eq_mul, mul_pow]
  have hsign : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm j 2, pow_mul]
    norm_num
  rw [hsign, one_mul]

/-- The whole repaired past+future trial has exact ALL-order actual norms.
Orders 0 and m give the QEI norm budget; j=1 gives true kinetic energy. -/
theorem extendedTrial_derivative_norm
    {p : ℝ → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p) (j : ℕ)
    {u v tau tau0 : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hut : u ≤ tau) (hvt : v ≤ tau0) :
    IntervalIntegrable (fun t => iteratedDeriv j (extendedTrial p u v) t ^ 2)
      volume (-tau0) tau ∧
    (∫ t in -tau0..tau, iteratedDeriv j (extendedTrial p u v) t ^ 2) =
      (((u⁻¹) ^ j) ^ 2 * u + ((v⁻¹) ^ j) ^ 2 * v) * normSq p j := by
  obtain ⟨hfutureInt, hfutureVal⟩ := futureCut_derivative_norm hp hu hut
    (j := j)
  obtain ⟨hpastInt, hpastVal⟩ := futureCut_derivative_norm hp hv hvt
    (j := j)
  have hrefInt : IntervalIntegrable
      (fun t => iteratedDeriv j (fun x => futureCut p v (-x)) t ^ 2)
      volume (-tau0) 0 := by
    rw [reflected_derivative_square]
    have h := (IntervalIntegrable.iff_comp_neg
      (f := fun t : ℝ => iteratedDeriv j (futureCut p v) t ^ 2)
      (a := (0 : ℝ)) (b := tau0)).mp hpastInt
    simpa only [neg_zero] using h.symm
  have heqL : EqOn
      (fun t => iteratedDeriv j (fun x => futureCut p v (-x)) t ^ 2)
      (fun t => iteratedDeriv j (extendedTrial p u v) t ^ 2)
      (uIoo (-tau0) 0) := by
    rw [uIoo_of_le (show -tau0 ≤ (0 : ℝ) by linarith)]
    intro t ht
    exact congrArg (fun z : ℝ => z ^ 2) (extendedTrial_left_jet ht.2 j).symm
  have heqR : EqOn
      (fun t => iteratedDeriv j (futureCut p u) t ^ 2)
      (fun t => iteratedDeriv j (extendedTrial p u v) t ^ 2)
      (uIoo 0 tau) := by
    rw [uIoo_of_le (show (0 : ℝ) ≤ tau by linarith)]
    intro t ht
    exact congrArg (fun z : ℝ => z ^ 2) (extendedTrial_right_jet ht.1 j).symm
  have hleft := hrefInt.congr_uIoo heqL
  have hright := hfutureInt.congr_uIoo heqR
  refine ⟨hleft.trans hright, ?_⟩
  calc
    _ = (∫ t in -tau0..(0 : ℝ), iteratedDeriv j (extendedTrial p u v) t ^ 2) +
        (∫ t in (0 : ℝ)..tau, iteratedDeriv j (extendedTrial p u v) t ^ 2) :=
      (intervalIntegral.integral_add_adjacent_intervals hleft hright).symm
    _ = (∫ t in -tau0..(0 : ℝ),
        iteratedDeriv j (fun x => futureCut p v (-x)) t ^ 2) +
        (∫ t in (0 : ℝ)..tau, iteratedDeriv j (futureCut p u) t ^ 2) := by
      rw [intervalIntegral.integral_congr_uIoo heqL.symm,
        intervalIntegral.integral_congr_uIoo heqR.symm]
    _ = (∫ t in (0 : ℝ)..tau0, iteratedDeriv j (futureCut p v) t ^ 2) +
        (∫ t in (0 : ℝ)..tau, iteratedDeriv j (futureCut p u) t ^ 2) := by
      rw [reflected_derivative_square, intervalIntegral.integral_comp_neg
        (fun t : ℝ => iteratedDeriv j (futureCut p v) t ^ 2)]
      simp only [neg_zero, neg_neg]
    _ = _ := by rw [hpastVal, hfutureVal]; ring

theorem profile_extendedTrial_all_norms (m j : ℕ)
    {u v tau tau0 : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hut : u ≤ tau) (hvt : v ≤ tau0) :
    IntervalIntegrable
      (fun t => iteratedDeriv j (extendedTrial (profile m) u v) t ^ 2)
      volume (-tau0) tau ∧
    (∫ t in -tau0..tau,
      iteratedDeriv j (extendedTrial (profile m) u v) t ^ 2) =
      (((u⁻¹) ^ j) ^ 2 * u + ((v⁻¹) ^ j) ^ 2 * v) * normSq (profile m) j :=
  extendedTrial_derivative_norm (profile_contDiff m) j hu hv hut hvt

theorem extendedTrial_past_derivative_norm
    {p : ℝ → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p) (j : ℕ)
    {u v tau0 : ℝ} (hv : 0 < v) (hvt : v ≤ tau0) :
    (∫ t in -tau0..(0 : ℝ), iteratedDeriv j (extendedTrial p u v) t ^ 2) =
      ((v⁻¹) ^ j) ^ 2 * v * normSq p j := by
  have heq : EqOn
      (fun t => iteratedDeriv j (extendedTrial p u v) t ^ 2)
      (fun t => iteratedDeriv j (fun x => futureCut p v (-x)) t ^ 2)
      (uIoo (-tau0) 0) := by
    rw [uIoo_of_le (show -tau0 ≤ (0 : ℝ) by linarith)]
    intro t ht
    exact congrArg (fun z : ℝ => z ^ 2) (extendedTrial_left_jet ht.2 j)
  rw [intervalIntegral.integral_congr_uIoo heq, reflected_derivative_square,
    intervalIntegral.integral_comp_neg
      (fun t : ℝ => iteratedDeriv j (futureCut p v) t ^ 2)]
  simp only [neg_zero, neg_neg]
  exact (futureCut_derivative_norm hp hv hvt (j := j)).2

end SingularityLab.FK20Beta
