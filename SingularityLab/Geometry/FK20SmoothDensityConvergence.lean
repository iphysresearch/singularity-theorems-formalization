-- Promoted FK analytic candidate; kernel acceptance is recorded separately.
import SingularityLab.Geometry.FK20SmoothDensityBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Production proof layer. Actual convergence derived from the constructed families.
Uniform bounds are proved in the preceding explicit blow-up module, not
supplied here as extra smoothing hypotheses.
-/
set_option autoImplicit false
noncomputable section
namespace SingularityLab.FK20Beta.Smooth
open Set Filter Topology MeasureTheory MatrixODE

theorem bounded_interval_integral_limit
    {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b B : ℝ}
    (hInt : ∀ n, IntervalIntegrable (F n) volume a b)
    (hBound : ∀ n, ∀ᵐ t : ℝ ∂volume, t ∈ uIoc a b → |F n t| ≤ B)
    (hLim : ∀ᵐ t : ℝ ∂volume, t ∈ uIoc a b →
      Tendsto (fun n => F n t) atTop (𝓝 (f t))) :
    Tendsto (fun n => ∫ t in a..b, F n t) atTop (𝓝 (∫ t in a..b, f t)) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
  · exact Eventually.of_forall fun n => (hInt n).def'.aestronglyMeasurable
  · apply Eventually.of_forall
    intro n
    filter_upwards [hBound n] with t ht htI
    simpa only [Real.norm_eq_abs] using ht htI
  · exact intervalIntegrable_const
  · exact hLim

theorem bounded_interval_integral_limit_on_open
    {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b B : ℝ}
    (hab : a < b) (hInt : ∀ n, IntervalIntegrable (F n) volume a b)
    (hBound : ∀ n, ∀ t ∈ Icc a b, |F n t| ≤ B)
    (hLim : ∀ t ∈ Ioo a b, Tendsto (fun n => F n t) atTop (𝓝 (f t))) :
    Tendsto (fun n => ∫ t in a..b, F n t) atTop (𝓝 (∫ t in a..b, f t)) := by
  apply bounded_interval_integral_limit hInt
  · intro n
    exact Eventually.of_forall fun t ht => by
      rw [uIoc_of_le hab.le] at ht
      exact hBound n t ⟨ht.1.le, ht.2⟩
  · have hne : ∀ᵐ t : ℝ ∂volume, t ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with t htne htI
    rw [uIoc_of_le hab.le] at htI
    exact hLim t ⟨htI.1, lt_of_le_of_ne htI.2 htne⟩

theorem density_jet_integral_limit (m k : ℕ) (hk : k ≤ m - 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Tendsto (fun n => ∫ t in a..b, iteratedDeriv k (density m n) t) atTop
      (𝓝 (∫ t in a..b, iteratedDeriv k (weight m) t)) := by
  obtain ⟨B, _, hB⟩ := density_jet_uniform_bound m k hk
  apply bounded_interval_integral_limit_on_open hab
    (fun n => ((density_contDiff m n).continuous_iteratedDeriv k (WithTop.coe_le_coe.2 le_top)).intervalIntegrable a b)
    (fun n t ht => hB n t ⟨ha.trans ht.1, ht.2.trans hb⟩)
  intro t ht
  exact tendsto_const_nhds.congr'
    (density_jet_eventually_eq m k ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩).symm

theorem density_jet_square_integral_limit (m k : ℕ) (hk : k ≤ m - 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Tendsto (fun n => ∫ t in a..b, iteratedDeriv k (density m n) t ^ 2) atTop
      (𝓝 (∫ t in a..b, iteratedDeriv k (weight m) t ^ 2)) := by
  obtain ⟨B, hB1, hB⟩ := density_jet_uniform_bound m k hk
  apply bounded_interval_integral_limit_on_open
    (F:=fun n t => iteratedDeriv k (density m n) t ^ 2)
    (f:=fun t => iteratedDeriv k (weight m) t ^ 2) hab
    (fun n => (((density_contDiff m n).continuous_iteratedDeriv k (WithTop.coe_le_coe.2 le_top)).pow 2).intervalIntegrable a b)
    (B := B ^ 2)
  · intro n t ht
    rw [abs_of_nonneg (sq_nonneg _)]
    have hs := (sq_le_sq₀ (abs_nonneg (iteratedDeriv k (density m n) t))
      (show 0 ≤ B by linarith)).mpr (hB n t ⟨ha.trans ht.1, ht.2.trans hb⟩)
    simpa only [sq_abs] using hs
  · intro t ht
    exact (tendsto_const_nhds.congr'
      (density_jet_eventually_eq m k ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩).symm).pow 2

theorem smoothMass_tendsto (m : ℕ) :
    Tendsto (smoothMass m) atTop (𝓝 (mass m)) := by
  change Tendsto (fun n : ℕ => ∫ t in (0:ℝ)..1,density m n t) atTop
    (𝓝 (∫ t in (0:ℝ)..1,weight m t))
  simpa only [iteratedDeriv_zero] using
    density_jet_integral_limit m 0 (by omega) le_rfl zero_lt_one le_rfl

theorem smoothProfile_tendsto (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    Tendsto (fun n => smoothProfile m n t) atTop (𝓝 (profile m t)) := by
  rcases ht.1.eq_or_lt with heq | hpos
  · subst t
    simpa only [smoothProfile_zero, profile_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · have hn := density_jet_integral_limit m 0 (by omega) le_rfl hpos ht.2
    simp only [iteratedDeriv_zero] at hn
    exact hn.div (smoothMass_tendsto m) (mass_pos m).ne'

theorem smoothProfile_succ_jet (m n k : ℕ) (t : ℝ) :
    iteratedDeriv (k + 1) (smoothProfile m n) t =
      iteratedDeriv k (density m n) t / smoothMass m n := by
  rw [iteratedDeriv_succ', smoothProfile_deriv, iteratedDeriv_div_const]

theorem profile_succ_jet (m k : ℕ) (t : ℝ) :
    iteratedDeriv (k + 1) (profile m) t =
      iteratedDeriv k (weight m) t / mass m := by
  rw [iteratedDeriv_succ', profile_deriv, iteratedDeriv_div_const]

/-- Pointwise convergence of actual jets at every strict interior point.
No assertion is made at the finitely many eventual joining endpoints. -/
theorem smoothProfile_jet_tendsto (m j : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    Tendsto (fun n => iteratedDeriv j (smoothProfile m n) t) atTop
      (𝓝 (iteratedDeriv j (profile m) t)) := by
  cases j with
  | zero =>
    simpa only [iteratedDeriv_zero] using smoothProfile_tendsto m (Ioo_subset_Icc_self ht)
  | succ k =>
    simp only [smoothProfile_succ_jet, profile_succ_jet]
    exact (tendsto_const_nhds.congr' (density_jet_eventually_eq m k ht).symm).div
      (smoothMass_tendsto m) (mass_pos m).ne'

/-- All orders needed for the original mth-order QEI are uniformly bounded
for the actual normalized approximants. The positive denominator comes
from the fixed central interval, not a postulated nonzero limit. -/
theorem smoothProfile_jet_uniform_bound (m j : ℕ) (hjm : j ≤ m) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv j (smoothProfile m n) t| ≤ B := by
  cases j with
  | zero =>
    refine ⟨1, le_rfl, fun n t _ => ?_⟩
    simpa only [iteratedDeriv_zero, abs_of_nonneg (smoothProfile_bounds m n t).1] using
      (smoothProfile_bounds m n t).2
  | succ k =>
    have hk : k ≤ m - 1 := by omega
    obtain ⟨B, hB1, hB⟩ := density_jet_uniform_bound m k hk
    refine ⟨max 1 (B / centerMass m), le_max_left _ _, fun n t ht => ?_⟩
    rw [smoothProfile_succ_jet, abs_div, abs_of_pos (smoothMass_pos m n)]
    calc
      _ ≤ B / smoothMass m n :=
        div_le_div_of_nonneg_right (hB n t ht) (smoothMass_pos m n).le
      _ ≤ B / centerMass m :=
        div_le_div_of_nonneg_left (by linarith) (centerMass_pos m) (smoothMass_lower m n)
      _ ≤ _ := le_max_right _ _

/-- A computed smooth profile jet has the correct actual squared norm.
This is already a full all-m strong norm limit on the unit interval. -/
theorem smoothProfile_jet_square_integral_limit (m j : ℕ) (hjm : j ≤ m) :
    Tendsto (fun n => ∫ t in (0 : ℝ)..1, iteratedDeriv j (smoothProfile m n) t ^ 2) atTop
      (𝓝 (normSq (profile m) j)) := by
  obtain ⟨B, hB1, hB⟩ := smoothProfile_jet_uniform_bound m j hjm
  apply bounded_interval_integral_limit_on_open
    (F:=fun n t => iteratedDeriv j (smoothProfile m n) t ^ 2)
    (f:=fun t => iteratedDeriv j (profile m) t ^ 2) zero_lt_one
    (fun n => (((smoothProfile_contDiff m n).continuous_iteratedDeriv j (WithTop.coe_le_coe.2 le_top)).pow 2).intervalIntegrable 0 1)
    (B := B ^ 2)
  · intro n t ht
    rw [abs_of_nonneg (sq_nonneg _)]
    have hs := (sq_le_sq₀ (abs_nonneg (iteratedDeriv j (smoothProfile m n) t))
      (show 0 ≤ B by linarith)).mpr (hB n t ht)
    simpa only [sq_abs] using hs
  · intro t ht
    exact (smoothProfile_jet_tendsto m j ht).pow 2

end SingularityLab.FK20Beta.Smooth
