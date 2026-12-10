-- Promoted same-normal comparison candidate; verification is recorded separately.
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
Production proof layer. Exact scalar necessary predicates for the four-dimensional
future unit timelike normal comparisons. Liminf is EReal-valued, allowing
both infinities. GS Prop2 is kept as an actual improper-limit predicate;
its displayed integral is not silently redefined as a liminf.
-/
set_option autoImplicit false
noncomputable section
namespace SingularityLab.LiteratureNormalScalar
open Set Filter Topology MeasureTheory

noncomputable def integralPrefix (r : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, r t
noncomputable def dampedPrefix (r : ℝ → ℝ) (c T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, Real.exp (-2 * c * t / 3) * r t
noncomputable def rampDampedPrefix (rho : ℝ → ℝ) (c T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (1 - t / T) ^ 2 * Real.exp (-2 * c * t / 3) * rho t

/-- Original GS Prop2 codim1 integral, with possible infinite improper
limit. Projected Riemann equals actual Ricci in the full timelike screen. -/
def GSProp2ImproperAbove (r : ℝ → ℝ) (theta : ℝ) : Prop :=
  ∃ L : EReal, Tendsto (fun T : ℝ => (integralPrefix r T : EReal)) atTop (𝓝 L) ∧
    (theta : EReal) < L

/-- A distinct weaker necessary superclass, useful if the improper
integral is interpreted through a lower limit. -/
def GSLiminfAbove (r : ℝ → ℝ) (theta : ℝ) : Prop :=
  (theta : EReal) < Filter.liminf (fun T : ℝ => (integralPrefix r T : EReal)) atTop

/-- Original FG Eq5.1: the damping c is existential PER line and c>=0. -/
def FG51LineCriterion (r : ℝ → ℝ) (theta : ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧
    ((theta + c / 2 : ℝ) : EReal) <
      Filter.liminf (fun T : ℝ => (dampedPrefix r c T : EReal)) atTop

/-- Original FK20 Thm3.1 Eq29, in the paper's opposite Ricci convention. -/
def FK31LineCriterion (rho : ℝ → ℝ) (K : ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧
    ((c / 2 : ℝ) : EReal) +
      Filter.liminf (fun T : ℝ => (rampDampedPrefix rho c T : EReal)) atTop <
        ((-K : ℝ) : EReal)

theorem weighted_prefix_nonpos {r w : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hr : ∀ t ∈ Icc 0 T, r t ≤ 0)
    (hw : ∀ t ∈ Icc 0 T, 0 ≤ w t) :
    (∫ t in (0 : ℝ)..T, w t * r t) ≤ 0 := by
  have h : 0 ≤ ∫ t in (0 : ℝ)..T, -(w t * r t) :=
    intervalIntegral.integral_nonneg hT fun t ht =>
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw t ht) (hr t ht))
  rw [intervalIntegral.integral_neg] at h
  linarith

theorem prefix_nonpos {r : ℝ → ℝ} (hr : ∀ t ≥ 0, r t ≤ 0)
    {T : ℝ} (hT : 0 ≤ T) : integralPrefix r T ≤ 0 := by
  simpa only [integralPrefix, one_mul] using
    weighted_prefix_nonpos hT (fun t ht => hr t ht.1)
      (w := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)

noncomputable def actualHalfImproperValue (r : ℝ → ℝ) : EReal :=
  ⨅ T : ℝ, ((integralPrefix r (max T 0) : ℝ) : EReal)

/-- The actual unweighted improper integral exists in EReal, possibly
equal to minus infinity. Finite-interval integrability is explicit. -/
theorem prefix_tendsto_actualHalfImproperValue {r : ℝ → ℝ}
    (hr : ∀ t ≥ 0, r t ≤ 0)
    (hInt : ∀ T ≥ 0, IntervalIntegrable r volume 0 T) :
    Tendsto (fun T : ℝ => (integralPrefix r T : EReal)) atTop (𝓝 (actualHalfImproperValue r)) := by
  have hAnti : Antitone (fun T : ℝ => (integralPrefix r (max T 0) : EReal)) := by
    intro a b hab
    let a0 := max a 0
    let b0 := max b 0
    have ha0 : 0 ≤ a0 := le_max_right _ _
    have hb0 : 0 ≤ b0 := le_max_right _ _
    have hab0 : a0 ≤ b0 := max_le_max hab le_rfl
    have hAB : IntervalIntegrable r volume a0 b0 := (hInt a0 ha0).symm.trans (hInt b0 hb0)
    have hNeg : (∫ t in a0..b0, r t) ≤ 0 := by
      have h : (0 : ℝ) ≤ ∫ t in a0..b0, -r t :=
        intervalIntegral.integral_nonneg (μ := volume) hab0
          (fun t ht => neg_nonneg.mpr (hr t (ha0.trans ht.1)))
      rw [intervalIntegral.integral_neg] at h
      linarith
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hInt a0 ha0) hAB
    have hreal : integralPrefix r b0 ≤ integralPrefix r a0 := by
      unfold integralPrefix
      linarith
    change (integralPrefix r b0 : EReal) ≤ (integralPrefix r a0 : EReal)
    exact EReal.coe_le_coe_iff.2 hreal
  have hLim := tendsto_atTop_iInf hAnti
  have heq :
      (fun T : ℝ => (integralPrefix r (max T 0) : EReal)) =ᶠ[atTop]
        fun T : ℝ => (integralPrefix r T : EReal) :=
    (eventually_ge_atTop (0 : ℝ)).mono fun T hT => by
      change (integralPrefix r (max T 0) : EReal) = (integralPrefix r T : EReal)
      rw [max_eq_left hT]
  exact hLim.congr' heq

theorem actualHalfImproperValue_nonpos (r : ℝ → ℝ) :
    actualHalfImproperValue r ≤ 0 := by
  calc
    _ ≤ ((integralPrefix r (max (0 : ℝ) 0) : ℝ) : EReal) := by
      unfold actualHalfImproperValue
      exact iInf_le (fun T : ℝ => (integralPrefix r (max T 0) : EReal)) 0
    _ = 0 := by simp [integralPrefix]

theorem dampedPrefix_nonpos {r : ℝ → ℝ} (hr : ∀ t ≥ 0, r t ≤ 0)
    (c : ℝ) {T : ℝ} (hT : 0 ≤ T) : dampedPrefix r c T ≤ 0 :=
  weighted_prefix_nonpos hT (fun t ht => hr t ht.1)
    (fun t _ => (Real.exp_pos _).le)

theorem rampDampedPrefix_nonneg {rho : ℝ → ℝ} (hrho : ∀ t ≥ 0, 0 ≤ rho t)
    (c : ℝ) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ rampDampedPrefix rho c T :=
  intervalIntegral.integral_nonneg hT fun t ht =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (hrho t ht.1)

theorem ereal_liminf_le_zero_of_eventually_nonpos {F : ℝ → ℝ}
    (hF : ∀ᶠ T : ℝ in atTop, F T ≤ 0) :
    Filter.liminf (fun T : ℝ => (F T : EReal)) atTop ≤ 0 := by
  apply Filter.liminf_le_of_frequently_le'
  exact (hF.mono fun T hT => by exact_mod_cast hT).frequently

theorem ereal_liminf_nonneg_of_eventually_nonneg {F : ℝ → ℝ}
    (hF : ∀ᶠ T : ℝ in atTop, 0 ≤ F T) :
    0 ≤ Filter.liminf (fun T : ℝ => (F T : EReal)) atTop := by
  exact Filter.le_liminf_of_le (by isBoundedDefault)
    (hF.mono fun T hT => EReal.coe_nonneg.2 hT)

theorem no_GSProp2ImproperAbove_zero {r : ℝ → ℝ} (hr : ∀ t ≥ 0, r t ≤ 0) :
    ¬ GSProp2ImproperAbove r 0 := by
  rintro ⟨L, hLim, hPos⟩
  have hB : ∀ᶠ T : ℝ in atTop, (integralPrefix r T : EReal) ≤ 0 :=
    (eventually_ge_atTop (0 : ℝ)).mono fun T hT => by
      exact_mod_cast prefix_nonpos hr hT
  have hL : L ≤ 0 := le_of_tendsto_of_tendsto hLim tendsto_const_nhds hB
  exact (not_lt_of_ge hL) hPos

theorem no_GSLiminfAbove_zero {r : ℝ → ℝ} (hr : ∀ t ≥ 0, r t ≤ 0) :
    ¬ GSLiminfAbove r 0 := by
  have hlim := ereal_liminf_le_zero_of_eventually_nonpos
    ((eventually_ge_atTop (0 : ℝ)).mono fun T hT => prefix_nonpos hr hT)
  exact not_lt_of_ge hlim

theorem every_c_FG51_fails {r : ℝ → ℝ} (hr : ∀ t ≥ 0, r t ≤ 0) :
    ∀ c : ℝ, 0 ≤ c →
      ¬ (((0 + c / 2 : ℝ) : EReal) <
        Filter.liminf (fun T : ℝ => (dampedPrefix r c T : EReal)) atTop) := by
  intro c hc
  have hlim := ereal_liminf_le_zero_of_eventually_nonpos
    ((eventually_ge_atTop (0 : ℝ)).mono fun T hT => dampedPrefix_nonpos hr c hT)
  have hth : (0 : EReal) ≤ ((0 + c / 2 : ℝ) : EReal) := by
    exact_mod_cast (show (0 : ℝ) ≤ 0 + c / 2 by positivity)
  exact not_lt_of_ge (hlim.trans hth)

theorem no_FG51LineCriterion_zero {r : ℝ → ℝ} (hr : ∀ t ≥ 0, r t ≤ 0) :
    ¬ FG51LineCriterion r 0 := by
  rintro ⟨c, hc, h⟩
  exact every_c_FG51_fails hr c hc h

theorem every_c_FK31_fails {rho : ℝ → ℝ} (hrho : ∀ t ≥ 0, 0 ≤ rho t) :
    ∀ c : ℝ, 0 ≤ c →
      ¬ (((c / 2 : ℝ) : EReal) +
        Filter.liminf (fun T : ℝ => (rampDampedPrefix rho c T : EReal)) atTop <
          ((-(0 : ℝ)) : EReal)) := by
  intro c hc
  have hlim := ereal_liminf_nonneg_of_eventually_nonneg
    ((eventually_ge_atTop (0 : ℝ)).mono fun T hT => rampDampedPrefix_nonneg hrho c hT)
  have hhalf : (0 : EReal) ≤ ((c / 2 : ℝ) : EReal) := by
    exact_mod_cast (show (0 : ℝ) ≤ c / 2 by positivity)
  have hsum := add_nonneg hhalf hlim
  simpa only [neg_zero, EReal.coe_zero] using (not_lt_of_ge hsum)

theorem no_FK31LineCriterion_zero {rho : ℝ → ℝ} (hrho : ∀ t ≥ 0, 0 ≤ rho t) :
    ¬ FK31LineCriterion rho 0 := by
  rintro ⟨c, hc, h⟩
  exact every_c_FK31_fails hrho c hc h

/-- The shared FK4.2 / FK21 initial necessary condition, including t=0. -/
theorem no_initial_nonpositive_upper {rho : ℝ → ℝ} (h0 : 0 < rho 0) :
    ¬ ∃ rho0 : ℝ, rho0 ≤ 0 ∧ ∃ tau0 : ℝ, 0 < tau0 ∧
      ∀ t ∈ Icc 0 tau0, rho t ≤ rho0 := by
  rintro ⟨rho0, hrho0, tau0, htau0, hupper⟩
  have h := hupper 0 ⟨le_rfl, htau0.le⟩
  linarith

/-- Exact null initial upper-bound SHAPE in FK4.6(ii): the factor paired
with Hhat is squared. This is distinct from the timelike constant bound. -/
theorem positive_not_nonpositive_square {rho rho0 a : ℝ}
    (hrho : 0 < rho) (hrho0 : rho0 ≤ 0) :
    ¬ rho ≤ rho0 * a ^ 2 := by
  have h := mul_nonpos_of_nonpos_of_nonneg hrho0 (sq_nonneg a)
  exact not_le_of_gt (lt_of_le_of_lt h hrho)

end SingularityLab.LiteratureNormalScalar
